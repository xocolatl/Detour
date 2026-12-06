//! Exact sums and products of Approximates, rounded once.
//!
//! Approximate `+` and `*` round their result, so adding or multiplying a list of Approximates
//! one operand at a time gives a result that depends on the order: `(1e16 + 1e0) + 1e0` is
//! `1e16`, while `1e16 + (1e0 + 1e0)` isn't. A list of operands, or a relation, has no order,
//! so its sum is the exact sum of its values instead, rounded once to the nearest Approximate,
//! and the same goes for its product. No partial result is ever rounded, so none can be too
//! large or too small either; only the final one can.
//!
//! Every Approximate is a whole multiple of 2^-1074, the smallest one above zero, and less
//! than 2^1024 in size, so a sum is held exactly as a whole number of those multiples, in a
//! fixed number of bits, with room for any number of carries a program could make. A product
//! has no such bound, since each factor can add 53 bits to it, so it is held as a big integer
//! and a power of two. An average is the exact sum divided by the number of values, rounded once
//! too.

use num_bigint::BigUint;
use num_integer::Integer as _;

use crate::Approximate;
use crate::operators::Undefined;

/// The number of 64-bit limbs in a sum: 2,098 bits hold any one Approximate's multiples of
/// 2^-1074, and the 78 left over hold the carries of 2^78 operands.
const LIMBS: usize = 34;

/// The bits of an Approximate's significand below its hidden one, and the bit that is that
/// hidden one, which a normal number has and a subnormal one doesn't.
const FRACTION: u64 = (1 << 52) - 1;
const HIDDEN: u64 = 1 << 52;

/// The exact sum of Approximates, added one at a time.
#[derive(Clone, Debug)]
pub(crate) struct Sum {
    /// The sums of the positive Approximates' sizes and the negative ones', in multiples of
    /// 2^-1074, least significant limb first. Keeping them apart means a limb only ever has
    /// something added to it.
    positive: [u64; LIMBS],
    negative: [u64; LIMBS],
}

impl Sum {
    /// The sum of no Approximates, which is zero.
    pub(crate) fn new() -> Sum {
        Sum {
            positive: [0; LIMBS],
            negative: [0; LIMBS],
        }
    }

    /// Adds `value` to the sum, exactly.
    pub(crate) fn add(&mut self, value: Approximate) {
        let (significand, scale, negative) = parts(value);
        if significand == 0 {
            return;
        }
        let limbs = if negative {
            &mut self.negative
        } else {
            &mut self.positive
        };

        // The significand is `scale` bits up from 2^-1074, so it lands across two limbs, and
        // a carry out of the second goes on up as far as it has to.
        let index = scale / 64;
        let shifted = u128::from(significand) << (scale % 64);
        let (low, carry) = limbs[index].overflowing_add(shifted as u64);
        limbs[index] = low;
        let (high, mut carry) = carry_add(limbs[index + 1], (shifted >> 64) as u64, carry);
        limbs[index + 1] = high;
        let mut next = index + 2;
        while carry {
            (limbs[next], carry) = limbs[next].overflowing_add(1);
            next += 1;
        }
    }

    /// The sum, rounded to the nearest Approximate, unless it is too large to be one.
    pub(crate) fn total(&self) -> Result<Approximate, Undefined> {
        let (size, negative) = self.exact();
        rounded(size, -1074, negative)
    }

    /// The exact sum divided by `divisor`, which isn't zero, rounded to the nearest
    /// Approximate: the average of `divisor` values whose sum this is.
    pub(crate) fn quotient(&self, divisor: u64) -> Result<Approximate, Undefined> {
        let (size, negative) = self.exact();

        // Shifting the sum up by 64 bits more than the divisor has leaves a quotient of at
        // least 64 bits, far more than the 53 an Approximate keeps, so rounding only looks at
        // its bits. A remainder that isn't zero means the exact quotient is a little more than
        // that, which an extra bit at the bottom says, below any bit rounding looks at, so that
        // a quotient just above halfway between two Approximates isn't taken for exactly
        // halfway.
        let shift = 64 + u64::from(u64::BITS - divisor.leading_zeros());
        let (quotient, remainder) = (size << shift).div_rem(&BigUint::from(divisor));
        let marked = (quotient << 1_u32) + u32::from(remainder.bits() > 0);
        rounded(marked, -1074 - shift as i64 - 1, negative)
    }

    /// The exact sum, as its size in multiples of 2^-1074, and whether it is negative.
    fn exact(&self) -> (BigUint, bool) {
        // The size of the sum is the larger of the two sums less the smaller, and its sign is
        // the larger's.
        let negative = self
            .negative
            .iter()
            .rev()
            .cmp(self.positive.iter().rev())
            .is_gt();
        let (larger, smaller) = if negative {
            (&self.negative, &self.positive)
        } else {
            (&self.positive, &self.negative)
        };
        let mut size = Vec::with_capacity(LIMBS * 2);
        let mut borrow = false;
        for (larger, smaller) in larger.iter().zip(smaller) {
            let (difference, out) = borrow_subtract(*larger, *smaller, borrow);
            borrow = out;
            size.push(difference as u32);
            size.push((difference >> 32) as u32);
        }

        (BigUint::new(size), negative)
    }
}

/// The exact product of `factors`, rounded to the nearest Approximate, unless it is too large
/// to be one, or isn't zero but is too close to zero to be anything else.
pub(crate) fn product(
    factors: impl IntoIterator<Item = Approximate>,
) -> Result<Approximate, Undefined> {
    let mut size = BigUint::from(1_u32);
    let mut exponent: i64 = 0;
    let mut negative = false;
    for factor in factors {
        let (significand, scale, sign) = parts(factor);
        if significand == 0 {
            return Ok(Approximate::literal(0.0));
        }
        size *= significand;
        exponent += scale as i64 - 1074;
        negative ^= sign;
    }

    rounded(size, exponent, negative)
}

/// `value` as `significand` × 2^(`scale` - 1074), and whether it is negative.
fn parts(value: Approximate) -> (u64, usize, bool) {
    let bits = value.value().to_bits();
    let field = (bits >> 52) & 0x7ff;
    // A subnormal number has no hidden bit, and the same scale as the smallest normal one.
    let (significand, scale) = if field == 0 {
        (bits & FRACTION, 0)
    } else {
        (bits & FRACTION | HIDDEN, field - 1)
    };

    (significand, scale as usize, bits >> 63 == 1)
}

/// The Approximate nearest `size` × 2^`exponent`, negated if `negative`, with a number exactly
/// halfway between two going to the one whose last binary digit is zero.
fn rounded(size: BigUint, exponent: i64, negative: bool) -> Result<Approximate, Undefined> {
    if size.bits() == 0 {
        return Ok(Approximate::literal(0.0));
    }

    // Keep the 53 most significant bits, which is all an Approximate's significand has room
    // for, but none below 2^-1074, where the subnormal numbers end. Only dropped bits are
    // rounded; a number with fewer than 53 is shifted up instead, exactly.
    let length = size.bits() as i64;
    let dropped = (length - 53).max(-1074 - exponent);
    let kept = if dropped <= 0 {
        size << dropped.unsigned_abs()
    } else {
        let below = dropped as u64 - 1;
        let kept = &size >> dropped as u64;
        let half = size.bit(below);
        let beyond_half = size.trailing_zeros().is_some_and(|zeros| zeros < below);
        if half && (beyond_half || kept.bit(0)) {
            kept + 1_u32
        } else {
            kept
        }
    };
    if kept.bits() == 0 {
        return Err(Undefined::TooSmall);
    }

    // The number is now `kept` × 2^`scale`, where `kept` is less than 2^53, or exactly 2^53 if
    // it was rounded up. An Approximate's bits are its sign, its biased exponent, and its
    // significand without the hidden bit. Adding all of `kept` to `scale + 1074` shifted into
    // the exponent's place puts the hidden bit on the exponent's lowest bit, which makes the
    // biased exponent one more, as a normal number's is, and leaves it zero for a subnormal
    // one, which has no hidden bit. A significand rounded up to 2^53 carries into the exponent,
    // as it should.
    let scale = exponent + dropped;
    let field = scale + 1074;
    if field >= 0x7ff {
        return Err(Undefined::TooLarge);
    }
    let kept = kept.iter_u64_digits().next().unwrap_or(0);
    let bits = ((field as u64) << 52) + kept;
    if bits >= 0x7ff << 52 {
        return Err(Undefined::TooLarge);
    }
    let sign = u64::from(negative) << 63;

    Approximate::new(f64::from_bits(bits | sign)).ok_or(Undefined::TooLarge)
}

/// `left + right + carry`, and whether that carries out.
fn carry_add(left: u64, right: u64, carry: bool) -> (u64, bool) {
    let (sum, first) = left.overflowing_add(right);
    let (sum, second) = sum.overflowing_add(u64::from(carry));
    (sum, first || second)
}

/// `left - right - borrow`, and whether that borrows.
fn borrow_subtract(left: u64, right: u64, borrow: bool) -> (u64, bool) {
    let (difference, first) = left.overflowing_sub(right);
    let (difference, second) = difference.overflowing_sub(u64::from(borrow));
    (difference, first || second)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAX: f64 = f64::MAX;

    fn approximate(value: f64) -> Approximate {
        Approximate::new(value).unwrap()
    }

    fn sum(values: &[f64]) -> Result<f64, Undefined> {
        let mut sum = Sum::new();
        for value in values {
            sum.add(approximate(*value));
        }
        sum.total().map(Approximate::value)
    }

    fn times(values: &[f64]) -> Result<f64, Undefined> {
        product(values.iter().map(|value| approximate(*value))).map(Approximate::value)
    }

    /// A stream of Approximates spread over every exponent, from a fixed seed.
    fn spread() -> impl Iterator<Item = f64> {
        let mut state: u64 = 0x2545_f491_4f6c_dd1d;
        std::iter::from_fn(move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            Some(f64::from_bits(state))
        })
        .filter(|value| value.is_finite())
    }

    /// `value` with its exponent moved to within `within` of `near`'s, by an amount its own
    /// bits pick.
    fn moved(value: f64, near: f64, within: u64) -> f64 {
        let exponent = |value: f64| (value.to_bits() >> 52) & 0x7ff;
        let offset = (value.to_bits() >> 20) % (2 * within + 1);
        let moved = (exponent(near) + offset).saturating_sub(within).min(0x7fe);
        f64::from_bits(value.to_bits() & !(0x7ff << 52) | moved << 52)
    }

    #[test]
    fn a_sum_is_rounded_once() {
        // The reference values are the exact sums, rounded by Python's `fractions`.
        assert_eq!(sum(&[1e16, 1.0, 1.0]), Ok(1.0000000000000002e16));
        assert_eq!(sum(&[0.1, 0.2, -0.3]), Ok(2.7755575615628914e-17));
        assert_eq!(sum(&[5e-324, 5e-324]), Ok(1e-323));
        // Exactly halfway goes to the even significand; anything beyond goes up.
        assert_eq!(sum(&[1.0, 2f64.powi(-53)]), Ok(1.0));
        assert_eq!(sum(&[1.0, 2f64.powi(-53), 5e-324]), Ok(1.0000000000000002));
        assert_eq!(sum(&[1.0, -1.0]), Ok(0.0));
        assert_eq!(sum(&[]), Ok(0.0));
    }

    #[test]
    fn only_a_sums_total_can_be_too_large() {
        assert_eq!(sum(&[1e308, 1e308, -1e308]), Ok(1e308));
        assert_eq!(sum(&[MAX, MAX, -MAX, -MAX, 1.0]), Ok(1.0));
        // The largest Approximate's significand is odd, so half its last place rounds up.
        assert_eq!(sum(&[MAX, 2f64.powi(969)]), Ok(MAX));
        assert_eq!(sum(&[MAX, 2f64.powi(970)]), Err(Undefined::TooLarge));
        assert_eq!(sum(&[-MAX, -2f64.powi(970)]), Err(Undefined::TooLarge));
    }

    fn average(values: &[f64]) -> Result<f64, Undefined> {
        let mut sum = Sum::new();
        for value in values {
            sum.add(approximate(*value));
        }
        sum.quotient(values.len() as u64).map(Approximate::value)
    }

    #[test]
    fn an_average_is_rounded_once() {
        // The reference values are the exact averages, rounded by Python's `fractions`.
        // Adding in turn and then dividing would give 3333333333333333.5 for the first.
        assert_eq!(average(&[1e16, 1.0, 1.0]), Ok(3333333333333334.0));
        assert_eq!(average(&[1.0, 2.0]), Ok(1.5));
        assert_eq!(average(&[0.1, 0.2, 0.3]), Ok(0.2));
        assert_eq!(average(&[-1.0, 1.0, 1.0]), Ok(0.3333333333333333));
        // No partial sum can be too large.
        assert_eq!(average(&[1e308, 1e308]), Ok(1e308));
        // Near zero, the quotient rounds as any result does, and one that isn't zero but
        // rounds to it is too close to zero.
        assert_eq!(average(&[5e-324, 5e-324, 5e-324, 0.0]), Ok(5e-324));
        assert_eq!(average(&[5e-324, 0.0]), Err(Undefined::TooSmall));
        assert_eq!(average(&[1.0, -1.0]), Ok(0.0));
    }

    #[test]
    fn the_average_of_two_is_their_sum_halved() {
        // Halving is exact away from the extremes, so it rounds only where the sum does.
        let values: Vec<f64> = spread().take(20_000).collect();
        for pair in values.chunks(2) {
            let (left, right) = (moved(pair[0], 1.0, 200), moved(pair[1], 1.0, 200));
            assert_eq!(
                average(&[left, right]),
                Ok((left + right) / 2.0),
                "{left} {right}"
            );
        }
    }

    #[test]
    fn a_product_is_rounded_once() {
        assert_eq!(times(&[1e300, 1e300, 1e-300]), Ok(1.0000000000000002e300));
        assert_eq!(times(&[0.1, 0.1, 10.0]), Ok(0.1));
        assert_eq!(times(&[1e-200, 1e-200, 1e200]), Ok(1e-200));
        assert_eq!(times(&[1e-200, 1e-200, 1e-200, 1e300, 1e300]), Ok(1.0));
        assert_eq!(times(&[-0.1, 3.0, 7.0]), Ok(-2.1));
        assert_eq!(times(&[5e-324, 0.75]), Ok(5e-324));
        // 1.5 multiples of the smallest Approximate is halfway, and goes to 2 of them.
        assert_eq!(times(&[3.0, 5e-324, 0.5]), Ok(1e-323));
        assert_eq!(times(&[MAX, 0.0, MAX]), Ok(0.0));
        assert_eq!(times(&[1e300, 1e300]), Err(Undefined::TooLarge));
        assert_eq!(times(&[1e-300, 1e-300]), Err(Undefined::TooSmall));
        // Halfway between zero and the smallest Approximate goes to zero.
        assert_eq!(times(&[5e-324, 0.5]), Err(Undefined::TooSmall));
    }

    #[test]
    fn two_operands_round_as_one_operation_does() {
        let canonical = |value: f64| if value == 0.0 { 0.0 } else { value };
        let values: Vec<f64> = spread().take(40_000).collect();
        for pair in values.chunks(2) {
            // Sums of values of nearby sizes keep bits of both, and products of values near 1
            // are mostly in range.
            let (left, right) = (pair[0], moved(pair[1], pair[0], 60));
            let added = left + right;
            let expected = if added.is_finite() {
                Ok(canonical(added))
            } else {
                Err(Undefined::TooLarge)
            };
            assert_eq!(sum(&[left, right]), expected, "{left:e} + {right:e}");

            for (left, right) in [
                (pair[0], pair[1]),
                (moved(pair[0], 1.0, 600), moved(pair[1], 1.0, 600)),
            ] {
                let multiplied = left * right;
                let expected = if !multiplied.is_finite() {
                    Err(Undefined::TooLarge)
                } else if multiplied == 0.0 && left != 0.0 && right != 0.0 {
                    Err(Undefined::TooSmall)
                } else {
                    Ok(canonical(multiplied))
                };
                assert_eq!(times(&[left, right]), expected, "{left:e} * {right:e}");
            }
        }
    }

    #[test]
    fn neither_depends_on_the_order() {
        let values: Vec<f64> = spread()
            .take(64)
            .map(|value| moved(value, 1.0, 100))
            .collect();
        let mut reversed = values.clone();
        reversed.reverse();
        let mut interleaved: Vec<f64> = values.iter().step_by(2).copied().collect();
        interleaved.extend(values.iter().skip(1).step_by(2));
        assert_eq!(sum(&values), sum(&reversed));
        assert_eq!(sum(&values), sum(&interleaved));
        assert_eq!(times(&values[..8]), times(&reversed[56..]));
    }
}
