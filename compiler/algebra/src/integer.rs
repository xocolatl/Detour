//! Integers, of any size.
//!
//! An Integer is a whole number with no bound on its size, so that arithmetic on Integers is
//! exact, and no sum or product overflows. Most Integers a program uses fit in a machine word,
//! so those are held as an `i64`, and the arithmetic on two of them is the machine's, with a
//! check for overflow. Only a result that doesn't fit is held as a big integer, behind a pointer,
//! which keeps a value as small as a Text.
//!
//! Every Integer that fits in an `i64` is held as one, so that equal Integers are held alike,
//! and compare and hash as their forms do.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

use num_bigint::BigInt;
use num_integer::Integer as _;

/// An Integer. See the module documentation for how it is held.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Integer(pub(crate) Form);

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Form {
    Small(i64),
    /// An integer that doesn't fit in an `i64`.
    Big(Arc<BigInt>),
}

impl Integer {
    /// The Integer whose decimal digits are `digits`, if they are one or more ASCII digits.
    pub fn from_digits(digits: &str) -> Option<Integer> {
        if !digits.bytes().all(|b| b.is_ascii_digit()) || digits.is_empty() {
            return None;
        }
        match digits.parse::<i64>() {
            Ok(small) => Some(small.into()),
            Err(_) => digits.parse::<BigInt>().ok().map(Integer::from_big),
        }
    }

    /// The Integer, if it fits in an `i64`.
    pub fn to_i64(&self) -> Option<i64> {
        match self.0 {
            Form::Small(small) => Some(small),
            Form::Big(_) => None,
        }
    }

    /// `self + other`.
    #[inline]
    pub fn add(&self, other: &Integer) -> Integer {
        if let (Form::Small(left), Form::Small(right)) = (&self.0, &other.0)
            && let Some(sum) = left.checked_add(*right)
        {
            return sum.into();
        }
        Integer::from_big(&*self.as_big() + &*other.as_big())
    }

    /// `self - other`.
    #[inline]
    pub fn subtract(&self, other: &Integer) -> Integer {
        if let (Form::Small(left), Form::Small(right)) = (&self.0, &other.0)
            && let Some(difference) = left.checked_sub(*right)
        {
            return difference.into();
        }
        Integer::from_big(&*self.as_big() - &*other.as_big())
    }

    /// `self * other`.
    #[inline]
    pub fn multiply(&self, other: &Integer) -> Integer {
        if let (Form::Small(left), Form::Small(right)) = (&self.0, &other.0)
            && let Some(product) = left.checked_mul(*right)
        {
            return product.into();
        }
        Integer::from_big(&*self.as_big() * &*other.as_big())
    }

    /// `-self`.
    #[inline]
    pub fn negate(&self) -> Integer {
        if let Form::Small(operand) = self.0
            && let Some(negation) = operand.checked_neg()
        {
            return negation.into();
        }
        Integer::from_big(-&*self.as_big())
    }

    /// `self div other`: the quotient, rounded down, so that `(a div b) * b + a mod b` is `a`.
    /// There is none when `other` is zero.
    #[inline]
    pub fn divide(&self, other: &Integer) -> Option<Integer> {
        if other.is_zero() {
            return None;
        }
        if let (Form::Small(left), Form::Small(right)) = (&self.0, &other.0)
            && let Some(quotient) = left.checked_div(*right)
        {
            // Rust's division rounds toward zero, which is one too high when the exact quotient
            // is negative and not whole.
            let rounded_up = left % right != 0 && (*left < 0) != (*right < 0);
            return Some((quotient - i64::from(rounded_up)).into());
        }
        Some(Integer::from_big(self.as_big().div_floor(&other.as_big())))
    }

    /// `self mod other`: the remainder of `div`, which has the sign of `other` when it isn't
    /// zero. There is none when `other` is zero.
    #[inline]
    pub fn modulo(&self, other: &Integer) -> Option<Integer> {
        if other.is_zero() {
            return None;
        }
        if let (Form::Small(left), Form::Small(right)) = (&self.0, &other.0) {
            // The remainder always fits, though Rust's `%` overflows on `i64::MIN % -1`, whose
            // remainder is 0.
            let remainder = left.wrapping_rem(*right);
            let wrong_sign = remainder != 0 && (remainder < 0) != (*right < 0);
            return Some(
                if wrong_sign {
                    remainder + right
                } else {
                    remainder
                }
                .into(),
            );
        }
        Some(Integer::from_big(self.as_big().mod_floor(&other.as_big())))
    }

    fn is_zero(&self) -> bool {
        matches!(self.0, Form::Small(0))
    }

    /// The Integer that `big` is, held as an `i64` if it fits in one.
    fn from_big(big: BigInt) -> Integer {
        match i64::try_from(&big) {
            Ok(small) => Integer(Form::Small(small)),
            Err(_) => Integer(Form::Big(Arc::new(big))),
        }
    }

    /// The Integer as a big integer, borrowed where it is held as one.
    fn as_big(&self) -> Cow<'_, BigInt> {
        match &self.0 {
            Form::Small(small) => Cow::Owned(BigInt::from(*small)),
            Form::Big(big) => Cow::Borrowed(big),
        }
    }
}

impl From<i64> for Integer {
    #[inline]
    fn from(small: i64) -> Self {
        Integer(Form::Small(small))
    }
}

impl Ord for Integer {
    #[inline(always)]
    fn cmp(&self, other: &Self) -> Ordering {
        // Most Integers are small, so comparing two of them is kept inline, and the rest out
        // of line.
        if let (Form::Small(left), Form::Small(right)) = (&self.0, &other.0) {
            return left.cmp(right);
        }
        self.compare_big(other)
    }
}

impl Integer {
    /// The comparison of two Integers, where at least one is big.
    #[cold]
    #[inline(never)]
    fn compare_big(&self, other: &Integer) -> Ordering {
        match (&self.0, &other.0) {
            (Form::Small(left), Form::Small(right)) => left.cmp(right),
            // A big integer doesn't fit in an `i64`, so it is below every small one if it is
            // negative, and above every one if it isn't.
            (Form::Big(big), Form::Small(_)) => big.sign().cmp(&num_bigint::Sign::NoSign),
            (Form::Small(_), Form::Big(big)) => num_bigint::Sign::NoSign.cmp(&big.sign()),
            (Form::Big(left), Form::Big(right)) => left.cmp(right),
        }
    }
}

impl PartialOrd for Integer {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Form::Small(small) => fmt::Display::fmt(small, f),
            Form::Big(big) => fmt::Display::fmt(big, f),
        }
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(digits: &str) -> Integer {
        let (negative, digits) = match digits.strip_prefix('-') {
            Some(digits) => (true, digits),
            None => (false, digits),
        };
        let magnitude = Integer::from_digits(digits).unwrap();
        if negative {
            magnitude.negate()
        } else {
            magnitude
        }
    }

    #[test]
    fn arithmetic_goes_past_an_i64_and_back() {
        let max = Integer::from(i64::MAX);
        let past = max.add(&1.into());
        assert_eq!(past.to_string(), "9223372036854775808");
        assert_eq!(past.to_i64(), None);
        // Coming back into range gives the same Integer as starting there.
        assert_eq!(past.subtract(&1.into()), max);
        assert_eq!(past.add(&(-1).into()).to_i64(), Some(i64::MAX));

        let min = Integer::from(i64::MIN);
        assert_eq!(min.negate().to_string(), "9223372036854775808");
        assert_eq!(min.subtract(&1.into()).to_string(), "-9223372036854775809");
        assert_eq!(
            max.multiply(&max).to_string(),
            "85070591730234615847396907784232501249"
        );
        assert_eq!(min.divide(&(-1).into()), Some(min.negate()));
    }

    #[test]
    fn division_rounds_down_and_the_remainder_has_the_divisors_sign() {
        for (left, right, quotient, remainder) in [
            ("7", "2", "3", "1"),
            ("-7", "2", "-4", "1"),
            ("7", "-2", "-4", "-1"),
            ("-7", "-2", "3", "-1"),
            ("-9223372036854775808", "-1", "9223372036854775808", "0"),
            ("100000000000000000000", "-3", "-33333333333333333334", "-2"),
            ("-100000000000000000000", "7", "-14285714285714285715", "5"),
        ] {
            let (l, r) = (big(left), big(right));
            assert_eq!(l.divide(&r), Some(big(quotient)), "{left} div {right}");
            assert_eq!(l.modulo(&r), Some(big(remainder)), "{left} mod {right}");
        }
        assert_eq!(big("5").divide(&0.into()), None);
        assert_eq!(big("100000000000000000000").modulo(&0.into()), None);
    }

    #[test]
    fn integers_compare_by_number_whatever_their_form() {
        let mut integers: Vec<Integer> = [
            "100000000000000000000",
            "-1",
            "-100000000000000000000",
            "9223372036854775807",
            "0",
            "-9223372036854775809",
        ]
        .into_iter()
        .map(big)
        .collect();
        integers.sort();
        let sorted: Vec<String> = integers.iter().map(Integer::to_string).collect();
        assert_eq!(
            sorted,
            [
                "-100000000000000000000",
                "-9223372036854775809",
                "-1",
                "0",
                "9223372036854775807",
                "100000000000000000000",
            ]
        );
    }

    #[test]
    fn digits_are_read_whatever_their_size() {
        assert_eq!(Integer::from_digits("42"), Some(42.into()));
        assert_eq!(
            Integer::from_digits("0009223372036854775808").map(|i| i.to_string()),
            Some("9223372036854775808".to_owned())
        );
        assert_eq!(Integer::from_digits(""), None);
        assert_eq!(Integer::from_digits("-1"), None);
        assert_eq!(Integer::from_digits("1e3"), None);
    }
}
