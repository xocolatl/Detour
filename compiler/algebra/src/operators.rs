//! The built-in operators, each defined once, as a relation.
//!
//! *The Third Manifesto* treats an operator as a relation: `+` on integers is the relation of
//! every `{left, right, add}` for which `left + right = add`, and `<` is the relation of every
//! `{left, right}` for which `left < right`. Such a relation is a relconst (see the relconst
//! module), and it can be used in any direction: given `left` and `right`, it yields `add`, but
//! given `left` and `add`, it yields `right` just as well.
//!
//! Each operator is the function that the prelude declares for its symbol, and its result is
//! named after that function, as every function's result is: `+` is `add`, so its result is
//! `add`. The operators the language has of its own, `not`, `and`, `or`, and `implies`, name
//! their results after themselves.
//!
//! So each [`Operator`] here is described as a relation:
//!
//! - its *roles*, the names of its attributes, such as `left`, `right`, and `add`;
//! - its *signatures*, the combinations of types its roles can have;
//! - its *keys*, the sets of roles whose values determine the values of all the others. Any
//!   two of `+`'s roles determine the third, so it has three keys. `*` has only `{left, right}`,
//!   since `0 * x` is `0` for every `x`.
//!
//! An operator is evaluated from a key: given the values of the key's roles, it works out those
//! of the others, or finds that there are none, as for a quotient whose divisor is zero.
//! Keys can depend on the signature: Integer `+` runs backwards exactly, but Approximate `+`
//! rounds, so several values of an operand can give the same sum, and only the operands together
//! are a key.
//! The same definitions serve both the relational engine and the evaluation of single values,
//! through the typed functions at the end of this module, such as [`add`].
//!
//! Comparisons have no result role: their value as a condition is whether a pair of values is
//! in the relation at all. The prelude declares them as functions whose result is a Boolean,
//! which is a relation of degree zero, so the two are the same relation. That value is a Boolean, and `not`, `and`, and `or` are operators on
//! Booleans like the others.

use crate::{Binary, Integer, Text, Type, Value};

/// The operators built into the language.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Operator {
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    /// Unary `+`, which is the identity on Integers.
    Identity,
    /// Unary `-`.
    Negate,
    Add,
    Subtract,
    Multiply,
    /// `div`, which rounds down.
    Divide,
    /// `mod`, the remainder of `div`.
    Modulo,
    /// `/`, the division of Approximates.
    Quotient,
    /// `||`.
    Concatenate,
    Not,
    And,
    Or,
    /// `xor`: `a xor b` is `a <> b`.
    Xor,
    /// `implies`: `a implies b` is `not a or b`.
    Implies,
}

impl Operator {
    pub const ALL: [Operator; 20] = [
        Operator::Equal,
        Operator::NotEqual,
        Operator::Less,
        Operator::LessOrEqual,
        Operator::Greater,
        Operator::GreaterOrEqual,
        Operator::Identity,
        Operator::Negate,
        Operator::Add,
        Operator::Subtract,
        Operator::Multiply,
        Operator::Divide,
        Operator::Modulo,
        Operator::Quotient,
        Operator::Concatenate,
        Operator::Not,
        Operator::And,
        Operator::Or,
        Operator::Xor,
        Operator::Implies,
    ];

    /// How the operator is written in Detour. A unary and a binary operator can share a symbol;
    /// their number of operands tells them apart.
    pub fn symbol(self) -> &'static str {
        match self {
            Operator::Equal => "=",
            Operator::NotEqual => "<>",
            Operator::Less => "<",
            Operator::LessOrEqual => "<=",
            Operator::Greater => ">",
            Operator::GreaterOrEqual => ">=",
            Operator::Identity | Operator::Add => "+",
            Operator::Negate | Operator::Subtract => "-",
            Operator::Multiply => "*",
            Operator::Divide => "div",
            Operator::Modulo => "mod",
            Operator::Quotient => "/",
            Operator::Concatenate => "||",
            Operator::Not => "not",
            Operator::And => "and",
            Operator::Or => "or",
            Operator::Xor => "xor",
            Operator::Implies => "implies",
        }
    }

    /// The operator's name: the function the prelude declares for its symbol, or for the
    /// language's own operators, the keyword. A result role has this name.
    pub fn name(self) -> &'static str {
        match self {
            Operator::Equal => "equal",
            Operator::NotEqual => "not_equal",
            Operator::Less => "less",
            Operator::LessOrEqual => "less_or_equal",
            Operator::Greater => "greater",
            Operator::GreaterOrEqual => "greater_or_equal",
            Operator::Identity => "identity",
            Operator::Negate => "negate",
            Operator::Add => "add",
            Operator::Subtract => "subtract",
            Operator::Multiply => "multiply",
            Operator::Divide => "divide",
            Operator::Modulo => "modulo",
            Operator::Quotient => "quotient",
            Operator::Concatenate => "concatenate",
            Operator::Not => "not",
            Operator::And => "and",
            Operator::Or => "or",
            Operator::Xor => "xor",
            Operator::Implies => "implies",
        }
    }

    /// The number of the operator's operands, which are its first roles.
    pub fn arity(self) -> usize {
        match self {
            Operator::Identity | Operator::Negate | Operator::Not => 1,
            _ => 2,
        }
    }

    /// The names of the operator's roles, in order: its operands, `left` and `right` or
    /// `operand`, followed by its result, named after the operator, unless it is a comparison.
    pub fn roles(self) -> &'static [&'static str] {
        match self {
            Operator::Equal
            | Operator::NotEqual
            | Operator::Less
            | Operator::LessOrEqual
            | Operator::Greater
            | Operator::GreaterOrEqual => &["left", "right"],
            Operator::Identity => &["operand", "identity"],
            Operator::Negate => &["operand", "negate"],
            Operator::Not => &["operand", "not"],
            Operator::Add => &["left", "right", "add"],
            Operator::Subtract => &["left", "right", "subtract"],
            Operator::Multiply => &["left", "right", "multiply"],
            Operator::Divide => &["left", "right", "divide"],
            Operator::Modulo => &["left", "right", "modulo"],
            Operator::Quotient => &["left", "right", "quotient"],
            Operator::Concatenate => &["left", "right", "concatenate"],
            Operator::And => &["left", "right", "and"],
            Operator::Or => &["left", "right", "or"],
            Operator::Xor => &["left", "right", "xor"],
            Operator::Implies => &["left", "right", "implies"],
        }
    }

    /// The operator's result role, which a comparison doesn't have.
    pub fn result(self) -> Option<&'static str> {
        self.roles().get(self.arity()).copied()
    }

    /// The types the roles can have together: one list per signature, in role order. In every
    /// signature, the type of any one role determines the others'.
    pub fn signatures(self) -> &'static [&'static [Type]] {
        use Type::{Approximate, Binary, Boolean, Ephemeral, Integer, Text};
        match self {
            Operator::Equal | Operator::NotEqual => &[
                &[Boolean, Boolean],
                &[Integer, Integer],
                &[Text, Text],
                &[Approximate, Approximate],
                &[Binary, Binary],
                &[Ephemeral, Ephemeral],
            ],
            Operator::Less
            | Operator::LessOrEqual
            | Operator::Greater
            | Operator::GreaterOrEqual => &[
                &[Integer, Integer],
                &[Text, Text],
                &[Approximate, Approximate],
            ],
            Operator::Identity | Operator::Negate => {
                &[&[Integer, Integer], &[Approximate, Approximate]]
            }
            Operator::Add | Operator::Subtract | Operator::Multiply => &[
                &[Integer, Integer, Integer],
                &[Approximate, Approximate, Approximate],
            ],
            Operator::Divide | Operator::Modulo => &[&[Integer, Integer, Integer]],
            Operator::Quotient => &[&[Approximate, Approximate, Approximate]],
            Operator::Concatenate => &[&[Text, Text, Text], &[Binary, Binary, Binary]],
            Operator::Not => &[&[Boolean, Boolean]],
            Operator::And | Operator::Or | Operator::Xor | Operator::Implies => {
                &[&[Boolean, Boolean, Boolean]]
            }
        }
    }

    /// The operator's keys for one of its signatures: the sets of roles, as positions in
    /// [`Operator::roles`], whose values determine the values of all the other roles.
    pub fn keys(self, signature: &[Type]) -> &'static [&'static [usize]] {
        // Approximate arithmetic rounds, so an operand and the result don't determine the other
        // operand, and only the operands together are a key. Negation is exact.
        let rounds = matches!(
            self,
            Operator::Add | Operator::Subtract | Operator::Multiply | Operator::Quotient
        );
        if rounds && signature.contains(&Type::Approximate) {
            return &[&[0, 1]];
        }

        match self {
            // Equal values determine each other, and so do an Integer and its negation, and a
            // Boolean and its negation.
            Operator::Equal | Operator::Identity | Operator::Negate | Operator::Not => {
                &[&[0], &[1]]
            }
            Operator::NotEqual
            | Operator::Less
            | Operator::LessOrEqual
            | Operator::Greater
            | Operator::GreaterOrEqual => &[&[0, 1]],
            // A sum, a difference, a concatenation, or an exclusive or and either of its operands
            // determine the other operand.
            Operator::Add | Operator::Subtract | Operator::Concatenate | Operator::Xor => {
                &[&[0, 1], &[0, 2], &[1, 2]]
            }
            // `0 * x`, `x div 2`, and `x mod 2` give the same result for many `x`, and so do
            // `false and x`, `true or x`, and `false implies x`.
            Operator::Multiply
            | Operator::Divide
            | Operator::Modulo
            | Operator::Quotient
            | Operator::And
            | Operator::Or
            | Operator::Implies => &[&[0, 1]],
        }
    }

    /// The comparison that holds exactly when this one doesn't, for a comparison.
    pub fn complement(self) -> Option<Operator> {
        match self {
            Operator::Equal => Some(Operator::NotEqual),
            Operator::NotEqual => Some(Operator::Equal),
            Operator::Less => Some(Operator::GreaterOrEqual),
            Operator::LessOrEqual => Some(Operator::Greater),
            Operator::Greater => Some(Operator::LessOrEqual),
            Operator::GreaterOrEqual => Some(Operator::Less),
            _ => None,
        }
    }

    /// Works out the values of the roles that aren't in `key`, given the values of those that
    /// are, in role order, and appends them to `out`, also in role order. Returns false if the
    /// relation has no tuple with those values.
    ///
    /// `key` must be one of [`Operator::keys`], and the values must have the types of one of
    /// the operator's signatures.
    pub fn evaluate(self, key: &[usize], known: &[&Value], out: &mut Vec<Value>) -> bool {
        use Value::{Approximate as A, Binary as Y, Boolean as B, Integer as I, Text as T};

        let found = match (self, key, known) {
            // Comparisons with both values known add nothing; the pair is in the relation or
            // it isn't.
            (_, [0, 1], [x, y]) if self.complement().is_some() => {
                return self.compares(x, y);
            }
            (Operator::Equal | Operator::Identity, [_], [x]) => Some((*x).clone()),
            (Operator::Negate, [_], [A(x)]) => Some(A(approximate::negate(*x))),

            // Integers that fit in machine words, as nearly all do, are worked on as machine
            // words, and only a result too large for one is worked out again exactly.
            (Operator::Negate, [_], [I(x)]) => {
                Some(small(x.checked_neg(), || negate(&(*x).into())))
            }
            (Operator::Add, [0, 1], [I(l), I(r)]) => {
                Some(small(l.checked_add(*r), || add(&(*l).into(), &(*r).into())))
            }
            (Operator::Add, [0 | 1, 2], [I(x), I(sum)]) => Some(small(sum.checked_sub(*x), || {
                subtract(&(*sum).into(), &(*x).into())
            })),
            (Operator::Subtract, [0, 1] | [0, 2], [I(l), I(r)]) => {
                Some(small(l.checked_sub(*r), || {
                    subtract(&(*l).into(), &(*r).into())
                }))
            }
            (Operator::Subtract, [1, 2], [I(r), I(difference)]) => {
                Some(small(difference.checked_add(*r), || {
                    add(&(*difference).into(), &(*r).into())
                }))
            }
            (Operator::Multiply, [0, 1], [I(l), I(r)]) => Some(small(l.checked_mul(*r), || {
                multiply(&(*l).into(), &(*r).into())
            })),

            (Operator::Add, [0, 1], [A(l), A(r)]) => approximate::add(*l, *r).ok().map(A),
            (Operator::Subtract, [0, 1], [A(l), A(r)]) => approximate::subtract(*l, *r).ok().map(A),
            (Operator::Multiply, [0, 1], [A(l), A(r)]) => approximate::multiply(*l, *r).ok().map(A),
            (Operator::Quotient, [0, 1], [A(l), A(r)]) => approximate::divide(*l, *r).ok().map(A),

            (Operator::Concatenate, [0, 1], [T(l), T(r)]) => Some(T(concatenate(l, r))),
            (Operator::Concatenate, [0, 2], [T(l), T(whole)]) => {
                whole.strip_prefix(l.as_str()).map(|rest| T(rest.into()))
            }
            (Operator::Concatenate, [1, 2], [T(r), T(whole)]) => {
                whole.strip_suffix(r.as_str()).map(|rest| T(rest.into()))
            }
            (Operator::Concatenate, [0, 1], [Y(l), Y(r)]) => Some(Y(concatenate_binary(l, r))),
            (Operator::Concatenate, [0, 2], [Y(l), Y(whole)]) => whole
                .strip_prefix(l.as_bytes())
                .map(|rest| Y(rest.to_vec().into())),
            (Operator::Concatenate, [1, 2], [Y(r), Y(whole)]) => whole
                .strip_suffix(r.as_bytes())
                .map(|rest| Y(rest.to_vec().into())),

            (Operator::Not, [_], [B(x)]) => Some(B(!x)),
            (Operator::And, [0, 1], [B(l), B(r)]) => Some(B(*l && *r)),
            (Operator::Or, [0, 1], [B(l), B(r)]) => Some(B(*l || *r)),
            // Each of two Booleans and their exclusive or is the exclusive or of the other two.
            (Operator::Xor, _, [B(x), B(y)]) => Some(B(x != y)),
            (Operator::Implies, [0, 1], [B(l), B(r)]) => Some(B(!l || *r)),

            _ => match self.evaluate_integers(key, known) {
                Some(found) => found.map(Value::from),
                None => unreachable!("{self:?} evaluated from {key:?} with {known:?}"),
            },
        };

        match found {
            Some(value) => {
                out.push(value);
                true
            }
            None => false,
        }
    }

    /// Whether the relation has the tuple with these values, one for each role, in role order.
    /// The values must have the types of one of the operator's signatures.
    pub fn contains(self, values: &[&Value]) -> bool {
        use Value::{Approximate as A, Binary as Y, Boolean as B, Integer as I, Text as T};

        match (self, values) {
            (_, [x, y]) if self.complement().is_some() => self.compares(x, y),
            (Operator::Identity, [x, y]) => x == y,
            // An Integer held as a machine word never equals one that isn't, so a result too
            // large for a machine word isn't any value held as one.
            (Operator::Negate, [I(x), I(y)]) => x.checked_neg() == Some(*y),
            (Operator::Add, [I(l), I(r), I(sum)]) => l.checked_add(*r) == Some(*sum),
            (Operator::Subtract, [I(l), I(r), I(difference)]) => {
                l.checked_sub(*r) == Some(*difference)
            }
            (Operator::Multiply, [I(l), I(r), I(product)]) => l.checked_mul(*r) == Some(*product),
            (Operator::Negate, [A(x), A(y)]) => approximate::negate(*x) == *y,
            (Operator::Add, [A(l), A(r), A(sum)]) => approximate::add(*l, *r) == Ok(*sum),
            (Operator::Subtract, [A(l), A(r), A(difference)]) => {
                approximate::subtract(*l, *r) == Ok(*difference)
            }
            (Operator::Multiply, [A(l), A(r), A(product)]) => {
                approximate::multiply(*l, *r) == Ok(*product)
            }
            (Operator::Quotient, [A(l), A(r), A(quotient)]) => {
                approximate::divide(*l, *r) == Ok(*quotient)
            }
            // Checking a concatenation needs no new text.
            (Operator::Concatenate, [T(l), T(r), T(whole)]) => {
                whole.len() == l.len() + r.len()
                    && whole.starts_with(l.as_str())
                    && whole.ends_with(r.as_str())
            }
            (Operator::Concatenate, [Y(l), Y(r), Y(whole)]) => {
                whole.len() == l.len() + r.len()
                    && whole.starts_with(l.as_bytes())
                    && whole.ends_with(r.as_bytes())
            }
            (Operator::Not, [B(x), B(y)]) => x != y,
            (Operator::And, [B(l), B(r), B(result)]) => *result == (*l && *r),
            (Operator::Or, [B(l), B(r), B(result)]) => *result == (*l || *r),
            (Operator::Xor, [B(l), B(r), B(result)]) => *result == (l != r),
            (Operator::Implies, [B(l), B(r), B(result)]) => *result == (!l || *r),
            _ => match self.contains_integers(values) {
                Some(holds) => holds,
                None => unreachable!("{self:?} tested with {values:?}"),
            },
        }
    }

    /// [`Operator::evaluate`] for the arithmetic operators' Integer signatures, which take the
    /// Integers in either form a value holds them (see [`Value`]): the value found, or `None`
    /// inside if there is none. `None` if the values aren't Integers, or the operator takes
    /// none.
    fn evaluate_integers(self, key: &[usize], known: &[&Value]) -> Option<Option<Integer>> {
        Some(match (self, key, known) {
            (Operator::Negate, [_], [x]) => Some(negate(&x.integer()?)),
            (_, _, [x, y]) => {
                let (x, y) = (x.integer()?, y.integer()?);
                match (self, key) {
                    (Operator::Add, [0, 1]) => Some(add(&x, &y)),
                    (Operator::Add, [0 | 1, 2]) => Some(subtract(&y, &x)),
                    (Operator::Subtract, [0, 1]) => Some(subtract(&x, &y)),
                    (Operator::Subtract, [0, 2]) => Some(subtract(&x, &y)),
                    (Operator::Subtract, [1, 2]) => Some(add(&y, &x)),
                    (Operator::Multiply, [0, 1]) => Some(multiply(&x, &y)),
                    (Operator::Divide, [0, 1]) => divide(&x, &y).ok(),
                    (Operator::Modulo, [0, 1]) => modulo(&x, &y).ok(),
                    _ => return None,
                }
            }
            _ => return None,
        })
    }

    /// [`Operator::contains`] for the arithmetic operators' Integer signatures. `None` if the
    /// values aren't Integers, or the operator takes none.
    fn contains_integers(self, values: &[&Value]) -> Option<bool> {
        Some(match (self, values) {
            (Operator::Negate, [x, y]) => negate(&x.integer()?) == y.integer()?,
            (_, [l, r, result]) => {
                let (l, r, result) = (l.integer()?, r.integer()?, result.integer()?);
                match self {
                    Operator::Add => add(&l, &r) == result,
                    Operator::Subtract => subtract(&l, &r) == result,
                    Operator::Multiply => multiply(&l, &r) == result,
                    Operator::Divide => divide(&l, &r) == Ok(result),
                    Operator::Modulo => modulo(&l, &r) == Ok(result),
                    _ => return None,
                }
            }
            _ => return None,
        })
    }

    /// Whether a comparison holds between two values of the same type. Integers compare by
    /// number, and texts character by character.
    fn compares(self, x: &Value, y: &Value) -> bool {
        match self {
            Operator::Equal => x == y,
            Operator::NotEqual => x != y,
            Operator::Less => x < y,
            Operator::LessOrEqual => x <= y,
            Operator::Greater => x > y,
            Operator::GreaterOrEqual => x >= y,
            _ => unreachable!("{self:?} isn't a comparison"),
        }
    }
}

// The operators on single values, which both the engine and the runtime evaluate. Integer
// arithmetic is exact, since Integers have no bound on their size, so only a division by zero
// has no result.

/// Why an operation on single values has no result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Undefined {
    /// The result is too large for its type.
    TooLarge,
    /// The result of an Approximate operation on numbers that aren't zero is too close to zero
    /// to be anything but zero.
    TooSmall,
    /// The right operand of `div`, `mod`, or `/` is zero.
    DivisionByZero,
    /// The operand of `sqrt` is negative.
    NegativeSquareRoot,
}

/// The value of an Integer operation on machine words: `fast`, if it fits in one, and otherwise
/// what `exact` works out.
#[inline]
fn small(fast: Option<i64>, exact: impl FnOnce() -> Integer) -> Value {
    match fast {
        Some(fits) => Value::Integer(fits),
        None => Value::from(exact()),
    }
}

/// `left + right`.
#[inline]
pub fn add(left: &Integer, right: &Integer) -> Integer {
    left.add(right)
}

/// `left - right`.
#[inline]
pub fn subtract(left: &Integer, right: &Integer) -> Integer {
    left.subtract(right)
}

/// `-operand`.
#[inline]
pub fn negate(operand: &Integer) -> Integer {
    operand.negate()
}

/// `left * right`.
#[inline]
pub fn multiply(left: &Integer, right: &Integer) -> Integer {
    left.multiply(right)
}

/// `left div right`: the quotient, rounded down, so that `(a div b) * b + a mod b` is `a`.
#[inline]
pub fn divide(left: &Integer, right: &Integer) -> Result<Integer, Undefined> {
    left.divide(right).ok_or(Undefined::DivisionByZero)
}

/// `left mod right`: the remainder of `div`, which has the sign of `right` when it isn't zero.
#[inline]
pub fn modulo(left: &Integer, right: &Integer) -> Result<Integer, Undefined> {
    left.modulo(right).ok_or(Undefined::DivisionByZero)
}

/// Binary `left || right`: the bytes of `left` followed by those of `right`.
pub fn concatenate_binary(left: &Binary, right: &Binary) -> Binary {
    let mut joined = Vec::with_capacity(left.len() + right.len());
    joined.extend_from_slice(left);
    joined.extend_from_slice(right);

    Binary::from(joined)
}

/// `left || right`: the characters of `left` followed by those of `right`.
pub fn concatenate(left: &Text, right: &Text) -> Text {
    let mut joined = String::with_capacity(left.len() + right.len());
    joined.push_str(left);
    joined.push_str(right);

    Text::from(joined)
}

/// The operators on Approximates, as PostgreSQL defines them for `double precision`: IEEE 754
/// arithmetic, except that a result too large to be finite, or a nonzero product or quotient too
/// close to zero to be anything but zero, has no value, nor has a division by zero. The results
/// are Approximates, so never negative zero. The sum and the product of a list of Approximates
/// are exact, and rounded once, so that they don't depend on the list's order.
pub mod approximate {
    use super::Undefined;
    use crate::Approximate;
    use crate::exact::{self, Sum};

    /// A result as an Approximate, unless it is too large to be one.
    #[inline]
    fn finite(result: f64) -> Result<Approximate, Undefined> {
        Approximate::new(result).ok_or(Undefined::TooLarge)
    }

    /// `left + right`.
    #[inline]
    pub fn add(left: Approximate, right: Approximate) -> Result<Approximate, Undefined> {
        finite(left.value() + right.value())
    }

    /// `left - right`.
    #[inline]
    pub fn subtract(left: Approximate, right: Approximate) -> Result<Approximate, Undefined> {
        finite(left.value() - right.value())
    }

    /// `-operand`, which every Approximate has.
    #[inline]
    pub fn negate(operand: Approximate) -> Approximate {
        // The negation of a finite number is finite.
        Approximate::new(-operand.value()).unwrap_or(operand)
    }

    /// `left * right`.
    #[inline]
    pub fn multiply(left: Approximate, right: Approximate) -> Result<Approximate, Undefined> {
        let product = finite(left.value() * right.value())?;
        if product.value() == 0.0 && left.value() != 0.0 && right.value() != 0.0 {
            return Err(Undefined::TooSmall);
        }

        Ok(product)
    }

    /// `+{...}`: the exact sum of `operands`, rounded once, which doesn't depend on their order
    /// (see [`crate::exact`]).
    pub fn sum(operands: impl IntoIterator<Item = Approximate>) -> Result<Approximate, Undefined> {
        let mut sum = Sum::new();
        for operand in operands {
            sum.add(operand);
        }
        sum.total()
    }

    /// The average of `operands`: their exact sum divided by how many there are, rounded once,
    /// which doesn't depend on their order either. There is none of no operands.
    pub fn average(
        operands: impl IntoIterator<Item = Approximate>,
    ) -> Result<Approximate, Undefined> {
        let mut sum = Sum::new();
        let mut count: u64 = 0;
        for operand in operands {
            sum.add(operand);
            count += 1;
        }
        if count == 0 {
            return Err(Undefined::DivisionByZero);
        }
        sum.quotient(count)
    }

    /// `*{...}`: the exact product of `operands`, rounded once, which doesn't depend on their
    /// order either.
    pub fn product(
        operands: impl IntoIterator<Item = Approximate>,
    ) -> Result<Approximate, Undefined> {
        exact::product(operands)
    }

    /// `left / right`.
    #[inline]
    pub fn divide(left: Approximate, right: Approximate) -> Result<Approximate, Undefined> {
        if right.value() == 0.0 {
            return Err(Undefined::DivisionByZero);
        }
        let quotient = finite(left.value() / right.value())?;
        if quotient.value() == 0.0 && left.value() != 0.0 {
            return Err(Undefined::TooSmall);
        }

        Ok(quotient)
    }

    /// `sqrt{operand}`: the square root, which IEEE 754 rounds to the nearest Approximate. A
    /// negative number has none.
    #[inline]
    pub fn sqrt(operand: Approximate) -> Result<Approximate, Undefined> {
        if operand.value() < 0.0 {
            return Err(Undefined::NegativeSquareRoot);
        }

        finite(operand.value().sqrt())
    }

    /// `sin{operand}`, the sine of an angle in radians, which every Approximate has.
    #[inline]
    pub fn sin(operand: Approximate) -> Approximate {
        // A sine is from -1 to 1, so finite, and it is zero only for zero, since no other
        // Approximate is a multiple of π.
        Approximate::new(operand.value().sin()).unwrap_or(operand)
    }

    /// `cos{operand}`, the cosine of an angle in radians, which every Approximate has.
    #[inline]
    pub fn cos(operand: Approximate) -> Approximate {
        // A cosine is from -1 to 1, so finite.
        Approximate::new(operand.value().cos()).unwrap_or(operand)
    }

    /// `atan2{y, x}`: the angle in radians, from -π to π, from the positive x axis to the line
    /// from the origin to the point (`x`, `y`). IEEE 754 makes it 0 for the origin, and for a
    /// point on the positive x axis. It is too close to zero to be anything but zero for a point
    /// just off that axis but very far along it.
    #[inline]
    pub fn atan2(y: Approximate, x: Approximate) -> Result<Approximate, Undefined> {
        let angle = finite(y.value().atan2(x.value()))?;
        if angle.value() == 0.0 && y.value() != 0.0 {
            return Err(Undefined::TooSmall);
        }

        Ok(angle)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Approximate;

    #[test]
    fn every_signature_has_one_type_per_role() {
        for operator in Operator::ALL {
            for signature in operator.signatures() {
                assert_eq!(signature.len(), operator.roles().len(), "{operator:?}");
            }
        }
    }

    #[test]
    fn the_type_of_any_role_determines_the_signature() {
        for operator in Operator::ALL {
            for role in 0..operator.roles().len() {
                let types: Vec<&Type> = operator.signatures().iter().map(|s| &s[role]).collect();
                for (i, ty) in types.iter().enumerate() {
                    assert!(!types[..i].contains(ty), "{operator:?} role {role}");
                }
            }
        }
    }

    /// The operands come first, as the facts' roles name them, and the result, if there is one,
    /// is named after the operator. Only comparisons have none.
    #[test]
    fn the_result_is_named_after_the_operator() {
        for operator in Operator::ALL {
            let operands: &[&str] = match operator.arity() {
                1 => &["operand"],
                _ => &["left", "right"],
            };
            assert_eq!(
                &operator.roles()[..operator.arity()],
                operands,
                "{operator:?}"
            );
            assert!(
                operator.roles().len() <= operator.arity() + 1,
                "{operator:?}"
            );
            match operator.result() {
                Some(result) => assert_eq!(result, operator.name()),
                None => assert!(operator.complement().is_some(), "{operator:?}"),
            }
        }
    }

    #[test]
    fn a_symbol_and_a_number_of_operands_name_one_operator() {
        for a in Operator::ALL {
            for b in Operator::ALL {
                if a != b {
                    assert!(
                        (a.symbol(), a.arity()) != (b.symbol(), b.arity()),
                        "{a:?} and {b:?}"
                    );
                }
            }
        }
    }

    /// Every way of evaluating each operator agrees with every other: whatever key the values
    /// come from, the tuple they complete is one the relation contains.
    #[test]
    fn every_key_completes_tuples_the_relation_contains() {
        let integers = [-7, -2, -1, 0, 1, 2, 3, 7, i64::MAX, i64::MIN];
        let texts = ["", "a", "ab", "b"];
        let binaries: [&[u8]; 4] = [&[], &[0], &[0, 255], &[255]];
        let approximates = [
            -2.5,
            -1.0,
            0.0,
            0.1,
            0.2,
            0.30000000000000004,
            1.0,
            1.5,
            1e308,
        ];

        for operator in Operator::ALL {
            for signature in operator.signatures() {
                let samples = |ty: &Type| -> Vec<Value> {
                    match ty {
                        Type::Boolean => vec![Value::Boolean(false), Value::Boolean(true)],
                        Type::Integer => integers.iter().map(|&i| Value::from(i)).collect(),
                        Type::Text => texts.iter().map(|&t| Value::from(t)).collect(),
                        Type::Binary => binaries
                            .iter()
                            .map(|&b| Value::from(Binary::from(b.to_vec())))
                            .collect(),
                        Type::Approximate => approximates
                            .iter()
                            .map(|&a| Value::from(Approximate::new(a).unwrap()))
                            .collect(),
                        Type::Ephemeral => vec![
                            Value::from(crate::Ephemeral(0)),
                            Value::from(crate::Ephemeral(1)),
                        ],
                        Type::Relation(_) | Type::Tuple(_) | Type::Procedure | Type::Defined(_) => {
                            unreachable!(
                                "no operator takes a relation, a tuple, a procedure value, or a \
                                 value of a type with a definition"
                            )
                        }
                    }
                };

                // Every tuple of sample values, one value per role.
                let mut tuples: Vec<Vec<Value>> = vec![Vec::new()];
                for ty in *signature {
                    tuples = tuples
                        .into_iter()
                        .flat_map(|tuple| {
                            samples(ty).into_iter().map(move |value| {
                                let mut longer = tuple.clone();
                                longer.push(value);
                                longer
                            })
                        })
                        .collect();
                }

                for tuple in tuples
                    .iter()
                    .filter(|t| operator.contains(&t.iter().collect::<Vec<_>>()))
                {
                    for key in operator.keys(signature) {
                        let known: Vec<&Value> = key.iter().map(|&role| &tuple[role]).collect();
                        let mut out = Vec::new();
                        assert!(
                            operator.evaluate(key, &known, &mut out),
                            "{operator:?} from {key:?} with {tuple:?}"
                        );
                        let rest: Vec<&Value> = (0..tuple.len())
                            .filter(|role| !key.contains(role))
                            .map(|role| &tuple[role])
                            .collect();
                        assert_eq!(out.iter().collect::<Vec<_>>(), rest, "{operator:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn approximate_arithmetic_is_postgresqls() {
        use approximate::*;
        let a = |value: f64| Approximate::new(value).unwrap();
        assert_eq!(add(a(0.1), a(0.2)), Ok(a(0.30000000000000004)));
        assert_eq!(add(a(f64::MAX), a(f64::MAX)), Err(Undefined::TooLarge));
        assert_eq!(multiply(a(1e-200), a(1e-200)), Err(Undefined::TooSmall));
        assert_eq!(divide(a(1.0), a(0.0)), Err(Undefined::DivisionByZero));
        assert_eq!(divide(a(1e-300), a(1e300)), Err(Undefined::TooSmall));
        assert_eq!(divide(a(0.0), a(5.0)), Ok(a(0.0)));

        // Results are never negative zero.
        let zeros = [
            Ok(negate(a(0.0))),
            multiply(a(0.0), a(-1.0)),
            subtract(a(-1.0), a(-1.0)),
            divide(a(0.0), a(-2.0)),
        ];
        for zero in zeros {
            assert!(zero.unwrap().value().is_sign_positive());
        }
    }

    #[test]
    fn square_roots_sines_cosines_and_angles() {
        use approximate::*;
        use std::f64::consts::{FRAC_PI_2, PI};
        let a = |value: f64| Approximate::new(value).unwrap();
        assert_eq!(sqrt(a(25.0)), Ok(a(5.0)));
        assert_eq!(sqrt(a(2.0)), Ok(a(std::f64::consts::SQRT_2)));
        assert_eq!(sqrt(a(0.0)), Ok(a(0.0)));
        assert_eq!(sqrt(a(-1.0)), Err(Undefined::NegativeSquareRoot));
        assert_eq!(sqrt(a(-5e-324)), Err(Undefined::NegativeSquareRoot));

        assert_eq!(sin(a(0.0)), a(0.0));
        assert_eq!(sin(a(FRAC_PI_2)), a(1.0));
        assert_eq!(sin(a(5e-324)), a(5e-324));
        assert_eq!(cos(a(0.0)), a(1.0));
        assert_eq!(cos(a(PI)), a(-1.0));

        assert_eq!(atan2(a(0.0), a(0.0)), Ok(a(0.0)));
        assert_eq!(atan2(a(0.0), a(1.0)), Ok(a(0.0)));
        assert_eq!(atan2(a(0.0), a(-1.0)), Ok(a(PI)));
        assert_eq!(atan2(a(1.0), a(0.0)), Ok(a(FRAC_PI_2)));
        assert_eq!(atan2(a(-1.0), a(0.0)), Ok(a(-FRAC_PI_2)));
        assert_eq!(atan2(a(-1e-300), a(-1.0)), Ok(a(-PI)));
        assert_eq!(atan2(a(1e-300), a(1e300)), Err(Undefined::TooSmall));
        assert_eq!(atan2(a(-1e-300), a(1e300)), Err(Undefined::TooSmall));
    }

    #[test]
    fn division_rounds_down() {
        let cases = [
            (7, 2, 3, 1),
            (-7, 2, -4, 1),
            (7, -2, -4, -1),
            (-7, -2, 3, -1),
            (6, 3, 2, 0),
            (-6, 3, -2, 0),
            (i64::MIN, -2, 1 << 62, 0),
            (i64::MIN, 1, i64::MIN, 0),
        ];
        for (left, right, quotient, remainder) in cases {
            let (l, r) = (Integer::from(left), Integer::from(right));
            assert_eq!(divide(&l, &r), Ok(quotient.into()), "{left} div {right}");
            assert_eq!(modulo(&l, &r), Ok(remainder.into()), "{left} mod {right}");
        }
    }

    #[test]
    fn integer_results_always_exist_but_for_division_by_zero() {
        let (max, min) = (Integer::from(i64::MAX), Integer::from(i64::MIN));
        assert_eq!(add(&max, &1.into()).to_string(), "9223372036854775808");
        assert_eq!(
            subtract(&min, &1.into()).to_string(),
            "-9223372036854775809"
        );
        assert_eq!(negate(&min).to_string(), "9223372036854775808");
        assert_eq!(
            multiply(&max, &2.into()).to_string(),
            "18446744073709551614"
        );
        assert_eq!(divide(&min, &(-1).into()), Ok(negate(&min)));
        assert_eq!(modulo(&min, &(-1).into()), Ok(0.into()));
        assert_eq!(divide(&1.into(), &0.into()), Err(Undefined::DivisionByZero));
        assert_eq!(modulo(&1.into(), &0.into()), Err(Undefined::DivisionByZero));
    }

    #[test]
    fn concatenation_joins_texts() {
        let joined = concatenate(&Text::literal("Hello, "), &Text::from("world!"));
        assert_eq!(joined.as_str(), "Hello, world!");
    }
}
