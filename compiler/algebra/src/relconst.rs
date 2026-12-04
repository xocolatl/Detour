//! Relations that stand for operators.
//!
//! Algebra A has no restriction or extension operator of its own. Instead it treats an operator
//! as a relation: `=` is the relation of every pair of equal values, under two attribute names.
//! Such a relation is a *relconst*, a relation constant (Algebra A calls it a relcon), and
//! ◄AND► with one does the work of WHERE and EXTEND (*The Third Manifesto*, Appendix A). With
//! `EQUAL{a, b}` standing for the relconst of `=` over attributes `a` and `b`:
//!
//! - `R ◄AND► EQUAL{a, b}`, where R has both `a` and `b`, keeps the tuples of R in which they
//!   are equal: R WHERE a = b.
//! - The same, where R has `a` but not `b`, extends each tuple of R with `b` equal to `a`:
//!   EXTEND R : {b := a}.
//!
//! A relconst is almost always infinite, so it is never built. ◄AND► with one is worked out from
//! the finite operand instead, which must supply enough of the relconst's attributes to determine
//! the rest; in Algebra A's terms, it must supply a key of the relconst. For `=`, either attribute
//! is a key, since one value determines the other. For `<>` and the orderings, only both
//! together are. Where the
//! finite operand doesn't supply a key, the result is finite only if the missing attributes'
//! types have finitely many values, so that every value can be tried; otherwise it is an
//! [`Error::Infinite`].
//!
//! So far the relconsts are the comparisons `=`, `<>`, `<`, `<=`, `>`, and `>=`. The orderings
//! compare values of a type in the order they sort in: integers by number, text by its
//! characters, and `false` before `true`. Arithmetic, such as Algebra A's `PLUS{x, y, z}`,
//! comes later.

use crate::{Attribute, Error, Name, Relation, Tuple, Value};

/// The comparisons that relconsts can stand for, each between a left and a right value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
}

impl Comparison {
    fn holds(self, x: &Value, y: &Value) -> bool {
        match self {
            Comparison::Equal => x == y,
            Comparison::NotEqual => x != y,
            Comparison::Less => x < y,
            Comparison::LessOrEqual => x <= y,
            Comparison::Greater => x > y,
            Comparison::GreaterOrEqual => x >= y,
        }
    }

    /// The comparison that holds exactly when this one doesn't.
    fn complement(self) -> Self {
        match self {
            Comparison::Equal => Comparison::NotEqual,
            Comparison::NotEqual => Comparison::Equal,
            Comparison::Less => Comparison::GreaterOrEqual,
            Comparison::LessOrEqual => Comparison::Greater,
            Comparison::Greater => Comparison::LessOrEqual,
            Comparison::GreaterOrEqual => Comparison::Less,
        }
    }
}

/// The relconst of a comparison: the relation of every pair of values, as attributes `left` and
/// `right`, for which the comparison holds. Both attributes have the same type, whatever type
/// the finite operand of ◄AND► gives them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relconst {
    pub comparison: Comparison,
    pub left: Name,
    pub right: Name,
}

impl Relconst {
    pub fn new(comparison: Comparison, left: &str, right: &str) -> Self {
        Relconst {
            comparison,
            left: left.into(),
            right: right.into(),
        }
    }

    /// `left = right`
    pub fn equal(left: &str, right: &str) -> Self {
        Relconst::new(Comparison::Equal, left, right)
    }

    /// `left <> right`
    pub fn not_equal(left: &str, right: &str) -> Self {
        Relconst::new(Comparison::NotEqual, left, right)
    }

    /// `left < right`
    pub fn less(left: &str, right: &str) -> Self {
        Relconst::new(Comparison::Less, left, right)
    }

    /// `left <= right`
    pub fn less_or_equal(left: &str, right: &str) -> Self {
        Relconst::new(Comparison::LessOrEqual, left, right)
    }

    /// `left > right`
    pub fn greater(left: &str, right: &str) -> Self {
        Relconst::new(Comparison::Greater, left, right)
    }

    /// `left >= right`
    pub fn greater_or_equal(left: &str, right: &str) -> Self {
        Relconst::new(Comparison::GreaterOrEqual, left, right)
    }

    /// ◄NOT►: the relconst of every pair of values this one leaves out.
    pub fn complement(&self) -> Self {
        Relconst {
            comparison: self.comparison.complement(),
            ..self.clone()
        }
    }
}

/// `r ◄AND► c`.
///
/// If `r` has both of the relconst's attributes, this keeps the tuples of `r` for which the
/// comparison holds. If it has one, each tuple is extended with every value of the other
/// attribute for which the comparison holds: a copy of the value for `=`, or, for any other
/// comparison, each value of the type it holds for, provided the type has finitely many.
pub fn and_relconst(r: &Relation, c: &Relconst) -> Result<Relation, Error> {
    if c.left == c.right {
        return Err(Error::DuplicateAttribute(c.left.clone()));
    }

    let left = r.position(&c.left);
    let right = r.position(&c.right);
    match (left, right) {
        // Both values are supplied, so this is a restriction. Keeping some of the tuples
        // leaves them in order.
        (Some(l), Some(rt)) => {
            let (left_type, right_type) = (r.layout()[l].ty, r.layout()[rt].ty);
            if left_type != right_type {
                return Err(Error::ConflictingTypes {
                    attribute: c.right.clone(),
                    left: left_type,
                    right: right_type,
                });
            }

            let body = r
                .tuples()
                .iter()
                .filter(|tuple| c.comparison.holds(&tuple[l], &tuple[rt]))
                .cloned()
                .collect();

            Ok(Relation::from_sorted(r.layout_arc(), body))
        }

        // One value is supplied, so this is an extension: the missing attribute is added, with
        // the type of the one supplied.
        (Some(known), None) | (None, Some(known)) => {
            let known_is_left = left.is_some();
            let missing = if known_is_left { &c.right } else { &c.left };
            let attribute = Attribute {
                name: missing.clone(),
                ty: r.layout()[known].ty,
            };

            // `=` determines the missing value: it is a copy of the known one. Any other
            // comparison leaves the missing value ranging over its whole type, which has to be
            // finite.
            let candidates = match c.comparison {
                Comparison::Equal => None,
                _ => Some(attribute.ty.values().ok_or_else(|| Error::Infinite {
                    operator: "◄AND►",
                    attribute: missing.clone(),
                })?),
            };

            // Appending a value to each tuple keeps the tuples in order, and the candidate
            // values come in sorted order, so the result needs no sort of its own.
            let layout = r.layout().iter().cloned().chain([attribute]).collect();
            let mut body: Vec<Tuple> = Vec::new();
            for tuple in r.tuples() {
                let value = &tuple[known];
                let extend = |extra: &Value| tuple.iter().chain([extra]).cloned().collect();
                match &candidates {
                    None => body.push(extend(value)),
                    Some(values) => {
                        for candidate in values {
                            let (x, y) = if known_is_left {
                                (value, candidate)
                            } else {
                                (candidate, value)
                            };
                            if c.comparison.holds(x, y) {
                                body.push(extend(candidate));
                            }
                        }
                    }
                }
            }

            Ok(Relation::from_sorted(layout, body))
        }

        // Neither value is supplied: both would range over every value of a type that isn't
        // even known.
        (None, None) => Err(Error::Infinite {
            operator: "◄AND►",
            attribute: c.left.clone(),
        }),
    }
}

/// `r ◄AND► (◄NOT► c)`, which is ◄AND► with the complementary relconst: `r WHERE NOT (a = b)`
/// is `r WHERE a <> b`.
pub fn and_not_relconst(r: &Relation, c: &Relconst) -> Result<Relation, Error> {
    and_relconst(r, &c.complement())
}
