//! Relations that stand for operators.
//!
//! Algebra A has no restriction or extension operator of its own. Instead it treats an operator
//! as a relation: `=` is the relation of every pair of equal values, under two attribute names,
//! and `+` the relation of every `{left, right, add}` that add up. Such a relation is a
//! *relconst*, a relation constant (Algebra A calls it a relcon), and ◄AND► with one does the
//! work of WHERE and EXTEND (*The Third Manifesto*, Appendix A). With `ADD{a, b, c}` standing
//! for the relconst of `+` with its roles `left`, `right`, and `add` named `a`, `b`, and `c`:
//!
//! - `R ◄AND► ADD{a, b, c}`, where R has all three, keeps the tuples of R in which `a + b = c`:
//!   R WHERE a + b = c.
//! - The same, where R has `a` and `b`, extends each tuple of R with `c`: EXTEND R : {c := a + b}.
//! - The same, where R has `a` and `c`, extends each tuple with the `b` that makes the sum: the
//!   operator runs backwards.
//!
//! A relconst is almost always infinite, so it is never built. ◄AND► with one is worked out from
//! the finite operand instead, which must supply a key of the relconst: a set of roles whose
//! values determine the rest (see [`Operator::keys`]). Where the finite operand doesn't supply
//! one, the result can be worked out only if the missing roles' types have few enough values to
//! list, so that every value can be tried; otherwise it is an [`Error::TooMany`]. A tuple whose key has
//! no matching values in the relconst, such as a quotient whose divisor is zero, simply has no
//! match.

use crate::operators::Operator;
use crate::{Attribute, Error, Name, Relation, Tuple, Type, Value};

/// The relconst of an operator, with an attribute name for each of the operator's roles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relconst {
    pub operator: Operator,
    /// One name per role, in the order [`Operator::roles`] lists them.
    pub attributes: Vec<Name>,
}

impl Relconst {
    /// The relconst of `operator`, naming its roles `attributes`, in the order
    /// [`Operator::roles`] lists them.
    ///
    /// # Panics
    ///
    /// If there isn't exactly one name per role.
    pub fn new(operator: Operator, attributes: &[&str]) -> Self {
        assert_eq!(
            attributes.len(),
            operator.roles().len(),
            "{operator:?} has the roles {:?}",
            operator.roles()
        );

        Relconst {
            operator,
            attributes: attributes.iter().map(|&name| name.into()).collect(),
        }
    }

    /// `left = right`
    pub fn equal(left: &str, right: &str) -> Self {
        Relconst::new(Operator::Equal, &[left, right])
    }

    /// `left <> right`
    pub fn not_equal(left: &str, right: &str) -> Self {
        Relconst::new(Operator::NotEqual, &[left, right])
    }

    /// `left < right`
    pub fn less(left: &str, right: &str) -> Self {
        Relconst::new(Operator::Less, &[left, right])
    }

    /// `left <= right`
    pub fn less_or_equal(left: &str, right: &str) -> Self {
        Relconst::new(Operator::LessOrEqual, &[left, right])
    }

    /// `left > right`
    pub fn greater(left: &str, right: &str) -> Self {
        Relconst::new(Operator::Greater, &[left, right])
    }

    /// `left >= right`
    pub fn greater_or_equal(left: &str, right: &str) -> Self {
        Relconst::new(Operator::GreaterOrEqual, &[left, right])
    }

    /// `result = left + right`
    pub fn add(left: &str, right: &str, result: &str) -> Self {
        Relconst::new(Operator::Add, &[left, right, result])
    }

    /// `result = left - right`
    pub fn subtract(left: &str, right: &str, result: &str) -> Self {
        Relconst::new(Operator::Subtract, &[left, right, result])
    }

    /// `result = left * right`
    pub fn multiply(left: &str, right: &str, result: &str) -> Self {
        Relconst::new(Operator::Multiply, &[left, right, result])
    }

    /// `result = left div right`
    pub fn divide(left: &str, right: &str, result: &str) -> Self {
        Relconst::new(Operator::Divide, &[left, right, result])
    }

    /// `result = left mod right`
    pub fn modulo(left: &str, right: &str, result: &str) -> Self {
        Relconst::new(Operator::Modulo, &[left, right, result])
    }

    /// `result = left || right`
    pub fn concatenate(left: &str, right: &str, result: &str) -> Self {
        Relconst::new(Operator::Concatenate, &[left, right, result])
    }

    /// `result = -operand`
    pub fn negate(operand: &str, result: &str) -> Self {
        Relconst::new(Operator::Negate, &[operand, result])
    }

    /// `result = +operand`
    pub fn identity(operand: &str, result: &str) -> Self {
        Relconst::new(Operator::Identity, &[operand, result])
    }
}

/// `r ◄AND► c`.
///
/// If `r` has all of the relconst's attributes, this keeps the tuples of `r` that the relconst
/// contains. If it has the attributes of one of the relconst's keys, each tuple is extended
/// with the values of the missing attributes that the key determines, and kept only if there
/// are such values and they agree with any other attributes `r` has. Otherwise each tuple is
/// extended with every combination of values of the missing attributes that the relconst
/// contains, provided their types have finitely many values.
pub fn and_relconst(r: &Relation, c: &Relconst) -> Result<Relation, Error> {
    for (i, name) in c.attributes.iter().enumerate() {
        if c.attributes[..i].contains(name) {
            return Err(Error::DuplicateAttribute(name.clone()));
        }
    }

    // Where each role is in `r`, if `r` has it, and the types the signature gives the roles.
    let positions: Vec<Option<usize>> = c.attributes.iter().map(|a| r.position(a)).collect();
    let types = signature(r, c, &positions)?;
    let missing: Vec<usize> = (0..positions.len())
        .filter(|&role| positions[role].is_none())
        .collect();

    // Every value is supplied, so this is a restriction. Keeping some of the tuples leaves them
    // in order.
    if missing.is_empty() {
        return Ok(Relation::from_sorted(
            r.layout_arc(),
            keep(r, c.operator, &positions, true),
        ));
    }

    // The missing roles are added after `r`'s attributes, in role order. Each tuple of `r`
    // keeps its place at the front of the tuples it is extended to, and the values appended to
    // one tuple come in sorted order, so the result needs no sort of its own.
    let layout = r
        .layout()
        .iter()
        .cloned()
        .chain(missing.iter().map(|&role| Attribute {
            name: c.attributes[role].clone(),
            ty: types[role].clone(),
        }))
        .collect();

    let key = c
        .operator
        .keys(types)
        .iter()
        .find(|key| key.iter().all(|&role| positions[role].is_some()));
    let body = match key {
        Some(key) => extend_from_key(r, c.operator, key, &positions),
        None => extend_by_trying(r, c, &positions, &missing, types)?,
    };

    Ok(Relation::from_sorted(layout, body))
}

/// `r ◄AND► (◄NOT► c)`. For a comparison, that is ◄AND► with the complementary comparison:
/// `r WHERE NOT (a = b)` is `r WHERE a <> b`. For any other operator, `r` must have all of the
/// relconst's attributes, and the result is the tuples of `r` that the relconst doesn't
/// contain.
pub fn and_not_relconst(r: &Relation, c: &Relconst) -> Result<Relation, Error> {
    if let Some(complement) = c.operator.complement() {
        let complement = Relconst {
            operator: complement,
            attributes: c.attributes.clone(),
        };
        return and_relconst(r, &complement);
    }

    let positions: Vec<Option<usize>> = c.attributes.iter().map(|a| r.position(a)).collect();
    signature(r, c, &positions)?;
    if let Some(role) = positions.iter().position(Option::is_none) {
        return Err(Error::TooMany {
            operator: "◄NOT►",
            attribute: c.attributes[role].clone(),
        });
    }

    Ok(Relation::from_sorted(
        r.layout_arc(),
        keep(r, c.operator, &positions, false),
    ))
}

/// The tuples of `r`, which has every role of `operator` at `positions`, that the operator's
/// relation contains, or with `wanted` false, those it doesn't.
fn keep(r: &Relation, operator: Operator, positions: &[Option<usize>], wanted: bool) -> Vec<Tuple> {
    let at: Vec<usize> = positions.iter().flatten().copied().collect();

    // A comparison is decided by its two values alone, so it is picked once rather than for
    // every tuple.
    if let (Some(compare), &[x, y]) = (comparison(operator), at.as_slice()) {
        return r
            .tuples()
            .iter()
            .filter(|tuple| compare(&tuple[x], &tuple[y]) == wanted)
            .cloned()
            .collect();
    }

    let mut values: Vec<&Value> = Vec::with_capacity(at.len());
    r.tuples()
        .iter()
        .filter(|tuple| {
            values.clear();
            values.extend(at.iter().map(|&p| &tuple[p]));
            operator.contains(&values) == wanted
        })
        .cloned()
        .collect()
}

/// The test of a comparison between two values, for a comparison.
fn comparison(operator: Operator) -> Option<fn(&Value, &Value) -> bool> {
    match operator {
        Operator::Equal => Some(|x, y| x == y),
        Operator::NotEqual => Some(|x, y| x != y),
        Operator::Less => Some(|x, y| x < y),
        Operator::LessOrEqual => Some(|x, y| x <= y),
        Operator::Greater => Some(|x, y| x > y),
        Operator::GreaterOrEqual => Some(|x, y| x >= y),
        _ => None,
    }
}

/// The types of the relconst's roles: those of the operator's signature that agrees with the
/// types `r` gives the roles it has. The type of any one role determines the signature, so at
/// most one agrees.
fn signature(
    r: &Relation,
    c: &Relconst,
    positions: &[Option<usize>],
) -> Result<&'static [Type], Error> {
    // With none of the roles in `r`, every value of every role would be tried, and not even
    // their types are known.
    if positions.iter().all(Option::is_none) {
        return Err(Error::TooMany {
            operator: "◄AND►",
            attribute: c.attributes[0].clone(),
        });
    }

    let given = |role: usize| positions[role].map(|p| &r.layout()[p].ty);
    c.operator
        .signatures()
        .iter()
        .find(|signature| {
            (0..positions.len()).all(|role| given(role).is_none_or(|ty| *ty == signature[role]))
        })
        .copied()
        .ok_or_else(|| Error::Signature {
            operator: c.operator.symbol(),
            types: (0..positions.len())
                .filter_map(|role| given(role).map(|ty| (c.attributes[role].clone(), ty.clone())))
                .collect(),
        })
}

/// Each tuple of `r` extended with the values of the missing roles that `key` determines, or
/// dropped if there are none, or if they disagree with the other roles `r` has.
fn extend_from_key(
    r: &Relation,
    operator: Operator,
    key: &[usize],
    positions: &[Option<usize>],
) -> Vec<Tuple> {
    // Where the key's values are in each tuple, and for each role outside the key, in role
    // order, where `r` has it, if it does. Working these out once keeps the loop over the
    // tuples to the evaluation itself.
    let key_at: Vec<usize> = key
        .iter()
        .map(|&role| positions[role].expect("a key role"))
        .collect();
    let others: Vec<Option<usize>> = (0..positions.len())
        .filter(|role| !key.contains(role))
        .map(|role| positions[role])
        .collect();
    let width = r.degree() + positions.iter().filter(|p| p.is_none()).count();

    let mut known: Vec<&Value> = Vec::with_capacity(key.len());
    let mut found: Vec<Value> = Vec::with_capacity(others.len());
    let mut body = Vec::with_capacity(r.cardinality());
    'tuples: for tuple in r.tuples() {
        known.clear();
        known.extend(key_at.iter().map(|&p| &tuple[p]));
        found.clear();
        if !operator.evaluate(key, &known, &mut found) {
            continue;
        }

        // A role `r` has must agree with the value the key determines for it, and a role it
        // doesn't have is added. The extended tuple is allocated at its final size, so that
        // turning it into a tuple doesn't copy it again.
        let mut extended: Vec<Value> = Vec::with_capacity(width);
        extended.extend_from_slice(tuple);
        for (value, position) in found.drain(..).zip(&others) {
            match position {
                Some(p) if tuple[*p] != value => continue 'tuples,
                Some(_) => {}
                None => extended.push(value),
            }
        }

        body.push(extended.into());
    }

    body
}

/// Each tuple of `r` extended with every combination of values of the missing roles that the
/// relconst contains, trying every value of their types, which must have finitely many.
fn extend_by_trying(
    r: &Relation,
    c: &Relconst,
    positions: &[Option<usize>],
    missing: &[usize],
    types: &[Type],
) -> Result<Vec<Tuple>, Error> {
    // Every combination of values of the missing roles, in sorted order.
    let mut combinations: Vec<Vec<Value>> = vec![Vec::new()];
    for &role in missing {
        let values = types[role].values().ok_or_else(|| Error::TooMany {
            operator: "◄AND►",
            attribute: c.attributes[role].clone(),
        })?;
        combinations = combinations
            .into_iter()
            .flat_map(|combination| {
                values.iter().map(move |value| {
                    let mut longer = combination.clone();
                    longer.push(value.clone());
                    longer
                })
            })
            .collect();
    }

    let mut body = Vec::new();
    let mut values: Vec<&Value> = Vec::with_capacity(positions.len());
    for tuple in r.tuples() {
        for combination in &combinations {
            values.clear();
            let mut tried = combination.iter();
            for position in positions {
                match position {
                    Some(p) => values.push(&tuple[*p]),
                    None => values.push(tried.next().expect("a value for every missing role")),
                }
            }
            if c.operator.contains(&values) {
                body.push(tuple.iter().chain(combination).cloned().collect());
            }
        }
    }

    Ok(body)
}
