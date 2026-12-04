//! The operators of Algebra A, over finite relations.
//!
//! Algebra A (*The Third Manifesto*, Appendix A) needs only ◄AND►, ◄OR►, ◄NOT►, ◄RENAME►,
//! ◄REMOVE►, ◄COMPOSE► and ◄TCLOSE►. Restriction, extension and summarization are all special
//! cases of ◄AND►, with relations that stand for operators; those aren't supported yet.
//!
//! ◄NOT► and ◄OR► can produce infinite relations. Here they succeed only when every attribute
//! they make range over all the values of its type has finitely many values (such as
//! `Boolean`); otherwise they return [`Error::Infinite`]. Most practical uses of ◄NOT► have the
//! form `a ◄AND► (◄NOT► b)`, which [`and_not`] computes without ever building `◄NOT► b`.
//!
//! The binary operators work by merging. Each one first lays out its inputs with the attributes
//! they share at the front (see [`Relation::with_prefix`]). Because every relation keeps its
//! tuples sorted in layout order, tuples that agree on the shared attributes are then adjacent
//! in both inputs, and one forward pass over each finds every match. An input that is already
//! laid out that way is used as it is, so choosing good layouts upstream saves sorting here.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::{Attribute, Error, Name, Relation, Tuple, Value};

/// ◄RENAME►: `r` with attribute `from` renamed to `to`.
///
/// Renaming an attribute to its own name is allowed and gives back `r` unchanged.
pub fn rename(r: &Relation, from: &str, to: &str) -> Result<Relation, Error> {
    let pos = r
        .position(from)
        .ok_or_else(|| Error::UnknownAttribute(from.into()))?;

    // Check for the identity case first, since otherwise `to` would look like a duplicate of
    // itself. The clone only copies two reference-counted pointers.
    if from == to {
        return Ok(r.clone());
    }

    if r.position(to).is_some() {
        return Err(Error::DuplicateAttribute(to.into()));
    }

    // Only the name changes. The attribute keeps its position, so the tuples are still in
    // sorted order and can be shared with `r`.
    let mut layout = r.layout().to_vec();
    layout[pos].name = to.into();

    Ok(r.with_layout(layout.into()))
}

/// ◄REMOVE►: `r` without the named attributes.
///
/// Algebra A removes one attribute at a time; removing several at once gives the same result
/// as removing them one after another. Naming an attribute more than once is harmless.
///
/// This always copies the tuples. Once relations know their keys, removing attributes that
/// follow a key leading the layout could instead just hide them: the tuples would stay distinct
/// and sorted, so nothing would need copying.
pub fn remove<S: AsRef<str>>(r: &Relation, names: &[S]) -> Result<Relation, Error> {
    let mut dropped = vec![false; r.degree()];
    for name in names {
        let name = name.as_ref();
        let pos = r
            .position(name)
            .ok_or_else(|| Error::UnknownAttribute(name.into()))?;
        dropped[pos] = true;
    }

    // Project every tuple onto the attributes that remain, keeping their relative order.
    let kept: Vec<usize> = (0..r.degree()).filter(|&pos| !dropped[pos]).collect();
    let layout: Arc<[Attribute]> = kept.iter().map(|&pos| r.layout()[pos].clone()).collect();
    let body: Vec<Tuple> = r
        .tuples()
        .iter()
        .map(|tuple| kept.iter().map(|&pos| tuple[pos].clone()).collect())
        .collect();

    // If the kept attributes lead the layout, the shortened tuples are still sorted, and any
    // duplicates the projection created are adjacent, so they can be dropped without sorting.
    // Otherwise the tuples have to be sorted again.
    if kept.iter().enumerate().all(|(i, &pos)| i == pos) {
        Ok(Relation::from_sorted_with_duplicates(layout, body))
    } else {
        Ok(Relation::from_unsorted(layout, body))
    }
}

/// ◄AND►: the natural join of `a` and `b`, which is their Cartesian product if they have no
/// attributes in common.
///
/// The result's layout has the common attributes first, then `a`'s other attributes, then
/// `b`'s. An input whose layout already starts with the common attributes is used as it is;
/// otherwise it is re-sorted first.
pub fn and(a: &Relation, b: &Relation) -> Result<Relation, Error> {
    // Lay both inputs out with the common attributes first, so that tuples agreeing on them
    // are adjacent in both.
    let order = merge_order(a, b, common_attributes(a, b)?);
    let a = a.with_prefix(&order)?;
    let b = b.with_prefix(&order)?;
    let k = order.len();

    // Each result tuple is a tuple of `a` followed by the other values of a matching tuple of
    // `b`. The merge produces the pairs in sorted order, so the result needs no sort of its
    // own.
    let layout = a.layout().iter().chain(&b.layout()[k..]).cloned().collect();
    let mut body = Vec::new();
    for_each_match(a.tuples(), b.tuples(), k, |x, y| {
        body.push(x.iter().chain(&y[k..]).cloned().collect());
    });

    Ok(Relation::from_sorted(layout, body))
}

/// `a ◄AND► (◄NOT► b)`: the tuples of `a` that match no tuple of `b`.
///
/// Attributes of `b` that `a` lacks range over every value of their types, so the result is
/// finite only if those types have finitely many values.
pub fn and_not(a: &Relation, b: &Relation) -> Result<Relation, Error> {
    // Join `a` with every combination of values of the attributes only `b` has. After that,
    // `b`'s heading is part of `a`'s, and what remains is a semidifference.
    let extra = missing_from(b, a);
    let a = if extra.is_empty() {
        a.clone()
    } else {
        and(a, &universal(&extra, "◄NOT►")?)?
    };

    // Lay both inputs out with `b`'s attributes first. `b` has no others.
    let order = merge_order(&a, b, common_attributes(&a, b)?);
    let a = a.with_prefix(&order)?;
    let b = b.with_prefix(&order)?;
    let k = order.len();

    // Walk the two sorted inputs together, keeping each tuple of `a` that has no match in `b`.
    // `j` only ever moves forward, because the tuples of `a` arrive in sorted order.
    let (candidates, excluded) = (a.tuples(), b.tuples());
    let mut j = 0;
    let body = candidates
        .iter()
        .filter(|x| {
            while j < excluded.len() && excluded[j][..k] < x[..k] {
                j += 1;
            }
            !(j < excluded.len() && excluded[j][..k] == x[..k])
        })
        .cloned()
        .collect();

    // Filtering keeps the tuples in order, so the result is still sorted.
    Ok(Relation::from_sorted(a.layout_arc(), body))
}

/// ◄NOT►: every tuple over `r`'s heading that isn't in `r`.
///
/// The result is finite only if every attribute's type has finitely many values. In
/// particular, ◄NOT► TABLE_DEE is TABLE_DUM and ◄NOT► TABLE_DUM is TABLE_DEE.
pub fn not(r: &Relation) -> Result<Relation, Error> {
    and_not(&universal(r.layout(), "◄NOT►")?, r)
}

/// ◄OR►: every tuple over the union of the headings that matches a tuple of `a` or a tuple of
/// `b`. When the headings are the same, this is union.
///
/// An attribute only one side has ranges over every value of its type for the other side's
/// tuples, so the result is finite only if such attributes' types have finitely many values.
pub fn or(a: &Relation, b: &Relation) -> Result<Relation, Error> {
    // Attributes the two sides share must have the same type on both.
    common_attributes(a, b)?;

    // Give each side the attributes only the other has, ranging over all their values. After
    // this both sides have the same heading.
    let a_extra = missing_from(b, a);
    let b_extra = missing_from(a, b);
    let a = if a_extra.is_empty() {
        a.clone()
    } else {
        and(a, &universal(&a_extra, "◄OR►")?)?
    };
    let b = if b_extra.is_empty() {
        b.clone()
    } else {
        and(b, &universal(&b_extra, "◄OR►")?)?
    };

    // Lay `b` out like `a`, then merge the two sorted inputs.
    let names: Vec<Name> = a.layout().iter().map(|attr| attr.name.clone()).collect();
    let b = b.with_prefix(&names)?;
    let (x, y) = (a.tuples(), b.tuples());
    let mut body = Vec::with_capacity(x.len() + y.len());
    let (mut i, mut j) = (0, 0);
    while i < x.len() && j < y.len() {
        match x[i].cmp(&y[j]) {
            Ordering::Less => {
                body.push(x[i].clone());
                i += 1;
            }
            Ordering::Greater => {
                body.push(y[j].clone());
                j += 1;
            }
            Ordering::Equal => {
                body.push(x[i].clone()); // in both inputs; keep one copy
                i += 1;
                j += 1;
            }
        }
    }

    // At most one input has tuples left, and they all sort after everything taken so far.
    body.extend_from_slice(&x[i..]);
    body.extend_from_slice(&y[j..]);

    Ok(Relation::from_sorted(a.layout_arc(), body))
}

/// ◄COMPOSE►: `a ◄AND► b` without the attributes they have in common.
pub fn compose(a: &Relation, b: &Relation) -> Result<Relation, Error> {
    let common = common_attributes(a, b)?;

    remove(&and(a, b)?, &common)
}

/// ◄TCLOSE►: the transitive closure of a relation with exactly two attributes of the same type.
///
/// Reading each tuple as an edge from one attribute's value to the other's, the result has a
/// tuple for every path. Which attribute is read as the source doesn't change the result: the
/// closure of the reversed graph is the reverse of the closure, which is the same set of tuples.
pub fn tclose(r: &Relation) -> Result<Relation, Error> {
    let [x, y] = r.layout() else {
        return Err(Error::TCloseHeading);
    };
    if x.ty != y.ty {
        return Err(Error::TCloseHeading);
    }

    // Build the graph, reading each tuple as an edge from its first value to its second.
    let mut successors: HashMap<&Value, Vec<&Value>> = HashMap::new();
    for tuple in r.tuples() {
        successors.entry(&tuple[0]).or_default().push(&tuple[1]);
    }

    // Search from each value that has an edge out of it, collecting everything reachable. A
    // value reaches itself only if it lies on a cycle.
    let mut body = Vec::new();
    for (&from, direct) in &successors {
        let mut reached: HashSet<&Value> = HashSet::new();
        let mut pending = direct.clone();
        while let Some(value) = pending.pop() {
            if reached.insert(value)
                && let Some(next) = successors.get(value)
            {
                pending.extend(next.iter().copied());
            }
        }

        body.extend(
            reached
                .into_iter()
                .map(|to| Tuple::from([from.clone(), to.clone()])),
        );
    }

    // The searches visit values in no particular order, so the result has to be sorted.
    Ok(Relation::from_unsorted(r.layout_arc(), body))
}

/// The names of the attributes `a` and `b` have in common, in `a`'s layout order.
///
/// Fails if a common attribute has a different type on each side, so the binary operators
/// call this before anything else.
fn common_attributes(a: &Relation, b: &Relation) -> Result<Vec<Name>, Error> {
    let mut common = Vec::new();
    for attr in a.layout() {
        if let Some(pos) = b.position(&attr.name) {
            let other = &b.layout()[pos];
            if other.ty != attr.ty {
                return Err(Error::ConflictingTypes {
                    attribute: attr.name.clone(),
                    left: attr.ty,
                    right: other.ty,
                });
            }

            common.push(attr.name.clone());
        }
    }

    Ok(common)
}

/// The attributes of `from` that `to` doesn't have.
fn missing_from(from: &Relation, to: &Relation) -> Vec<Attribute> {
    from.layout()
        .iter()
        .filter(|attr| to.position(&attr.name).is_none())
        .cloned()
        .collect()
}

/// Chooses the order of the common attributes for merging `a` and `b`.
///
/// `common` must be the common attributes in `a`'s layout order, as [`common_attributes`]
/// returns them. That order is kept unless only `b` already leads with the common attributes,
/// in which case `b`'s order is used instead, so that at least one input needn't be re-sorted.
fn merge_order(a: &Relation, b: &Relation, common: Vec<Name>) -> Vec<Name> {
    let k = common.len();
    let leads = |r: &Relation| {
        r.layout()[..k]
            .iter()
            .all(|attr| common.contains(&attr.name))
    };

    if !leads(a) && leads(b) {
        b.layout()[..k]
            .iter()
            .map(|attr| attr.name.clone())
            .collect()
    } else {
        common
    }
}

/// Calls `f` for every pair of tuples from `a` and `b` that agree on their first `k` values,
/// in sorted order.
///
/// Both inputs must be sorted. Within a group of pairs that agree, `a`'s tuples vary slowest,
/// so if `f` concatenates the pair the results come out sorted too.
fn for_each_match(a: &[Tuple], b: &[Tuple], k: usize, mut f: impl FnMut(&Tuple, &Tuple)) {
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i][..k].cmp(&b[j][..k]) {
            // Everything left in the other input sorts after this tuple, so it has no match.
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,

            // Both inputs have a run of tuples with this key. Pair every tuple of one run with
            // every tuple of the other, then move past both runs.
            Ordering::Equal => {
                let a_run = run_length(&a[i..], k);
                let b_run = run_length(&b[j..], k);
                for x in &a[i..i + a_run] {
                    for y in &b[j..j + b_run] {
                        f(x, y);
                    }
                }

                i += a_run;
                j += b_run;
            }
        }
    }
}

/// How many tuples at the start of `tuples` share the first tuple's first `k` values.
///
/// `tuples` must be sorted and not empty.
fn run_length(tuples: &[Tuple], k: usize) -> usize {
    tuples
        .iter()
        .take_while(|tuple| tuple[..k] == tuples[0][..k])
        .count()
}

/// The relation of every tuple over `attrs`, or [`Error::Infinite`] if some attribute's type
/// has infinitely many values. `operator` names the operator to blame in that error.
fn universal(attrs: &[Attribute], operator: &'static str) -> Result<Relation, Error> {
    // Start from TABLE_DEE, the identity for ◄AND►, and join in one attribute at a time. Each
    // attribute contributes a one-attribute relation holding every value of its type.
    let mut result = Relation::dee();
    for attr in attrs {
        let values = attr.ty.values().ok_or_else(|| Error::Infinite {
            operator,
            attribute: attr.name.clone(),
        })?;
        let column = Relation::from_unsorted(
            Arc::from([attr.clone()]),
            values.into_iter().map(|v| Tuple::from([v])).collect(),
        );

        result = and(&result, &column)?;
    }

    Ok(result)
}
