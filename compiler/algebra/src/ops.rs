//! The operators of Algebra A, over finite relations.
//!
//! Algebra A (*The Third Manifesto*, Appendix A) needs only ◄AND►, ◄OR►, ◄NOT►, ◄RENAME►,
//! ◄REMOVE►, ◄COMPOSE►, and ◄TCLOSE►. Restriction, extension, and summarization are all special
//! cases of ◄AND►, with relations that stand for operators. Those relations live in the
//! relconst module, which so far covers comparisons; summarization isn't supported yet.
//!
//! ◄NOT► and ◄OR► can produce infinite relations. Here they succeed only when every attribute
//! they make range over all the values of its type has few enough values to list (such as
//! `Boolean`); otherwise they return [`Error::TooMany`]. Most practical uses of ◄NOT► have the
//! form `a ◄AND► (◄NOT► b)`, which [`and_not`] computes without ever building `◄NOT► b`.
//!
//! GROUP and UNGROUP aren't part of Algebra A, which *The Third Manifesto* defines them on top
//! of. They are here so that relation-valued attributes can be built and flattened a relation at a
//! time; see [`group`] and [`ungroup`]. So are WRAP and UNWRAP, for tuple-valued attributes; see
//! [`wrap`] and [`unwrap`]. Nor are EXTEND and REPLACE, which Algebra A does with
//! ◄AND► and relations that stand for operators. They are here for values computed by code the
//! engine can't see into, as a compiled program's expressions are; see [`extend`] and
//! [`replace`].
//!
//! The binary operators work by merging. Each one first lays out its inputs with the attributes
//! they share at the front (see [`Relation::with_prefix`]). Because every relation keeps its
//! tuples sorted in layout order, tuples that agree on the shared attributes are then adjacent
//! in both inputs, and one forward pass over each finds every match. An input that is already
//! laid out that way is used as it is, so choosing good layouts upstream saves sorting here.

use std::cmp::Ordering;
use std::sync::Arc;

use crate::relation::fits;
use crate::{Attribute, Error, Heading, Name, Relation, Tuple, TupleValue, Type, Value};

/// GROUP: the tuples of `r` gathered by the values of its attributes other than `names`, each
/// group as one tuple whose attribute `name` holds the group's values of `names`, as a relation.
/// A group has at least one tuple, so no `name` is empty. With no other attributes, every tuple
/// is in one group, so `r` is one tuple holding all of it, unless it is empty.
///
/// `r` is laid out with the other attributes first, so that each group is a run of adjacent
/// tuples, and within a run, the values of `names` are already in order, so each group's relation
/// is built without sorting.
pub fn group<S: AsRef<str>>(r: &Relation, names: &[S], name: &str) -> Result<Relation, Error> {
    let gathered = gathered(r, names, name)?;
    let kept: Vec<&str> = r
        .layout()
        .iter()
        .zip(&gathered)
        .filter(|(_, gathered)| !**gathered)
        .map(|(attribute, _)| &*attribute.name)
        .collect();

    let r = r.with_prefix(&kept)?;
    let width = kept.len();
    let inner_layout: Arc<[Attribute]> = r.layout()[width..].into();
    let heading = Heading::new(inner_layout.to_vec())?;
    let mut layout = r.layout()[..width].to_vec();
    layout.push(Attribute::new(name, Type::Relation(heading)));

    let mut body: Vec<Tuple> = Vec::new();
    for run in r.tuples().chunk_by(|a, b| a[..width] == b[..width]) {
        let members: Vec<Tuple> = run.iter().map(|tuple| tuple[width..].into()).collect();
        let members = Relation::from_sorted(inner_layout.clone(), members);
        let mut tuple = run[0][..width].to_vec();
        tuple.push(Value::from(members));
        body.push(tuple.into());
    }

    // The runs are in order of their values of the kept attributes, which are distinct, so the
    // grouped tuples are in order too.
    Ok(Relation::from_sorted(layout.into(), body))
}

/// Which of `r`'s attributes, by their places in its layout, are the attributes `names` that
/// GROUP or WRAP gathers into one, `name`, each named once, none of those it keeps named `name`.
fn gathered<S: AsRef<str>>(r: &Relation, names: &[S], name: &str) -> Result<Vec<bool>, Error> {
    let mut gathered = vec![false; r.degree()];
    for attribute in names {
        let attribute = attribute.as_ref();
        let pos = r
            .position(attribute)
            .ok_or_else(|| Error::UnknownAttribute(attribute.into()))?;
        if gathered[pos] {
            return Err(Error::DuplicateAttribute(attribute.into()));
        }
        gathered[pos] = true;
    }
    let clashes = r
        .layout()
        .iter()
        .zip(&gathered)
        .any(|(attribute, gathered)| !gathered && &*attribute.name == name);
    if clashes {
        return Err(Error::DuplicateAttribute(name.into()));
    }
    Ok(gathered)
}

/// WRAP: each tuple of `r` with its attributes `names` gathered into one, `name`, whose value is
/// the tuple of their values. The result has a tuple for each of `r`'s.
pub fn wrap<S: AsRef<str>>(r: &Relation, names: &[S], name: &str) -> Result<Relation, Error> {
    let gathered = gathered(r, names, name)?;
    let kept: Vec<usize> = (0..r.degree()).filter(|&pos| !gathered[pos]).collect();
    let heading = Heading::new(
        (0..r.degree())
            .filter(|&pos| gathered[pos])
            .map(|pos| r.layout()[pos].clone())
            .collect(),
    )?;
    // A tuple's values are in the order of its heading's attributes.
    let wrapped: Vec<usize> = heading
        .attributes()
        .iter()
        .filter_map(|attribute| r.position(&attribute.name))
        .collect();

    let mut layout: Vec<Attribute> = kept.iter().map(|&pos| r.layout()[pos].clone()).collect();
    layout.push(Attribute::new(name, Type::Tuple(heading.clone())));
    let mut body: Vec<Tuple> = Vec::with_capacity(r.cardinality());
    for tuple in r.tuples() {
        let mut values: Vec<Value> = kept.iter().map(|&pos| tuple[pos].clone()).collect();
        let inner = wrapped.iter().map(|&pos| tuple[pos].clone()).collect();
        values.push(Value::from(TupleValue::new(heading.clone(), inner)?));
        body.push(values.into());
    }

    Ok(Relation::from_unsorted(layout.into(), body))
}

/// UNWRAP: each tuple of `r` with its attribute `name`, whose values are tuples, replaced by that
/// tuple's attributes. The result has a tuple for each of `r`'s, and unwrapping what WRAP wrapped
/// gives back the relation it wrapped.
pub fn unwrap(r: &Relation, name: &str) -> Result<Relation, Error> {
    let pos = r
        .position(name)
        .ok_or_else(|| Error::UnknownAttribute(name.into()))?;
    let Type::Tuple(heading) = &r.layout()[pos].ty else {
        return Err(Error::NotTupleValued(name.into()));
    };

    let mut layout: Vec<Attribute> = r.layout().to_vec();
    layout.remove(pos);
    for attribute in heading.attributes() {
        if layout.iter().any(|other| other.name == attribute.name) {
            return Err(Error::DuplicateAttribute(attribute.name.clone()));
        }
    }
    layout.extend(heading.attributes().iter().cloned());

    let mut body: Vec<Tuple> = Vec::with_capacity(r.cardinality());
    for tuple in r.tuples() {
        let Value::Tuple(inner) = &tuple[pos] else {
            unreachable!("a value of a tuple-valued attribute that isn't a tuple");
        };
        let mut values: Vec<Value> = Vec::with_capacity(layout.len());
        values.extend(tuple[..pos].iter().cloned());
        values.extend(tuple[pos + 1..].iter().cloned());
        values.extend(inner.values().iter().cloned());
        body.push(values.into());
    }

    Ok(Relation::from_unsorted(layout.into(), body))
}

/// UNGROUP: each tuple of `r` with its attribute `name`, whose values are relations, replaced by
/// each tuple of that relation in turn. A tuple whose relation is empty pairs with nothing, so it
/// goes. Ungrouping what GROUP grouped gives back the relation it grouped.
pub fn ungroup(r: &Relation, name: &str) -> Result<Relation, Error> {
    let pos = r
        .position(name)
        .ok_or_else(|| Error::UnknownAttribute(name.into()))?;
    let Type::Relation(heading) = &r.layout()[pos].ty else {
        return Err(Error::NotRelationValued(name.into()));
    };

    let mut layout: Vec<Attribute> = r.layout().to_vec();
    layout.remove(pos);
    for attribute in heading.attributes() {
        if layout.iter().any(|other| other.name == attribute.name) {
            return Err(Error::DuplicateAttribute(attribute.name.clone()));
        }
    }
    layout.extend(heading.attributes().iter().cloned());

    // A relation that is a value is laid out in the order of its attributes' names, which is the
    // heading's, so its tuples' values go on in that order.
    let mut body: Vec<Tuple> = Vec::new();
    for tuple in r.tuples() {
        let Value::Relation(members) = &tuple[pos] else {
            unreachable!("a value of a relation-valued attribute that isn't a relation");
        };
        for member in members.relation().tuples() {
            let mut values: Vec<Value> = Vec::with_capacity(layout.len());
            values.extend(tuple[..pos].iter().cloned());
            values.extend(tuple[pos + 1..].iter().cloned());
            values.extend(member.iter().cloned());
            body.push(values.into());
        }
    }

    Ok(Relation::from_unsorted(layout.into(), body))
}

/// EXTEND: each tuple of `r` with the attributes `attributes` added, whose values `values`
/// computes from the tuple, one for each, in their order. The result has a tuple for each of
/// `r`'s.
pub fn extend(
    r: &Relation,
    attributes: &[Attribute],
    mut values: impl FnMut(&Tuple) -> Vec<Value>,
) -> Result<Relation, Error> {
    extend_where(r, attributes, |tuple| Some(values(tuple)))
}

/// EXTEND where the values may be missing: each tuple of `r` that `values` computes values from,
/// one for each of `attributes`, in their order, with them added, and none of those it computes
/// none from, as for a function that has no result for some arguments.
///
/// The new attributes go after `r`'s, so the tuples, extended, stay in order.
pub fn extend_where(
    r: &Relation,
    attributes: &[Attribute],
    mut values: impl FnMut(&Tuple) -> Option<Vec<Value>>,
) -> Result<Relation, Error> {
    for (i, attribute) in attributes.iter().enumerate() {
        if r.position(&attribute.name).is_some()
            || attributes[..i].iter().any(|a| a.name == attribute.name)
        {
            return Err(Error::DuplicateAttribute(attribute.name.clone()));
        }
    }

    let mut layout = r.layout().to_vec();
    layout.extend(attributes.iter().cloned());
    let mut body: Vec<Tuple> = Vec::with_capacity(r.cardinality());
    for tuple in r.tuples() {
        let Some(added) = values(tuple) else {
            continue;
        };
        fits(attributes, &added)?;
        let mut extended = Vec::with_capacity(layout.len());
        extended.extend(tuple.iter().cloned());
        extended.extend(added);
        body.push(extended.into());
    }

    Ok(Relation::from_sorted(layout.into(), body))
}

/// RESTRICT: the tuples of `r` that `keep` keeps, which code outside the engine decides. The
/// result has `r`'s heading.
///
/// Filtering keeps the tuples in the order they are in, so the result is sorted as `r` is.
pub fn restrict(r: &Relation, mut keep: impl FnMut(&Tuple) -> bool) -> Relation {
    let body = r
        .tuples()
        .iter()
        .filter(|tuple| keep(tuple))
        .cloned()
        .collect();
    Relation::from_sorted(r.layout_arc(), body)
}

/// REPLACE: each tuple of `r` with the values of its attributes `attributes` replaced by those
/// `values` computes from the tuple, one for each, in their order. The attributes keep their
/// names, but take the types `attributes` gives them, which can differ from `r`'s. Tuples that
/// become equal are one.
pub fn replace(
    r: &Relation,
    attributes: &[Attribute],
    mut values: impl FnMut(&Tuple) -> Vec<Value>,
) -> Result<Relation, Error> {
    let mut layout = r.layout().to_vec();
    let mut positions: Vec<usize> = Vec::with_capacity(attributes.len());
    for attribute in attributes {
        let pos = r
            .position(&attribute.name)
            .ok_or_else(|| Error::UnknownAttribute(attribute.name.clone()))?;
        if positions.contains(&pos) {
            return Err(Error::DuplicateAttribute(attribute.name.clone()));
        }
        positions.push(pos);
        layout[pos].ty = attribute.ty.clone();
    }

    let mut body: Vec<Tuple> = Vec::with_capacity(r.cardinality());
    for tuple in r.tuples() {
        let replaced = values(tuple);
        fits(attributes, &replaced)?;
        let mut tuple = tuple.to_vec();
        for (&pos, value) in positions.iter().zip(replaced) {
            tuple[pos] = value;
        }
        body.push(tuple.into());
    }

    Ok(Relation::from_unsorted(layout.into(), body))
}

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

/// Several ◄RENAME►s at once: `r` with each pair's first attribute renamed to its second, all
/// together, so that `a` to `b` and `b` to `a` swap them. Each attribute renamed must be `r`'s,
/// and renamed once, and the result can't have two attributes of one name.
///
/// Only names change, so the tuples are shared with `r`, as by [`rename`].
pub fn rename_all<S: AsRef<str>>(r: &Relation, renames: &[(S, S)]) -> Result<Relation, Error> {
    let mut layout = r.layout().to_vec();
    let mut renamed = vec![false; layout.len()];
    for (from, to) in renames {
        let from = from.as_ref();
        let pos = r
            .position(from)
            .ok_or_else(|| Error::UnknownAttribute(from.into()))?;
        if renamed[pos] {
            return Err(Error::DuplicateAttribute(from.into()));
        }
        renamed[pos] = true;
        layout[pos].name = to.as_ref().into();
    }
    for (i, attribute) in layout.iter().enumerate() {
        if layout[..i]
            .iter()
            .any(|earlier| earlier.name == attribute.name)
        {
            return Err(Error::DuplicateAttribute(attribute.name.clone()));
        }
    }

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
///
/// The graph is condensed into its strongly connected components, since every node in a
/// component reaches the same nodes. Each component's reachable nodes are then worked out once,
/// from those of the components it has edges to. Nodes are numbered in the order of their
/// values, so listing each node with its reachable nodes, in number order, produces the result
/// already sorted.
pub fn tclose(r: &Relation) -> Result<Relation, Error> {
    let [x, y] = r.layout() else {
        return Err(Error::TCloseHeading);
    };
    if x.ty != y.ty {
        return Err(Error::TCloseHeading);
    }

    // Number the distinct values in sorted order, so that comparing two nodes' numbers gives
    // the same answer as comparing their values.
    let mut values: Vec<&Value> = r
        .tuples()
        .iter()
        .flat_map(|tuple| [&tuple[0], &tuple[1]])
        .collect();
    values.sort_unstable();
    values.dedup();
    let node = |value: &Value| {
        values
            .binary_search(&value)
            .expect("every value has been numbered")
    };

    // Read each tuple as an edge from its first value to its second.
    let mut successors = vec![Vec::new(); values.len()];
    for tuple in r.tuples() {
        successors[node(&tuple[0])].push(node(&tuple[1]));
    }

    let (component, count) = strongly_connected(&successors);
    let mut members = vec![Vec::new(); count];
    for (n, &c) in component.iter().enumerate() {
        members[c].push(n);
    }

    // Work out, as a sorted list, the nodes each component reaches by paths of at least one
    // edge. A component's edges lead only to itself and to components with lower numbers, so
    // those are always finished first. Within a component of more than one node every member
    // reaches every other, and each member is the target of some edge inside it, so following
    // the edges finds them all. `merged` makes sure each other component's nodes are copied in
    // only once, however many edges lead there.
    let mut reachable: Vec<Vec<usize>> = Vec::with_capacity(count);
    let mut merged = vec![usize::MAX; count];
    for (c, nodes) in members.iter().enumerate() {
        let mut reach = Vec::new();
        for &n in nodes {
            for &next in &successors[n] {
                reach.push(next);

                let d = component[next];
                if d != c && merged[d] != c {
                    merged[d] = c;
                    reach.extend_from_slice(&reachable[d]);
                }
            }
        }

        reach.sort_unstable();
        reach.dedup();
        reachable.push(reach);
    }

    // Every node reaches what its component reaches. Taking the nodes in number order, each
    // with its reachable nodes in number order, lists the tuples in sorted order.
    let size = component.iter().map(|&c| reachable[c].len()).sum();
    let mut body = Vec::with_capacity(size);
    for (n, &c) in component.iter().enumerate() {
        for &to in &reachable[c] {
            body.push(Tuple::from([values[n].clone(), values[to].clone()]));
        }
    }

    Ok(Relation::from_sorted(r.layout_arc(), body))
}

/// The strongly connected components of a graph with nodes `0..successors.len()`, using
/// Tarjan's algorithm.
///
/// Returns each node's component and the number of components. Components are numbered in the
/// order the search finishes them, and a component can't finish before every component it
/// reaches, so all of a component's edges lead to itself or to a component with a lower number.
///
/// The depth-first search keeps its own stack of frames rather than recursing, so a long path
/// can't overflow the thread's stack.
fn strongly_connected(successors: &[Vec<usize>]) -> (Vec<usize>, usize) {
    const UNSET: usize = usize::MAX;

    let n = successors.len();
    let mut index = vec![UNSET; n]; // the order in which the search first reached each node
    let mut low = vec![0; n]; // the lowest index known to be reachable from each node
    let mut component = vec![UNSET; n];
    let mut pending = Vec::new(); // reached nodes whose component isn't settled yet
    let mut frames: Vec<(usize, usize)> = Vec::new(); // (node, next successor to follow)
    let mut next_index = 0;
    let mut count = 0;

    for root in 0..n {
        if index[root] != UNSET {
            continue;
        }

        index[root] = next_index;
        low[root] = next_index;
        next_index += 1;
        pending.push(root);
        frames.push((root, 0));

        while let Some(&(u, i)) = frames.last() {
            // Follow the next edge out of `u`. A node not reached yet starts a new frame. A
            // node still pending is part of the current search, so it shares u's component.
            if let Some(&v) = successors[u].get(i) {
                frames.last_mut().unwrap().1 += 1;
                if index[v] == UNSET {
                    index[v] = next_index;
                    low[v] = next_index;
                    next_index += 1;
                    pending.push(v);
                    frames.push((v, 0));
                } else if component[v] == UNSET {
                    low[u] = low[u].min(index[v]);
                }
                continue;
            }

            // Every edge out of `u` has been followed. If nothing reachable from `u` leads back
            // above it, `u` is the first node reached in its component, and the component is
            // everything pending from `u` onwards.
            frames.pop();
            if low[u] == index[u] {
                loop {
                    let v = pending.pop().unwrap();
                    component[v] = count;
                    if v == u {
                        break;
                    }
                }
                count += 1;
            }

            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[u]);
            }
        }
    }

    (component, count)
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
                    left: attr.ty.clone(),
                    right: other.ty.clone(),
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

/// The relation of every tuple over `attrs`, or [`Error::TooMany`] if some attribute's type
/// has infinitely many values, or too many to list. `operator` names the operator to blame in that error.
fn universal(attrs: &[Attribute], operator: &'static str) -> Result<Relation, Error> {
    // Start from TABLE_DEE, the identity for ◄AND►, and join in one attribute at a time. Each
    // attribute contributes a one-attribute relation holding every value of its type.
    let mut result = Relation::dee();
    for attr in attrs {
        let values = attr.ty.values().ok_or_else(|| Error::TooMany {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// A path this long would overflow the thread's stack if the search recursed.
    #[test]
    fn components_of_a_long_path() {
        let n = 1_000_000;
        let successors: Vec<Vec<usize>> = (0..n)
            .map(|i| if i + 1 < n { vec![i + 1] } else { vec![] })
            .collect();

        let (component, count) = strongly_connected(&successors);

        // Every node is its own component, and each edge leads to a lower-numbered one.
        assert_eq!(count, n);
        assert!((0..n - 1).all(|i| component[i] > component[i + 1]));
    }

    #[test]
    fn components_of_cycles_with_a_tail() {
        // 0 → 1 → 2 → 0 is a cycle; 2 → 3 → 4 → 3 leads to a second one.
        let successors = vec![vec![1], vec![2], vec![0, 3], vec![4], vec![3]];

        let (component, count) = strongly_connected(&successors);

        assert_eq!(count, 2);
        assert!(component[0] == component[1] && component[1] == component[2]);
        assert_eq!(component[3], component[4]);
        assert!(component[3] < component[0]);
    }
}
