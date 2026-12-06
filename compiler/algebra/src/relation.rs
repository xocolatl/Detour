//! Relation values.
//!
//! Logically, a relation is a heading and a body, and neither has any order. Physically, a
//! [`Relation`] stores its attributes in some order, its *layout*, and every tuple stores its
//! values in that same order. Two relations with the same heading may have different layouts;
//! nothing in the language can observe the difference, and equality ignores it.
//!
//! The tuples of every relation are kept sorted lexicographically in layout order, with no
//! duplicates. Every constructor establishes this invariant and the operators rely on it:
//! sorted inputs let them work by merging, and duplicates only need to be looked for where an
//! operation can create them.
//!
//! Both the layout and the tuples are reference counted. Cloning a relation is therefore cheap,
//! and an operation that leaves the tuples alone, such as renaming, or laying out a relation in
//! the order it already has, shares them with its input instead of copying them.

use std::fmt;
use std::sync::Arc;

use crate::{Error, Name, Type, Value};

/// A tuple's values, in the layout of the relation that holds it.
pub type Tuple = Box<[Value]>;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Attribute {
    pub name: Name,
    pub ty: Type,
}

impl Attribute {
    pub fn new(name: &str, ty: Type) -> Self {
        Attribute {
            name: name.into(),
            ty,
        }
    }
}

/// Whether `values` has one value for each of `attributes`, of its type.
pub(crate) fn fits(attributes: &[Attribute], values: &[Value]) -> Result<(), Error> {
    if values.len() != attributes.len() {
        return Err(Error::Arity {
            expected: attributes.len(),
            found: values.len(),
        });
    }
    for (attribute, value) in attributes.iter().zip(values) {
        if !value.is_of(&attribute.ty) {
            return Err(Error::TypeMismatch {
                attribute: attribute.name.clone(),
                expected: attribute.ty.clone(),
                found: value.ty(),
            });
        }
    }

    Ok(())
}

/// A relation value. See the module documentation for how it is represented.
#[derive(Clone, Debug)]
pub struct Relation {
    layout: Arc<[Attribute]>,
    tuples: Arc<[Tuple]>,
}

impl Relation {
    /// Builds a relation with the given layout from tuples in any order.
    ///
    /// Each tuple must have one value per attribute, of that attribute's type, in layout order.
    /// Duplicate tuples are discarded.
    pub fn new<I, T>(layout: Vec<Attribute>, tuples: I) -> Result<Self, Error>
    where
        I: IntoIterator<Item = T>,
        T: Into<Tuple>,
    {
        for (i, attr) in layout.iter().enumerate() {
            if layout[..i].iter().any(|earlier| earlier.name == attr.name) {
                return Err(Error::DuplicateAttribute(attr.name.clone()));
            }
        }

        let mut body = Vec::new();
        for tuple in tuples {
            let tuple = tuple.into();
            fits(&layout, &tuple)?;
            body.push(tuple);
        }

        Ok(Relation::from_unsorted(layout.into(), body))
    }

    /// TABLE_DEE: the relation with no attributes and one tuple, the empty tuple.
    pub fn dee() -> Self {
        Relation {
            layout: Arc::from([]),
            tuples: Arc::from([Tuple::from([])]),
        }
    }

    /// TABLE_DUM: the relation with no attributes and no tuples.
    pub fn dum() -> Self {
        Relation {
            layout: Arc::from([]),
            tuples: Arc::from([]),
        }
    }

    /// The attributes, in the order they are stored.
    pub fn layout(&self) -> &[Attribute] {
        &self.layout
    }

    /// The tuples, sorted in layout order.
    pub fn tuples(&self) -> &[Tuple] {
        &self.tuples
    }

    pub fn degree(&self) -> usize {
        self.layout.len()
    }

    pub fn cardinality(&self) -> usize {
        self.tuples.len()
    }

    /// Where the named attribute is in the layout.
    pub fn position(&self, name: &str) -> Option<usize> {
        self.layout.iter().position(|attr| &*attr.name == name)
    }

    /// The same relation, laid out with `prefix` as its leading attributes in that order and
    /// the other attributes after them in their current relative order.
    ///
    /// This is how an operator asks for its input in the order it needs. If the layout already
    /// starts that way, the existing tuples are shared and nothing is copied or sorted.
    pub fn with_prefix<S: AsRef<str>>(&self, prefix: &[S]) -> Result<Self, Error> {
        // Work out the new layout as a list of old positions: the prefix first, then every
        // other attribute in its current order.
        let mut order = Vec::with_capacity(self.degree());
        for name in prefix {
            let name = name.as_ref();
            let pos = self
                .position(name)
                .ok_or_else(|| Error::UnknownAttribute(name.into()))?;
            if order.contains(&pos) {
                return Err(Error::DuplicateAttribute(name.into()));
            }

            order.push(pos);
        }
        for pos in 0..self.degree() {
            if !order.contains(&pos) {
                order.push(pos);
            }
        }

        Ok(self.permute(&order))
    }

    /// Reorders the attributes so that new position `i` holds old position `order[i]`.
    ///
    /// `order` must be a permutation of the positions.
    fn permute(&self, order: &[usize]) -> Self {
        // Leaving every attribute where it is changes nothing, so share the tuples.
        if order.iter().enumerate().all(|(i, &pos)| i == pos) {
            return self.clone();
        }

        // Rearrange each tuple's values to match the new layout. Tuples sorted in the old
        // layout generally aren't sorted in the new one, so they must be sorted again. They
        // stay distinct, since rearranging values can't make two tuples equal.
        let layout = order.iter().map(|&pos| self.layout[pos].clone()).collect();
        let mut body: Vec<Tuple> = self
            .tuples
            .iter()
            .map(|tuple| order.iter().map(|&pos| tuple[pos].clone()).collect())
            .collect();
        body.sort_unstable();

        Relation::from_sorted(layout, body)
    }

    /// The layout, shared.
    pub(crate) fn layout_arc(&self) -> Arc<[Attribute]> {
        self.layout.clone()
    }

    /// The same tuples under a different layout.
    ///
    /// The new layout must have the same types in the same positions; only names may differ.
    /// The tuples are shared, not copied.
    pub(crate) fn with_layout(&self, layout: Arc<[Attribute]>) -> Self {
        debug_assert!(
            layout.len() == self.layout.len()
                && layout
                    .iter()
                    .zip(self.layout.iter())
                    .all(|(a, b)| a.ty == b.ty)
        );

        Relation {
            layout,
            tuples: self.tuples.clone(),
        }
    }

    /// Builds a relation from tuples that match the layout, in any order, possibly repeated.
    pub(crate) fn from_unsorted(layout: Arc<[Attribute]>, mut body: Vec<Tuple>) -> Self {
        body.sort_unstable();
        body.dedup();

        Relation::from_sorted(layout, body)
    }

    /// Builds a relation from sorted tuples that match the layout, possibly repeated.
    ///
    /// Sorting puts any duplicates next to each other, so removing adjacent repeats is enough.
    pub(crate) fn from_sorted_with_duplicates(
        layout: Arc<[Attribute]>,
        mut body: Vec<Tuple>,
    ) -> Self {
        body.dedup();

        Relation::from_sorted(layout, body)
    }

    /// Builds a relation from sorted, distinct tuples that match the layout.
    ///
    /// This is the one place every relation is finally built, so it checks the invariant in
    /// debug builds.
    pub(crate) fn from_sorted(layout: Arc<[Attribute]>, body: Vec<Tuple>) -> Self {
        debug_assert!(body.windows(2).all(|pair| pair[0] < pair[1]));

        Relation {
            layout,
            tuples: body.into(),
        }
    }
}

impl PartialEq for Relation {
    fn eq(&self, other: &Self) -> bool {
        // Relations of different sizes can't be equal, and checking is cheap.
        if self.degree() != other.degree() || self.cardinality() != other.cardinality() {
            return false;
        }

        // Find where each of our attributes is in `other`. If one is missing, or has another
        // type there, the headings differ.
        let mut order = Vec::with_capacity(self.degree());
        for attr in self.layout.iter() {
            match other.position(&attr.name) {
                Some(pos) if other.layout[pos].ty == attr.ty => order.push(pos),
                _ => return false,
            }
        }

        // Lay `other` out like `self`. Both bodies are then sorted the same way, so they are
        // equal exactly when their tuple lists are.
        other.permute(&order).tuples == self.tuples
    }
}

impl Eq for Relation {}

/// Writes the relation as a Detour relation literal, in layout order.
impl fmt::Display for Relation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // The heading.
        f.write_str("Relation {")?;
        for (i, attr) in self.layout.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}: {}", attr.name, attr.ty)?;
        }
        f.write_str("} {")?;

        // The body, one tuple literal per tuple. An empty body is written `{}` and a non-empty
        // one `{ {...}, {...} }`.
        for (n, tuple) in self.tuples.iter().enumerate() {
            f.write_str(if n == 0 { " {" } else { ", {" })?;
            for (i, (attr, value)) in self.layout.iter().zip(tuple).enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                write!(f, "{}: {}", attr.name, value)?;
            }
            f.write_str("}")?;
        }

        f.write_str(if self.tuples.is_empty() { "}" } else { " }" })
    }
}
