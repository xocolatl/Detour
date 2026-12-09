//! The operators as methods of [`Relation`], so that an expression reads in the order it is
//! worked out rather than from the inside out:
//!
//! ```
//! use detour_algebra::{Attribute, Relation, Type, Value};
//!
//! let suppliers = Relation::new(
//!     vec![
//!         Attribute::new("supplier", Type::Text),
//!         Attribute::new("city", Type::Text),
//!     ],
//!     [
//!         vec![Value::from("S1"), Value::from("London")],
//!         vec![Value::from("S2"), Value::from("Paris")],
//!     ],
//! )?;
//! let paris = Relation::new(
//!     vec![Attribute::new("city", Type::Text)],
//!     [vec![Value::from("Paris")]],
//! )?;
//!
//! // The suppliers in any city but Paris, by name alone.
//! let elsewhere = suppliers.and_not(&paris)?.project(&["supplier"])?;
//! assert_eq!(elsewhere.cardinality(), 1);
//! # Ok::<(), detour_algebra::Error>(())
//! ```
//!
//! Each method calls the operator of the same name, so both forms do exactly the same work.
//! [`Relation::project`] is a convenience with no operator of its own: projecting is ◄REMOVE► of
//! every attribute but the ones kept. ◄NOT► stays a function only, since a method called
//! `not` would read as Rust's `!`.

use crate::{Attribute, Error, Relation, Relconst, Tuple, TupleValue, Value};

impl Relation {
    /// ◄AND►: see [`crate::and`].
    #[inline]
    pub fn and(&self, other: &Relation) -> Result<Relation, Error> {
        crate::ops::and(self, other)
    }

    /// `self ◄AND► (◄NOT► other)`: see [`crate::and_not`].
    #[inline]
    pub fn and_not(&self, other: &Relation) -> Result<Relation, Error> {
        crate::ops::and_not(self, other)
    }

    /// ◄OR►: see [`crate::or`].
    #[inline]
    pub fn or(&self, other: &Relation) -> Result<Relation, Error> {
        crate::ops::or(self, other)
    }

    /// ◄COMPOSE►: see [`crate::compose`].
    #[inline]
    pub fn compose(&self, other: &Relation) -> Result<Relation, Error> {
        crate::ops::compose(self, other)
    }

    /// ◄RENAME►: see [`crate::rename`].
    #[inline]
    pub fn rename(&self, from: &str, to: &str) -> Result<Relation, Error> {
        crate::ops::rename(self, from, to)
    }

    /// Several ◄RENAME►s at once: see [`crate::rename_all`].
    #[inline]
    pub fn rename_all<S: AsRef<str>>(&self, renames: &[(S, S)]) -> Result<Relation, Error> {
        crate::ops::rename_all(self, renames)
    }

    /// ◄REMOVE►: see [`crate::remove`].
    #[inline]
    pub fn remove<S: AsRef<str>>(&self, names: &[S]) -> Result<Relation, Error> {
        crate::ops::remove(self, names)
    }

    /// The projection onto the attributes in `keep`: ◄REMOVE► of all the others. Like
    /// ◄REMOVE►, it is an error to name an attribute the relation doesn't have.
    pub fn project<S: AsRef<str>>(&self, keep: &[S]) -> Result<Relation, Error> {
        if let Some(unknown) = keep
            .iter()
            .find(|name| self.position(name.as_ref()).is_none())
        {
            return Err(Error::UnknownAttribute(unknown.as_ref().into()));
        }
        let others: Vec<&str> = self
            .layout()
            .iter()
            .map(|attribute| &*attribute.name)
            .filter(|name| !keep.iter().any(|kept| kept.as_ref() == *name))
            .collect();

        crate::ops::remove(self, &others)
    }

    /// EXTEND: see [`crate::extend`].
    #[inline]
    pub fn extend(
        &self,
        attributes: &[Attribute],
        values: impl FnMut(&Tuple) -> Vec<Value>,
    ) -> Result<Relation, Error> {
        crate::ops::extend(self, attributes, values)
    }

    /// EXTEND, where the values may be missing: see [`crate::extend_where`].
    #[inline]
    pub fn extend_where(
        &self,
        attributes: &[Attribute],
        values: impl FnMut(&Tuple) -> Option<Vec<Value>>,
    ) -> Result<Relation, Error> {
        crate::ops::extend_where(self, attributes, values)
    }

    /// RESTRICT: see [`crate::restrict`].
    #[inline]
    pub fn restrict(&self, keep: impl FnMut(&Tuple) -> bool) -> Relation {
        crate::ops::restrict(self, keep)
    }

    /// REPLACE: see [`crate::replace`].
    #[inline]
    pub fn replace(
        &self,
        attributes: &[Attribute],
        values: impl FnMut(&Tuple) -> Vec<Value>,
    ) -> Result<Relation, Error> {
        crate::ops::replace(self, attributes, values)
    }

    /// Whether the relation has `tuple`, which has the relation's attributes, with values of their
    /// types.
    pub fn contains(&self, tuple: &TupleValue) -> bool {
        let values: Option<Vec<&Value>> = self
            .layout()
            .iter()
            .map(|attribute| tuple.value(&attribute.name))
            .collect();
        values.is_some_and(|values| self.has(&values))
    }

    /// Whether the relation has the tuple of `values`, one for each attribute, in the order of
    /// its layout. Its tuples are in order, so it is found by halving them.
    pub fn has(&self, values: &[&Value]) -> bool {
        self.tuples()
            .binary_search_by(|candidate| candidate.iter().cmp(values.iter().copied()))
            .is_ok()
    }

    /// GROUP: see [`crate::group`].
    #[inline]
    pub fn group<S: AsRef<str>>(&self, names: &[S], name: &str) -> Result<Relation, Error> {
        crate::ops::group(self, names, name)
    }

    /// UNGROUP: see [`crate::ungroup`].
    #[inline]
    pub fn ungroup(&self, name: &str) -> Result<Relation, Error> {
        crate::ops::ungroup(self, name)
    }

    /// WRAP: see [`crate::wrap`].
    #[inline]
    pub fn wrap<S: AsRef<str>>(&self, names: &[S], name: &str) -> Result<Relation, Error> {
        crate::ops::wrap(self, names, name)
    }

    /// UNWRAP: see [`crate::unwrap`].
    #[inline]
    pub fn unwrap(&self, name: &str) -> Result<Relation, Error> {
        crate::ops::unwrap(self, name)
    }

    /// ◄TCLOSE►: see [`crate::tclose`].
    #[inline]
    pub fn tclose(&self) -> Result<Relation, Error> {
        crate::ops::tclose(self)
    }

    /// ◄AND► with a relconst: see [`crate::and_relconst`].
    #[inline]
    pub fn and_relconst(&self, c: &Relconst) -> Result<Relation, Error> {
        crate::relconst::and_relconst(self, c)
    }

    /// `self ◄AND► (◄NOT► c)` for a relconst `c`: see [`crate::and_not_relconst`].
    #[inline]
    pub fn and_not_relconst(&self, c: &Relconst) -> Result<Relation, Error> {
        crate::relconst::and_not_relconst(self, c)
    }
}
