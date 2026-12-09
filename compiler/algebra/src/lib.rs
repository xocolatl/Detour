//! Relation values and the operators of Algebra A, the core of Detour's relational engine.
//!
//! Logically, a relation is a heading (a set of attributes) and a body (a set of tuples), and
//! neither has any order. Physically, each [`Relation`] carries its own *layout*: the order its
//! attributes are stored in. Its tuples are kept sorted in that layout, with no duplicates.
//! An operator that needs its input in a particular order checks the layout and re-sorts only
//! if the layout doesn't already provide that order (see [`Relation::with_prefix`]).
//! Layouts never affect results: relations with the same heading and body are equal whatever
//! their layouts.
//!
//! The operators follow Algebra A from *The Third Manifesto*, Appendix A: [`and`], [`or`],
//! [`not`], [`rename`], [`remove`], [`compose`], and [`tclose`], plus [`and_not`], the finite
//! form of `a ◄AND► (◄NOT► b)`. Restriction and extension are ◄AND► with a [`Relconst`], a
//! relation that stands for an operator: see [`and_relconst`] and [`and_not_relconst`]. The
//! operators themselves, comparisons and arithmetic alike, are defined once, as relations, in
//! [`operators`], which also evaluates them on single values. Beyond Algebra A, [`group`] and
//! [`ungroup`] build and flatten relation-valued attributes, [`extend`] and [`replace`] add
//! and change attributes with values that code outside the engine computes, and [`restrict`]
//! keeps the tuples that such code picks. Each
//! operator but ◄NOT► is also a method of [`Relation`], so that expressions can be written in
//! the order they are worked out: `a.and(&b)?.project(&["x"])?`.

mod error;
mod exact;
mod integer;
mod methods;
pub mod operators;
mod ops;
mod relation;
mod relconst;
mod value;

use std::sync::Arc;

pub use error::Error;
pub use integer::Integer;
pub use operators::{Operator, Undefined};
pub use ops::{
    and, and_not, compose, extend, extend_where, group, not, or, remove, rename, rename_all,
    replace, restrict, tclose, ungroup, unwrap, wrap,
};
pub use relation::{Attribute, Relation, Tuple};
pub use relconst::{Relconst, and_not_relconst, and_relconst};
pub use value::{
    Approximate, BigInteger, Binary, DefinedValue, Ephemeral, Heading, Procedure, RelationValue,
    Text, TupleValue, Type, Value,
};

/// An attribute name.
pub type Name = Arc<str>;
