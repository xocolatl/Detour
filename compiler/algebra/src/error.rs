//! Errors from building relations and applying the operators.

use std::fmt;

use crate::{Name, Type};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// An attribute name appears more than once in one heading.
    DuplicateAttribute(Name),
    /// An operation named an attribute the relation doesn't have.
    UnknownAttribute(Name),
    /// A tuple doesn't have one value per attribute.
    Arity { expected: usize, found: usize },
    /// A value's type differs from its attribute's type.
    TypeMismatch {
        attribute: Name,
        expected: Type,
        found: Type,
    },
    /// Two relations have an attribute with the same name but different types.
    ConflictingTypes {
        attribute: Name,
        left: Type,
        right: Type,
    },
    /// The result would need `attribute` to range over every value of its type, which has
    /// infinitely many, or too many to list.
    TooMany {
        operator: &'static str,
        attribute: Name,
    },
    /// ◄TCLOSE► needs exactly two attributes of the same type.
    TCloseHeading,
    /// UNGROUP named an attribute whose values aren't relations.
    NotRelationValued(Name),
    /// UNWRAP named an attribute whose values aren't tuples.
    NotTupleValued(Name),
    /// No signature of a relconst's operator takes the types the relation gives its attributes.
    Signature {
        operator: &'static str,
        types: Vec<(Name, Type)>,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::DuplicateAttribute(name) => {
                write!(f, "attribute `{name}` appears more than once")
            }
            Error::UnknownAttribute(name) => write!(f, "no attribute named `{name}`"),
            Error::Arity { expected, found } => write!(
                f,
                "tuple has {found} values but the heading has {expected} attributes"
            ),
            Error::TypeMismatch {
                attribute,
                expected,
                found,
            } => write!(
                f,
                "attribute `{attribute}` is {expected} but the value is {found}"
            ),
            Error::ConflictingTypes {
                attribute,
                left,
                right,
            } => write!(
                f,
                "attribute `{attribute}` is {left} on one side and {right} on the other"
            ),
            Error::TooMany {
                operator,
                attribute,
            } => write!(
                f,
                "{operator} would need every value of the type of attribute `{attribute}`, \
                 of which there are infinitely many, or too many to list"
            ),
            Error::TCloseHeading => {
                f.write_str("◄TCLOSE► needs exactly two attributes of the same type")
            }
            Error::Signature { operator, types } => {
                let types: Vec<String> = types
                    .iter()
                    .map(|(name, ty)| format!("{name}: {ty}"))
                    .collect();
                write!(f, "`{operator}` doesn't take {{{}}}", types.join(", "))
            }
            Error::NotRelationValued(name) => {
                write!(f, "attribute `{name}` doesn't hold relations")
            }
            Error::NotTupleValued(name) => write!(f, "attribute `{name}` doesn't hold tuples"),
        }
    }
}

impl std::error::Error for Error {}
