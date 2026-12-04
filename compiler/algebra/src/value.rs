//! Scalar types and values.
//!
//! Only a few built-in types exist so far. User-defined types with possreps, `Approximate`,
//! and relation- or tuple-valued attributes will come later. Values of different types are never
//! compared with each other, because every attribute has a single type; the derived ordering
//! across variants exists only so that tuples can be sorted.
//!
//! These are the representations of Detour's values everywhere: in relations, and in the Rust
//! that the compiler generates for a program, so that a value moves between the two without
//! being converted.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::Arc;

/// The scalar types the algebra knows about so far.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Type {
    Boolean,
    Integer,
    Text,
}

impl Type {
    /// Every value of this type, if there are finitely many.
    pub fn values(self) -> Option<Vec<Value>> {
        match self {
            Type::Boolean => Some(vec![Value::Boolean(false), Value::Boolean(true)]),
            Type::Integer | Type::Text => None,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Type::Boolean => "Boolean",
            Type::Integer => "Integer",
            Type::Text => "Text",
        })
    }
}

/// A scalar value.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Value {
    Boolean(bool),
    Integer(i64),
    Text(Text),
}

impl Value {
    pub fn ty(&self) -> Type {
        match self {
            Value::Boolean(_) => Type::Boolean,
            Value::Integer(_) => Type::Integer,
            Value::Text(_) => Type::Text,
        }
    }
}

impl From<bool> for Value {
    fn from(b: bool) -> Self {
        Value::Boolean(b)
    }
}

impl From<i64> for Value {
    fn from(i: i64) -> Self {
        Value::Integer(i)
    }
}

impl From<Text> for Value {
    fn from(text: Text) -> Self {
        Value::Text(text)
    }
}

impl From<&str> for Value {
    fn from(s: &str) -> Self {
        Value::Text(s.into())
    }
}

impl From<String> for Value {
    fn from(s: String) -> Self {
        Value::Text(s.into())
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Boolean(b) => write!(f, "{b}"),
            Value::Integer(i) => write!(f, "{i}"),
            Value::Text(text) => write!(f, "{text:?}"),
        }
    }
}

/// A value of type Text.
///
/// Text written as a literal in a program is used where it is, without being copied, so a
/// literal costs nothing at run time. Any other text is shared through a reference count. Either
/// way, copying a `Text` never copies its characters. Which form a value takes never shows:
/// comparing, ordering, and hashing go by the characters alone.
#[derive(Clone)]
pub struct Text(Form);

#[derive(Clone)]
enum Form {
    Literal(&'static str),
    Shared(Arc<str>),
}

impl Text {
    /// Text from a literal in the program, used where it is.
    pub const fn literal(text: &'static str) -> Self {
        Text(Form::Literal(text))
    }

    pub fn as_str(&self) -> &str {
        match &self.0 {
            Form::Literal(text) => text,
            Form::Shared(text) => text,
        }
    }
}

impl Deref for Text {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for Text {}

impl PartialOrd for Text {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Text {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl Hash for Text {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

/// Copies the characters once, into shared text.
impl From<&str> for Text {
    fn from(text: &str) -> Self {
        Text(Form::Shared(text.into()))
    }
}

impl From<String> for Text {
    fn from(text: String) -> Self {
        Text(Form::Shared(text.into()))
    }
}

/// Shows the text quoted, as a literal would be written.
impl fmt::Debug for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

/// Shows the text as it is.
impl fmt::Display for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;

    /// Every tuple holds one `Value` per attribute, so a larger `Value` costs memory and sorting
    /// time everywhere. Text's two forms fit in the space its reference count already needed.
    #[test]
    fn values_stay_small() {
        assert_eq!(std::mem::size_of::<Value>(), 24);
    }

    #[test]
    fn literal_and_shared_text_are_indistinguishable() {
        let literal = Text::literal("abc");
        let shared = Text::from("abc");
        assert_eq!(literal, shared);
        assert_eq!(literal.cmp(&shared), Ordering::Equal);
        assert_eq!(HashSet::from([literal, shared]).len(), 1);
    }

    #[test]
    fn text_is_ordered_by_its_characters() {
        assert!(Text::literal("abc") < Text::from("abd"));
        assert!(Text::from("b") > Text::literal("abc"));
    }

    #[test]
    fn text_shows_quoted_in_debug_and_plain_in_display() {
        let text = Text::literal("say \"hi\"");
        assert_eq!(format!("{text:?}"), r#""say \"hi\"""#);
        assert_eq!(text.to_string(), r#"say "hi""#);
        assert_eq!(Value::from(text).to_string(), r#""say \"hi\"""#);
    }
}
