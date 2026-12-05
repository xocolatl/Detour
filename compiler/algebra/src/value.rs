//! Types and values.
//!
//! A value is a scalar, of one of a few built-in types, or a relation, whose type is its heading.
//! User-defined types with possreps, and tuple-valued attributes, will come later. Values of
//! different types are never compared with each other, because every attribute has a single
//! type; the derived ordering across variants exists only so that tuples can be sorted.
//!
//! A relation that is a value is held laid out with its attributes in the order of their names
//! (see [`RelationValue`]), as a heading's are (see [`Heading`]), so that equal relations have
//! equal tuples, and compare and hash by them without being laid out again.
//!
//! These are the representations of Detour's values everywhere: in relations, and in the Rust
//! that the compiler generates for a program, so that a value moves between the two without
//! being converted.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::Arc;

use crate::{Attribute, Error, Relation};

/// The types the algebra knows: the built-in scalar types, and the relation types.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Type {
    Boolean,
    Integer,
    Text,
    Approximate,
    /// The relations with this heading.
    Relation(Heading),
}

impl Type {
    /// Every value of this type, if there are finitely many and they can be listed.
    pub fn values(&self) -> Option<Vec<Value>> {
        match self {
            Type::Boolean => Some(vec![Value::Boolean(false), Value::Boolean(true)]),
            Type::Integer | Type::Text | Type::Approximate | Type::Relation(_) => None,
        }
    }
}

/// Written as Detour writes types: a scalar type's name, or `Relation {a: A, b: B}`.
impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Boolean => f.write_str("Boolean"),
            Type::Integer => f.write_str("Integer"),
            Type::Text => f.write_str("Text"),
            Type::Approximate => f.write_str("Approximate"),
            Type::Relation(heading) => {
                f.write_str("Relation {")?;
                for (i, attribute) in heading.attributes().iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{}: {}", attribute.name, attribute.ty)?;
                }
                f.write_str("}")
            }
        }
    }
}

/// A relation type's heading: its attributes, in the order of their names, no two alike. Two
/// headings are equal when they have the same attributes, with the same types.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Heading(Arc<[Attribute]>);

impl Heading {
    /// The heading with these attributes, in any order.
    pub fn new(mut attributes: Vec<Attribute>) -> Result<Heading, Error> {
        attributes.sort_by(|a, b| a.name.cmp(&b.name));
        if let Some(pair) = attributes
            .windows(2)
            .find(|pair| pair[0].name == pair[1].name)
        {
            return Err(Error::DuplicateAttribute(pair[0].name.clone()));
        }

        Ok(Heading(attributes.into()))
    }

    /// The attributes, in the order of their names.
    pub fn attributes(&self) -> &[Attribute] {
        &self.0
    }
}

/// A value: a scalar, or a relation.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Value {
    Boolean(bool),
    Integer(i64),
    Text(Text),
    Approximate(Approximate),
    Relation(RelationValue),
}

impl Value {
    /// Whether the value is of type `ty`, which is quicker to tell than to work out its type.
    #[inline]
    pub fn is_of(&self, ty: &Type) -> bool {
        match (self, ty) {
            (Value::Boolean(_), Type::Boolean)
            | (Value::Integer(_), Type::Integer)
            | (Value::Text(_), Type::Text)
            | (Value::Approximate(_), Type::Approximate) => true,
            (Value::Relation(relation), Type::Relation(heading)) => {
                relation.relation().layout() == heading.attributes()
            }
            _ => false,
        }
    }

    pub fn ty(&self) -> Type {
        match self {
            Value::Boolean(_) => Type::Boolean,
            Value::Integer(_) => Type::Integer,
            Value::Text(_) => Type::Text,
            Value::Approximate(_) => Type::Approximate,
            Value::Relation(relation) => Type::Relation(relation.heading()),
        }
    }
}

/// A relation as a value, laid out with its attributes in the order of their names. Equal
/// relations then have the same layout and the same tuples in the same order, so they compare
/// and hash by those, without being laid out again. They are ordered first by heading, and then
/// by their tuples, in order, which only matters so that tuples holding them can be sorted.
///
/// The relation is behind a pointer of its own, so that a value of any type stays as small as a
/// Text, which a tuple's values all pay for.
#[derive(Clone, Debug)]
pub struct RelationValue(Arc<Relation>);

impl RelationValue {
    /// The value that `relation` is.
    pub fn new(relation: Relation) -> RelationValue {
        let mut names: Vec<&str> = relation.layout().iter().map(|a| &*a.name).collect();
        names.sort_unstable();
        let canonical = relation
            .with_prefix(&names)
            .expect("a relation's own attributes, each once");

        RelationValue(Arc::new(canonical))
    }

    /// The relation.
    pub fn relation(&self) -> &Relation {
        &self.0
    }

    /// The relation's heading, which its layout already is.
    pub fn heading(&self) -> Heading {
        Heading(self.0.layout_arc())
    }
}

// Comparing relations compares their values, so these are recursive through `Value`'s own
// comparisons. They are kept out of line, so that the recursion doesn't stop `Value`'s
// comparisons from being inlined where scalars are compared, as when tuples are sorted.

impl PartialEq for RelationValue {
    fn eq(&self, other: &Self) -> bool {
        self.0.layout() == other.0.layout() && self.0.tuples() == other.0.tuples()
    }
}

impl Eq for RelationValue {}

impl Ord for RelationValue {
    #[inline(never)]
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .layout()
            .cmp(other.0.layout())
            .then_with(|| self.0.tuples().cmp(other.0.tuples()))
    }
}

impl PartialOrd for RelationValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for RelationValue {
    #[inline(never)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.layout().hash(state);
        self.0.tuples().hash(state);
    }
}

impl From<Relation> for Value {
    fn from(relation: Relation) -> Self {
        Value::Relation(RelationValue::new(relation))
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

impl From<Approximate> for Value {
    fn from(approximate: Approximate) -> Self {
        Value::Approximate(approximate)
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
            Value::Approximate(approximate) => write!(f, "{approximate}"),
            Value::Relation(relation) => write!(f, "{}", relation.relation()),
        }
    }
}

/// A value of type Approximate: a binary floating-point number, as IEEE 754 binary64 defines,
/// that is finite and isn't negative zero.
///
/// The arithmetic on Approximates never makes an infinity or a NaN out of finite numbers, since
/// a result too large is an error, and it turns negative zero into zero, which equals it but
/// would print differently. So every Approximate is a number, equal values are the same value,
/// and they compare in their numeric order, which makes them as fit as any value to be in a
/// relation.
#[derive(Clone, Copy, Debug)]
pub struct Approximate(f64);

impl Approximate {
    /// The Approximate that `value` is, if it is finite. Negative zero is zero.
    pub fn new(value: f64) -> Option<Approximate> {
        if !value.is_finite() {
            return None;
        }

        // `-0.0 == 0.0`, so this turns negative zero into zero and leaves every other value.
        Some(Approximate(if value == 0.0 { 0.0 } else { value }))
    }

    /// The Approximate that a literal in a program is, which the compiler has checked is
    /// finite. Negative zero is zero.
    pub const fn literal(value: f64) -> Approximate {
        assert!(value.is_finite(), "an Approximate literal must be finite");
        Approximate(if value == 0.0 { 0.0 } else { value })
    }

    pub fn value(self) -> f64 {
        self.0
    }
}

// Without NaN or negative zero, two Approximates are equal exactly when their bits are, and
// IEEE 754's total order is the numeric order.
impl PartialEq for Approximate {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for Approximate {}

impl PartialOrd for Approximate {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Approximate {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

impl Hash for Approximate {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}

/// As a Detour literal, which always has an exponent, with the fewest digits that read back as
/// the same number.
impl fmt::Display for Approximate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:e}", self.0)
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
    fn approximates_are_finite_numbers_without_negative_zero() {
        assert_eq!(Approximate::new(f64::INFINITY), None);
        assert_eq!(Approximate::new(f64::NAN), None);
        let zero = Approximate::new(-0.0).unwrap();
        assert_eq!(zero, Approximate::new(0.0).unwrap());
        assert_eq!(zero.to_string(), "0e0");
        assert!(Approximate::new(-1.5).unwrap() < Approximate::new(0.25).unwrap());
        assert_eq!(Approximate::new(1500.0).unwrap().to_string(), "1.5e3");
        assert_eq!(
            Approximate::new(0.1 + 0.2).unwrap().to_string(),
            "3.0000000000000004e-1"
        );
    }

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
