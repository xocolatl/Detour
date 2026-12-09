//! Types and values.
//!
//! A value is a scalar, of one of a few built-in types, or a tuple or a relation, whose type is
//! its heading. An ephemeral value is a scalar too: the number of something the runtime has open
//! while the program runs, such as a stream, so that it can be held in relations like any other
//! value. So is a procedure value: which procedure it is, and the arguments it has bound, so that
//! two with the same procedure and equal arguments are equal.
//! User-defined types with possreps will come later. Values of
//! different types are never compared with each other, because every attribute has a single
//! type; the derived ordering across variants exists only so that tuples can be sorted.
//!
//! A relation that is a value is stored once, however many values are the same relation, so that
//! values compare relations by identity (see [`RelationValue`]). It is laid out with its
//! attributes in the order of their names, as a heading's are (see [`Heading`]).
//!
//! These are the representations of Detour's values everywhere: in relations, and in the Rust
//! that the compiler generates for a program, so that a value moves between the two without
//! being converted.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::{Arc, LazyLock, Mutex, PoisonError, Weak};

use num_bigint::BigInt;

use crate::integer::Form as IntegerForm;
use crate::relation::fits;
use crate::{Attribute, Error, Integer, Relation};

/// The types the algebra knows: the built-in scalar types, the types with definitions, the tuple
/// types, and the relation types.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Type {
    Boolean,
    Integer,
    Text,
    Approximate,
    Binary,
    /// The ephemeral values, the numbers of what the runtime has open, such as streams: which
    /// kind of thing each is, and what can be done with it, is the checker's concern.
    Ephemeral,
    /// The procedure values, of every heading, which is the checker's concern.
    Procedure,
    /// The relations with this heading.
    Relation(Heading),
    /// The tuples with this heading.
    Tuple(Heading),
    /// The values of the type with a definition of this name, whose values and constraints are
    /// the checker's and the selectors' concern.
    Defined(Arc<str>),
}

impl Type {
    /// The most values [`Type::values`] lists: 2^32, already some hundred gigabytes of them.
    pub const LISTED: u128 = 1 << 32;

    /// How many values the type has, if finitely many, or `u128::MAX` where that is fewer.
    /// Boolean has two, and Approximate one for each binary64 bit pattern but the infinities,
    /// the NaNs, and negative zero. There are as many tuples of a tuple type as combinations of
    /// its attributes' values, and a relation of a relation type is any set of its tuples.
    /// Integer, Text, and Binary have infinitely many, and so do ephemeral values, whose numbers aren't
    /// bounded. A type with a definition is taken to have infinitely many, since which of its
    /// components' values its constraints allow isn't the engine's to know.
    pub fn count(&self) -> Option<u128> {
        match self {
            Type::Boolean => Some(2),
            Type::Approximate => Some((1 << 64) - (1 << 53) - 1),
            Type::Integer
            | Type::Text
            | Type::Binary
            | Type::Ephemeral
            | Type::Procedure
            | Type::Defined(_) => None,
            Type::Tuple(heading) => combinations(heading),
            Type::Relation(heading) => {
                let tuples = combinations(heading)?;
                Some(
                    u32::try_from(tuples)
                        .ok()
                        .and_then(|n| 1_u128.checked_shl(n))
                        .unwrap_or(u128::MAX),
                )
            }
        }
    }

    /// Whether the type has finitely many values, though there can be far too many to list, as
    /// there are Approximates.
    pub fn is_finite(&self) -> bool {
        self.count().is_some()
    }

    /// Every value of this type, if there are finitely many, and no more than [`Type::LISTED`].
    pub fn values(&self) -> Option<Vec<Value>> {
        if self.count()? > Type::LISTED {
            return None;
        }
        Some(match self {
            Type::Boolean => vec![Value::Boolean(false), Value::Boolean(true)],
            Type::Tuple(heading) => tuples(heading)?
                .into_iter()
                .map(|values| {
                    let tuple = TupleValue::new(heading.clone(), values)
                        .expect("values of the tuple's own heading");
                    Value::from(tuple)
                })
                .collect(),
            Type::Relation(heading) => {
                // The tuples a relation of this type can have, of which there are no more than
                // 32, or there would be too many relations.
                let tuples = tuples(heading)?;

                // The bits of each number below 2^n say which of the n tuples a relation has.
                (0..1_u64 << tuples.len())
                    .map(|set| {
                        let chosen = tuples
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| set >> i & 1 == 1)
                            .map(|(_, tuple)| tuple.clone());
                        let relation = Relation::new(heading.attributes().to_vec(), chosen)
                            .expect("tuples of the relation's own heading");
                        Value::from(relation)
                    })
                    .collect()
            }
            // Integer, Text, Binary, ephemeral values, procedure values, and the values of types
            // with definitions have infinitely many values, and Approximate more than the limit.
            Type::Integer
            | Type::Text
            | Type::Binary
            | Type::Ephemeral
            | Type::Procedure
            | Type::Approximate
            | Type::Defined(_) => unreachable!("a type with more values than the limit"),
        })
    }
}

/// How many combinations of values of its attributes `heading` has, if finitely many, or
/// `u128::MAX` where that is fewer: one, the empty tuple, if it has none.
fn combinations(heading: &Heading) -> Option<u128> {
    let mut combinations: u128 = 1;
    for attribute in heading.attributes() {
        combinations = combinations.saturating_mul(attribute.ty.count()?);
    }
    Some(combinations)
}

/// Every combination of values of the attributes of `heading`, in the order of the heading, which
/// is how tuples are laid out, if each attribute's type has its values listed.
fn tuples(heading: &Heading) -> Option<Vec<Vec<Value>>> {
    let mut tuples: Vec<Vec<Value>> = vec![Vec::new()];
    for attribute in heading.attributes() {
        let values = attribute.ty.values()?;
        tuples = tuples
            .iter()
            .flat_map(|tuple| {
                values.iter().map(move |value| {
                    let mut extended = tuple.clone();
                    extended.push(value.clone());
                    extended
                })
            })
            .collect();
    }
    Some(tuples)
}

/// Written as Detour writes types: a scalar type's name, `Tuple {a: A, b: B}`, or
/// `Relation {a: A, b: B}`.
impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Boolean => f.write_str("Boolean"),
            Type::Integer => f.write_str("Integer"),
            Type::Text => f.write_str("Text"),
            Type::Approximate => f.write_str("Approximate"),
            Type::Binary => f.write_str("Binary"),
            Type::Ephemeral => f.write_str("Ephemeral"),
            Type::Procedure => f.write_str("Procedure"),
            Type::Tuple(heading) => write!(f, "Tuple {heading}"),
            Type::Relation(heading) => write!(f, "Relation {heading}"),
            Type::Defined(name) => f.write_str(name),
        }
    }
}

/// A tuple type's or a relation type's heading: its attributes, in the order of their names, no
/// two alike. Two headings are equal when they have the same attributes, with the same types.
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

/// Written as Detour writes headings: `{a: A, b: B}`.
impl fmt::Display for Heading {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (i, attribute) in self.attributes().iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}: {}", attribute.name, attribute.ty)?;
        }
        f.write_str("}")
    }
}

/// A value: a scalar, a tuple, or a relation.
///
/// An Integer is held in one of two forms: as an `i64` where it fits in one, as nearly all do,
/// and otherwise as a [`BigInteger`]. An Integer that fits is always held as an `i64`, so that
/// equal Integers are held alike, and comparing two of the usual ones, as sorting tuples does
/// over and over, is just comparing two machine words. [`Value::integer`] gives either as an
/// [`Integer`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Boolean(bool),
    /// An Integer that fits in an `i64`.
    Integer(i64),
    /// An Integer that doesn't.
    BigInteger(BigInteger),
    Text(Text),
    Approximate(Approximate),
    Binary(Binary),
    Relation(RelationValue),
    Ephemeral(Ephemeral),
    Procedure(Procedure),
    Tuple(TupleValue),
    Defined(DefinedValue),
}

/// Something the runtime has open while the program runs, such as a stream, by the number the
/// runtime knows it by. Two are equal when they are the same thing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ephemeral(pub u64);

impl fmt::Display for Ephemeral {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "<ephemeral {}>", self.0)
    }
}

impl From<Ephemeral> for Value {
    fn from(ephemeral: Ephemeral) -> Value {
        Value::Ephemeral(ephemeral)
    }
}

/// A procedure value: the procedure, by the number the generated program knows it by, and the
/// arguments it has bound, by their parameters' names, in the order of the names. Two are equal
/// when they are the same procedure with equal arguments bound.
///
/// It is held behind one shared pointer, so that a value holding one is no larger than any other.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Procedure(Arc<Bound>);

/// What a procedure value is made of.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Bound {
    procedure: u32,
    arguments: Vec<(Arc<str>, Value)>,
}

impl Procedure {
    /// The procedure numbered `procedure`, with `bound` bound, in any order.
    pub fn new(procedure: u32, bound: Vec<(&str, Value)>) -> Procedure {
        let mut arguments: Vec<(Arc<str>, Value)> = bound
            .into_iter()
            .map(|(name, value)| (Arc::from(name), value))
            .collect();
        arguments.sort_by(|a, b| a.0.cmp(&b.0));
        Procedure(Arc::new(Bound {
            procedure,
            arguments,
        }))
    }

    /// The number of the procedure.
    pub fn procedure(&self) -> u32 {
        self.0.procedure
    }

    /// The argument bound to the parameter `name`, if any.
    pub fn bound(&self, name: &str) -> Option<&Value> {
        self.0
            .arguments
            .iter()
            .find(|(parameter, _)| &**parameter == name)
            .map(|(_, value)| value)
    }
}

impl fmt::Display for Procedure {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "<procedure {}", self.0.procedure)?;
        for (name, value) in &self.0.arguments {
            write!(f, ", {name}: {value}")?;
        }
        f.write_str(">")
    }
}

impl From<Procedure> for Value {
    fn from(procedure: Procedure) -> Value {
        Value::Procedure(procedure)
    }
}

/// A tuple that is a value: its heading, and its attributes' values, in the order of the
/// heading's attributes, which is the order of their names. Two are equal when they have the
/// same heading and equal values.
///
/// It is held behind one shared pointer, so that a value holding one is no larger than any other.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TupleValue(Arc<Attributed>);

/// What a tuple value is made of.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Attributed {
    heading: Heading,
    values: Box<[Value]>,
}

impl TupleValue {
    /// The tuple with the heading `heading` and the values `values`, one for each of its
    /// attributes, in their order, each of its attribute's type.
    pub fn new(heading: Heading, values: Vec<Value>) -> Result<TupleValue, Error> {
        fits(heading.attributes(), &values)?;
        Ok(TupleValue(Arc::new(Attributed {
            heading,
            values: values.into(),
        })))
    }

    /// The tuple's heading.
    pub fn heading(&self) -> &Heading {
        &self.0.heading
    }

    /// The values of the tuple's attributes, in the order of its heading's.
    pub fn values(&self) -> &[Value] {
        &self.0.values
    }

    /// The value of the tuple's attribute `name`, if it has one.
    pub fn value(&self, name: &str) -> Option<&Value> {
        let attributes = self.heading().attributes();
        let position = attributes
            .binary_search_by(|attribute| (*attribute.name).cmp(name))
            .ok()?;
        Some(&self.values()[position])
    }
}

/// Written as Detour writes a tuple: `{a: 1, b: "x"}`.
impl fmt::Display for TupleValue {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("{")?;
        let attributes = self.heading().attributes();
        for (i, (attribute, value)) in attributes.iter().zip(self.values()).enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}: {value}", attribute.name)?;
        }
        f.write_str("}")
    }
}

impl From<TupleValue> for Value {
    fn from(tuple: TupleValue) -> Value {
        Value::Tuple(tuple)
    }
}

/// A value of a type with a definition: the type's name, and the values of the components of
/// the possible representation it was selected by, in the order of their names. It carries its
/// type, so it is never equal to a value of another type with the same components. Which values
/// the type has, its constraints say, which the selectors check before they make one.
///
/// It is held behind one shared pointer, as a tuple value is.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefinedValue(Arc<Defined>);

/// What a value of a type with a definition is made of.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Defined {
    ty: Arc<str>,
    components: Attributed,
}

impl DefinedValue {
    /// The value of the type called `ty` whose components are `components`, by name, each
    /// with its value.
    pub fn new(ty: &str, components: Vec<(&str, Value)>) -> Result<DefinedValue, Error> {
        let mut components = components;
        components.sort_by(|a, b| a.0.cmp(b.0));
        let heading = Heading::new(
            components
                .iter()
                .map(|(name, value)| Attribute::new(name, value.ty()))
                .collect(),
        )?;
        let values = components.into_iter().map(|(_, value)| value).collect();
        Ok(DefinedValue(Arc::new(Defined {
            ty: Arc::from(ty),
            components: Attributed { heading, values },
        })))
    }

    /// The name of the value's type.
    pub fn ty(&self) -> &str {
        &self.0.ty
    }

    /// The values of the value's components, in the order of their names.
    pub fn values(&self) -> &[Value] {
        &self.0.components.values
    }
}

/// Written as Detour selects one: `Length{value: 3e0}`.
impl fmt::Display for DefinedValue {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(self.ty())?;
        f.write_str("{")?;
        let attributes = self.0.components.heading.attributes();
        for (i, (attribute, value)) in attributes.iter().zip(self.values()).enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}: {value}", attribute.name)?;
        }
        f.write_str("}")
    }
}

impl From<DefinedValue> for Value {
    fn from(defined: DefinedValue) -> Value {
        Value::Defined(defined)
    }
}

/// An Integer too large for an `i64`, as a value holds one.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigInteger(Arc<BigInt>);

impl Value {
    /// Whether the value is of type `ty`, which is quicker to tell than to work out its type.
    #[inline]
    pub fn is_of(&self, ty: &Type) -> bool {
        match (self, ty) {
            (Value::Boolean(_), Type::Boolean)
            | (Value::Integer(_) | Value::BigInteger(_), Type::Integer)
            | (Value::Text(_), Type::Text)
            | (Value::Approximate(_), Type::Approximate)
            | (Value::Binary(_), Type::Binary)
            | (Value::Ephemeral(_), Type::Ephemeral)
            | (Value::Procedure(_), Type::Procedure) => true,
            (Value::Relation(relation), Type::Relation(heading)) => {
                relation.relation().layout() == heading.attributes()
            }
            (Value::Tuple(tuple), Type::Tuple(heading)) => tuple.heading() == heading,
            // Which types' values fit where, those of a type's subtypes among them, is the
            // checker's to say: the engine knows the types by name, not the subtypes of each.
            (Value::Defined(_), Type::Defined(_)) => true,
            _ => false,
        }
    }

    pub fn ty(&self) -> Type {
        match self {
            Value::Boolean(_) => Type::Boolean,
            Value::Integer(_) | Value::BigInteger(_) => Type::Integer,
            Value::Text(_) => Type::Text,
            Value::Approximate(_) => Type::Approximate,
            Value::Binary(_) => Type::Binary,
            Value::Relation(relation) => Type::Relation(relation.heading()),
            Value::Ephemeral(_) => Type::Ephemeral,
            Value::Procedure(_) => Type::Procedure,
            Value::Tuple(tuple) => Type::Tuple(tuple.heading().clone()),
            Value::Defined(defined) => Type::Defined(Arc::from(defined.ty())),
        }
    }

    /// The Integer the value is, in whichever form it is held, if it is one.
    #[inline]
    pub fn integer(&self) -> Option<Integer> {
        match self {
            Value::Integer(small) => Some(Integer::from(*small)),
            Value::BigInteger(BigInteger(big)) => Some(Integer(IntegerForm::Big(big.clone()))),
            _ => None,
        }
    }

    /// Where the value's type comes in the order of values of different types, which only
    /// needs to be fixed, since only values of one type are compared in any one attribute.
    fn rank(&self) -> u8 {
        match self {
            Value::Boolean(_) => 0,
            Value::Integer(_) | Value::BigInteger(_) => 1,
            Value::Text(_) => 2,
            Value::Approximate(_) => 3,
            Value::Relation(_) => 4,
            Value::Ephemeral(_) => 5,
            Value::Procedure(_) => 6,
            Value::Tuple(_) => 7,
            Value::Defined(_) => 8,
            Value::Binary(_) => 9,
        }
    }

    /// The comparison of two values held in different forms: an Integer of each form, which
    /// compare as numbers, or values of different types, which compare by [`Value::rank`].
    #[cold]
    #[inline(never)]
    fn compare_forms(&self, other: &Value) -> Ordering {
        match (self.integer(), other.integer()) {
            (Some(left), Some(right)) => left.cmp(&right),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl Ord for Value {
    /// Values of one type compare as their type orders them: Integers by number, Texts by
    /// character, and so on. Comparing two of the same form is kept inline, since sorting does
    /// it over and over, and the rest is kept out of line.
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Value::Integer(left), Value::Integer(right)) => left.cmp(right),
            (Value::Text(left), Value::Text(right)) => left.cmp(right),
            (Value::Boolean(left), Value::Boolean(right)) => left.cmp(right),
            (Value::Approximate(left), Value::Approximate(right)) => left.cmp(right),
            (Value::Binary(left), Value::Binary(right)) => left.cmp(right),
            (Value::Relation(left), Value::Relation(right)) => left.cmp(right),
            (Value::Ephemeral(left), Value::Ephemeral(right)) => left.cmp(right),
            (Value::Procedure(left), Value::Procedure(right)) => left.cmp(right),
            (Value::Tuple(left), Value::Tuple(right)) => left.cmp(right),
            (Value::Defined(left), Value::Defined(right)) => left.cmp(right),
            _ => self.compare_forms(other),
        }
    }
}

impl PartialOrd for Value {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// A relation as a value: one stored once, however many values are the same relation, so that
/// equal relations are the same allocation (see [`Table`]). Values then compare and hash by
/// identity, as cheaply as integers do, and without comparing other values: a value's own
/// comparisons don't recurse, which keeps them simple enough to inline wherever values are
/// compared, as when tuples are sorted. They are ordered by a hash of their content first, so
/// that tuples holding relations sort the same way on every run, and by identity only where
/// hashes collide.
///
/// The relation is laid out with its attributes in the order of their names. It is behind one
/// pointer, so that a value of any type stays as small as a Text, which every tuple's values pay
/// for.
#[derive(Clone)]
pub struct RelationValue(Arc<Interned>);

/// A relation stored as a value, with the hash of its content.
struct Interned {
    relation: Relation,
    hash: u64,
}

impl RelationValue {
    /// The value that `relation` is: the one already stored, if a value is that relation.
    pub fn new(relation: Relation) -> RelationValue {
        let mut names: Vec<&str> = relation.layout().iter().map(|a| &*a.name).collect();
        names.sort_unstable();
        let relation = relation
            .with_prefix(&names)
            .expect("a relation's own attributes, each once");

        // The hasher has fixed keys, so the hash is the same on every run. Relations held as
        // values within this one hash by their own content hashes.
        let mut hasher = std::hash::DefaultHasher::new();
        relation.layout().hash(&mut hasher);
        relation.tuples().hash(&mut hasher);
        let hash = hasher.finish();

        let mut table = TABLE.lock().unwrap_or_else(PoisonError::into_inner);
        table.intern(relation, hash)
    }

    /// The relation.
    pub fn relation(&self) -> &Relation {
        &self.0.relation
    }

    /// The relation's heading, which its layout already is.
    pub fn heading(&self) -> Heading {
        Heading(self.0.relation.layout_arc())
    }
}

impl fmt::Debug for RelationValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0.relation, f)
    }
}

impl PartialEq for RelationValue {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for RelationValue {}

impl Ord for RelationValue {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .hash
            .cmp(&other.0.hash)
            .then_with(|| Arc::as_ptr(&self.0).cmp(&Arc::as_ptr(&other.0)))
    }
}

impl PartialOrd for RelationValue {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for RelationValue {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash.hash(state);
    }
}

/// The relations stored as values, which every program shares.
static TABLE: LazyLock<Mutex<Table>> = LazyLock::new(|| Mutex::new(Table::default()));

/// The relations stored as values, by the hashes of their content. It holds them weakly: a
/// relation goes when the last value that is it does, and its entry is left behind until a sweep
/// clears it. A sweep runs whenever the table has doubled since the last, so the dead entries
/// never outnumber the live ones for long, at a cost spread over the relations stored.
///
/// One lock guards the table, which is only taken to store a relation as a value, never to
/// compare values. Programs run on one thread so far; once transactions run concurrently, values
/// made at once wait for each other here.
#[derive(Default)]
struct Table {
    buckets: HashMap<u64, Vec<Weak<Interned>>>,
    /// How many entries the buckets hold, live or dead.
    entries: usize,
    /// How many the last sweep left.
    swept: usize,
}

impl Table {
    /// The value that `relation`, laid out in the order of its attributes' names and with this
    /// content hash, is: the stored one that equals it, or else itself, newly stored.
    fn intern(&mut self, relation: Relation, hash: u64) -> RelationValue {
        let bucket = self.buckets.entry(hash).or_default();
        for entry in bucket.iter() {
            if let Some(stored) = entry.upgrade()
                && stored.relation.layout() == relation.layout()
                && stored.relation.tuples() == relation.tuples()
            {
                return RelationValue(stored);
            }
        }

        let stored = Arc::new(Interned { relation, hash });
        bucket.push(Arc::downgrade(&stored));
        self.entries += 1;
        if self.entries >= 2 * self.swept.max(1024) {
            self.sweep();
        }

        RelationValue(stored)
    }

    /// Clears the entries of the relations no value is any more.
    fn sweep(&mut self) {
        self.buckets.retain(|_, bucket| {
            bucket.retain(|entry| entry.strong_count() > 0);
            !bucket.is_empty()
        });
        self.entries = self.buckets.values().map(Vec::len).sum();
        self.swept = self.entries;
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

impl From<Integer> for Value {
    /// The value of `integer`, held as an `i64` if it fits in one, as it is in an Integer.
    fn from(integer: Integer) -> Self {
        match integer.0 {
            IntegerForm::Small(small) => Value::Integer(small),
            IntegerForm::Big(big) => Value::BigInteger(BigInteger(big)),
        }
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

impl From<Binary> for Value {
    fn from(binary: Binary) -> Self {
        Value::Binary(binary)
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
            Value::BigInteger(BigInteger(big)) => write!(f, "{big}"),
            Value::Text(text) => write!(f, "{text:?}"),
            Value::Approximate(approximate) => write!(f, "{approximate}"),
            Value::Binary(binary) => write!(f, "{binary}"),
            Value::Relation(relation) => write!(f, "{}", relation.relation()),
            Value::Ephemeral(ephemeral) => write!(f, "{ephemeral}"),
            Value::Procedure(procedure) => write!(f, "{procedure}"),
            Value::Tuple(tuple) => write!(f, "{tuple}"),
            Value::Defined(defined) => write!(f, "{defined}"),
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

/// A value of type Binary: a sequence of bytes, shared through a reference count, so copying one
/// never copies its bytes.
///
/// It has one form, where Text has two: a second, for literals, would need a tag of its own,
/// which would make every `Value` larger (see the test `values_stay_small`). The code generator
/// makes each literal once, in a static, instead.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Binary(Arc<[u8]>);

impl Binary {
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

impl Deref for Binary {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_bytes()
    }
}

/// Moves the bytes, once, into a shared Binary.
impl From<Vec<u8>> for Binary {
    fn from(bytes: Vec<u8>) -> Self {
        Binary(bytes.into())
    }
}

/// Shows the Binary as its literal: `x"` and two lower-case hexadecimal digits for each byte.
impl fmt::Display for Binary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("x\"")?;
        for byte in self.as_bytes() {
            write!(f, "{byte:02x}")?;
        }
        f.write_str("\"")
    }
}

impl fmt::Debug for Binary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;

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

    /// Every tuple holds one `Value` per attribute, so a larger `Value` costs memory and sorting
    /// time everywhere. Text's two forms fit in the space its reference count already needed.
    #[test]
    fn values_stay_small() {
        assert_eq!(std::mem::size_of::<Value>(), 24);
    }

    #[test]
    fn a_finite_type_has_its_values_listed_if_there_are_few_enough() {
        let heading = |types: &[(&str, Type)]| {
            Type::Relation(
                Heading::new(
                    types
                        .iter()
                        .map(|(name, ty)| Attribute::new(name, ty.clone()))
                        .collect(),
                )
                .unwrap(),
            )
        };

        // A relation of one Boolean attribute has none, either, or both of its two tuples.
        let flags = heading(&[("flag", Type::Boolean)]);
        assert!(flags.is_finite());
        let values = flags.values().unwrap();
        let mut cardinalities: Vec<usize> = values
            .iter()
            .map(|value| match value {
                Value::Relation(relation) => {
                    assert!(value.is_of(&flags));
                    relation.relation().cardinality()
                }
                other => panic!("{other} isn't a relation"),
            })
            .collect();
        cardinalities.sort();
        assert_eq!(cardinalities, [0, 1, 1, 2]);
        assert_eq!(values.iter().collect::<HashSet<_>>().len(), 4);

        // Two Boolean attributes give four tuples, and so sixteen relations.
        let pairs = heading(&[("a", Type::Boolean), ("b", Type::Boolean)]);
        assert_eq!(pairs.values().map(|values| values.len()), Some(16));

        // Five Boolean attributes give 32 tuples, and so 2^32 relations, as many as are listed,
        // and six give 2^64. Approximates are finite, but far more than are listed, and so are
        // the relations of them.
        let booleans = |n: usize| {
            let names: Vec<String> = (0..n).map(|i| format!("b{i}")).collect();
            heading(
                &names
                    .iter()
                    .map(|name| (name.as_str(), Type::Boolean))
                    .collect::<Vec<_>>(),
            )
        };
        assert_eq!(booleans(5).count(), Some(Type::LISTED));
        assert_eq!(booleans(6).count(), Some(1 << 64));
        assert_eq!(booleans(6).values(), None);
        assert_eq!(Type::Approximate.count(), Some(18_437_736_874_454_810_623));
        let numbers = heading(&[("x", Type::Approximate), ("flag", Type::Boolean)]);
        assert!(Type::Approximate.is_finite() && numbers.is_finite());
        assert_eq!(numbers.count(), Some(u128::MAX));
        assert_eq!(Type::Approximate.values(), None);
        assert_eq!(numbers.values(), None);

        // Integers and Texts are infinite, and so is a relation type with one of them.
        assert_eq!(Type::Integer.count(), None);
        assert!(!Type::Integer.is_finite() && !Type::Text.is_finite());
        assert!(!heading(&[("n", Type::Integer)]).is_finite());
    }

    #[test]
    fn a_tuple_type_has_a_tuple_for_each_combination_of_values() {
        let heading = |types: &[(&str, Type)]| {
            Heading::new(
                types
                    .iter()
                    .map(|(name, ty)| Attribute::new(name, ty.clone()))
                    .collect(),
            )
            .unwrap()
        };

        // Two Boolean attributes give four tuples, each of the type, and no two equal.
        let pairs = Type::Tuple(heading(&[("b", Type::Boolean), ("a", Type::Boolean)]));
        assert_eq!(pairs.to_string(), "Tuple {a: Boolean, b: Boolean}");
        assert_eq!(pairs.count(), Some(4));
        let values = pairs.values().unwrap();
        assert!(values.iter().all(|value| value.is_of(&pairs)));
        assert_eq!(values.iter().collect::<HashSet<_>>().len(), 4);

        // The empty tuple is the only one with no attributes, and a tuple type with an Integer
        // attribute is infinite.
        assert_eq!(Type::Tuple(heading(&[])).values().map(|v| v.len()), Some(1));
        assert!(!Type::Tuple(heading(&[("n", Type::Integer)])).is_finite());

        // A tuple is written as Detour writes one, and its values must fit its heading.
        let point = heading(&[("y", Type::Text), ("x", Type::Integer)]);
        let tuple = TupleValue::new(point.clone(), vec![Value::from(1), Value::from("up")]);
        assert_eq!(tuple.unwrap().to_string(), "{x: 1, y: \"up\"}");
        assert!(TupleValue::new(point.clone(), vec![Value::from(1)]).is_err());
        assert!(TupleValue::new(point, vec![Value::from("up"), Value::from(1)]).is_err());
    }

    /// Relations no value is any more don't stay in the table: its entries stay within twice
    /// what the last sweep left, however many relations come and go.
    #[test]
    fn the_table_forgets_relations_no_value_is() {
        let mut table = Table::default();
        for n in 0..10_000 {
            let relation = Relation::new(
                vec![Attribute::new("n", Type::Integer)],
                vec![vec![Value::from(n)]],
            )
            .unwrap();
            let value = table.intern(relation, n as u64);
            drop(value);
        }
        assert!(table.entries <= 2048, "{} entries", table.entries);

        // One still a value is kept, and found again.
        let relation = || {
            Relation::new(
                vec![Attribute::new("n", Type::Integer)],
                vec![vec![Value::from(-1)]],
            )
            .unwrap()
        };
        let kept = table.intern(relation(), 7);
        table.sweep();
        assert_eq!(table.intern(relation(), 7), kept);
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
