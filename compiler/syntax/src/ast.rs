//! The syntax tree the parser produces.
//!
//! Every node records the byte range of the source text it came from, so that later stages can
//! point at exactly the right place when they report a problem. Names keep their text as
//! written; nothing here knows what a name refers to. That is settled later, against the
//! prelude and the program's own declarations.
//!
//! The tree covers only what the parser handles so far. It grows with the parser.

use std::ops::Range;

/// A byte range in the source text.
pub type Span = Range<usize>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

/// A whole source file: its top-level declarations, which have no order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct File {
    pub items: Vec<Item>,
}

impl File {
    /// The parameter named `name` of the file's `program` declaration, if it has one.
    pub fn supplied(&self, name: &str) -> Option<&ProgramParameter> {
        self.items
            .iter()
            .filter_map(|item| match item {
                Item::Program(program) => Some(program),
                _ => None,
            })
            .flat_map(|program| &program.parameters)
            .find(|parameter| parameter.name.text == name)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Type(TypeDeclaration),
    Alias(Alias),
    Operator(Operator),
    Program(Program),
    /// `var name: Type;`, `var name: Type := value;`, or `var name = value;`: a global
    /// variable, in the program's database, written as a local variable is.
    Global(Local),
    /// `const name = value;` or `const name: Type = value;`: a global constant, written as a
    /// local constant is.
    Constant(Constant),
    /// `implementation for type T {...} canonical {...};`: how the possible representations of
    /// a type correspond.
    Implementation(Implementation),
}

/// `type Name;`, `type Name is Supertype;`, `type Name is {Supertype, ...};`, or
/// `type Name {...};`, or `type Name is Supertype {...};`: a type, with its definition, or with
/// none, which in the prelude makes it built in, and in a program a dummy type, and the types it
/// is an immediate subtype of, if any.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDeclaration {
    pub name: Name,
    pub supertypes: Vec<Name>,
    pub definition: Option<TypeDefinition>,
    pub span: Span,
}

/// `{ {name: Type, ...} constraint condition, ..., constraint condition }`: the definition of a
/// type, by its possible representations, which have no order, and a subtype's constraint of
/// its own, if it has one, which says which of its supertypes' values are its, by the components
/// of their possible representations, which are its too.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDefinition {
    pub representations: Vec<Representation>,
    pub constraint: Option<Expression>,
    pub span: Span,
}

/// `implementation for type T { name = value, ... } canonical {name, ...};`: how the possible
/// representations of the type `T` correspond, which its declaration doesn't say. It defines
/// components from others, in no order, and names the canonical components, those of one
/// possible representation, which the values whose most specific type is `T` hold, and every
/// other component is worked out from. A subtype's implementation can leave them out, and its
/// values are held as its supertype's are then.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Implementation {
    pub ty: Name,
    pub definitions: Vec<ComponentDefinition>,
    pub canonical: Option<Vec<Name>>,
    pub span: Span,
}

/// `name = value`: a component of a type, worked out from others, which `value` names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComponentDefinition {
    pub name: Name,
    pub value: Expression,
    pub span: Span,
}

/// `{name: Type, ...} constraint condition`, a type's possible representation, whose components
/// are the values a value of the type can be selected by, and its constraint, if it has one: the
/// condition they must meet. Its selector is a function named after the type, whose parameters
/// are the components, and which checks its constraint, and no other: a type's representations
/// are written by its designer to agree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Representation {
    pub components: Vec<AttributeType>,
    pub constraint: Option<Expression>,
    pub span: Span,
}

/// `type alias Name = Type;`: another name for a type, not a new type. Wherever the name is
/// written, it means exactly the type it stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alias {
    pub name: Name,
    pub target: TypeExpression,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperatorKind {
    Function,
    Procedure,
}

/// A function or a procedure. One without a body is built in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operator {
    pub kind: OperatorKind,
    pub name: Name,
    pub parameters: Vec<Parameter>,
    /// The type after `->`. Every function has one and no procedure does.
    pub result: Option<TypeExpression>,
    pub body: Option<Block>,
    pub span: Span,
}

/// `program {heading} [ ... ];`: where the program starts.
///
/// The runtime runs the body, supplying what the heading asks for, such as
/// `var exit_code: Integer`. The program has no name, so it can't be called. The prelude's
/// `program` has no body: its heading says what the runtime can supply.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    /// The `program` keyword, which stands in for a name when the declaration is pointed at.
    pub keyword: Span,
    pub parameters: Vec<ProgramParameter>,
    pub body: Option<Block>,
    pub span: Span,
}

/// One parameter of a `program` declaration's heading: something the runtime supplies. A
/// program's own `program` can leave out a parameter's type, which is then the type the
/// prelude's `program` gives the parameter of the same name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramParameter {
    pub mode: Mode,
    pub name: Name,
    pub ty: Option<TypeExpression>,
    /// Its keys, if its values are relations.
    pub keys: Vec<Key>,
    pub span: Span,
}

impl ProgramParameter {
    /// The parameter, with its type: the one written, or else the one the `program` of
    /// `prelude` gives the parameter of the same name, if there is one. Its keys are those
    /// written, or, where neither its type nor keys are, those the prelude gives it.
    pub fn resolved(&self, prelude: &File) -> Option<Parameter> {
        let supplied = prelude.supplied(&self.name.text);
        let ty = match &self.ty {
            Some(ty) => ty,
            None => supplied?.ty.as_ref()?,
        };
        let keys = match (&self.ty, supplied) {
            (None, Some(supplied)) if self.keys.is_empty() => supplied.keys.clone(),
            _ => self.keys.clone(),
        };
        Some(Parameter {
            mode: self.mode,
            name: self.name.clone(),
            ty: ty.clone(),
            keys,
            span: self.span.clone(),
        })
    }
}

/// How a parameter passes its value. `const` is the default when no mode is written.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Mode {
    #[default]
    Const,
    Var,
    Out,
}

/// One attribute of an operator's heading, such as `out port: Port`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub mode: Mode,
    pub name: Name,
    pub ty: TypeExpression,
    /// Its keys, if its values are relations: part of its routine's contract, which a `const`
    /// or `var` argument must meet when the call is made, and a `var` or `out` parameter's
    /// values when the routine gives them.
    pub keys: Vec<Key>,
    pub span: Span,
}

/// A type, as written: the name of a declared type, or a relation type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeExpression {
    /// The name of a declared type, such as `Integer`.
    Named(Name),
    /// `Relation {name: Type}`, the type of the relations with that heading. A heading with
    /// `...` among its attributes, as in `Relation {name: Type, ...}`, stands for the relation
    /// types whose headings have those attributes and any others: a parameter of a built-in
    /// takes a relation of any of them. `others` is where the `...` is.
    Relation {
        heading: Vec<AttributeType>,
        others: Option<Span>,
        span: Span,
    },
    /// `type T`, a type variable: in a built-in's heading, whatever type its argument gives it,
    /// the same type wherever `type T` appears there.
    Variable { name: Name, span: Span },
    /// `Procedure {name: Type}`, the type of the procedure values whose parameters still to be
    /// given are those, all `const`.
    Procedure {
        heading: Vec<AttributeType>,
        span: Span,
    },
    /// `Tuple {name: Type}`, the type of the tuples with that heading.
    Tuple {
        heading: Vec<AttributeType>,
        span: Span,
    },
    /// `Relation heading of p` or `Tuple heading of p`, a type whose heading is that of the
    /// argument for the parameter `p`, in a built-in's heading: of its type, a relation type or a
    /// tuple type, whichever it is.
    HeadingOf {
        generator: Generator,
        parameter: Name,
        span: Span,
    },
}

/// What makes a type of a heading: relations, or tuples.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Generator {
    Relation,
    Tuple,
}

impl Generator {
    /// The word the type is written with.
    pub fn keyword(self) -> &'static str {
        match self {
            Generator::Relation => "Relation",
            Generator::Tuple => "Tuple",
        }
    }
}

/// An attribute that a projection or a renaming names, and the name it has in the result:
/// `name`, which is the attribute's own name unless `as` gives another, as in `a as b`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Renaming {
    pub attribute: Name,
    pub name: Name,
}

/// An attribute that `extend` or `replace` gives a value computed from each tuple:
/// `attribute := value`, or, in `replace`, one of Date's shorthands for that, as `insert pets r`
/// is `pets := pets union r`, which the parser writes as what it stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Computed {
    pub attribute: Name,
    pub value: Expression,
    /// The shorthand the attribute's value was written as, if it was.
    pub shorthand: Option<Shorthand>,
}

/// One attribute of a heading that has types: `name: Type`. In a built-in's heading, the name
/// can be `_`, for the heading's only attribute, whatever its name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttributeType {
    pub name: Name,
    pub ty: TypeExpression,
    /// The keys of a possible representation's component, whose type is a relation type. Other
    /// attributes have none.
    pub keys: Vec<Key>,
    pub span: Span,
}

/// `key {a, b}`, after the type of a variable, a constant, or a possible representation's
/// component, whose values are relations: no two tuples of its value agree on all of the
/// attributes it names, so `key {}` lets it have one tuple at most.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Key {
    pub attributes: Vec<Name>,
    pub span: Span,
}

impl TypeExpression {
    pub fn span(&self) -> Span {
        match self {
            TypeExpression::Named(name) => name.span.clone(),
            TypeExpression::Relation { span, .. }
            | TypeExpression::Variable { span, .. }
            | TypeExpression::Procedure { span, .. }
            | TypeExpression::Tuple { span, .. }
            | TypeExpression::HeadingOf { span, .. } => span.clone(),
        }
    }

    /// The type's canonical text, the same however the type is written: a declared type's
    /// name, `Relation {a: A, b: B}`, with the attributes in the order of their names and any
    /// `...` last, or for the relations with no attributes, `Boolean`, which they are,
    /// `Tuple {a: A, b: B}` and `Procedure {a: A, b: B}` likewise, a type variable's `type T`,
    /// or `Relation heading of p` or `Tuple heading of p`.
    pub fn text(&self) -> String {
        self.text_with(&|_| None)
    }

    /// The type's canonical text, as [`TypeExpression::text`] gives it, but with each name that
    /// `named` gives a text for, at any depth, replaced by that text: an alias's name by the
    /// text of the type it stands for.
    pub fn text_with(&self, named: &dyn Fn(&str) -> Option<String>) -> String {
        let heading = |heading: &[AttributeType]| -> Vec<(String, String)> {
            heading
                .iter()
                .map(|attribute| (attribute.name.text.clone(), attribute.ty.text_with(named)))
                .collect()
        };
        match self {
            TypeExpression::Named(name) => named(&name.text).unwrap_or_else(|| name.text.clone()),
            TypeExpression::Variable { name, .. } => format!("type {}", name.text),
            TypeExpression::HeadingOf {
                generator,
                parameter,
                ..
            } => format!("{} heading of {}", generator.keyword(), parameter.text),
            TypeExpression::Procedure { heading: h, .. } => procedure_type(heading(h)),
            TypeExpression::Tuple { heading: h, .. } => tuple_type(heading(h)),
            TypeExpression::Relation {
                heading: h, others, ..
            } => {
                if others.is_some() {
                    open_relation_type(heading(h))
                } else {
                    relation_type(heading(h))
                }
            }
        }
    }

    /// The names of the declared types it is written with, those of the attributes of a
    /// relation type or a tuple type, and of the parameters of a procedure type, included. A type
    /// variable's name isn't one, nor is the parameter a heading is taken from.
    pub fn names(&self) -> Vec<&Name> {
        match self {
            TypeExpression::Named(name) => vec![name],
            TypeExpression::Variable { .. } | TypeExpression::HeadingOf { .. } => Vec::new(),
            TypeExpression::Relation { heading, .. }
            | TypeExpression::Procedure { heading, .. }
            | TypeExpression::Tuple { heading, .. } => heading
                .iter()
                .flat_map(|attribute| attribute.ty.names())
                .collect(),
        }
    }
}

/// The canonical text of the relation type whose heading has these attributes and types:
/// `Relation {a: A, b: B}`, with the attributes in the order of their names. With no attributes,
/// it is `Boolean`, since the relations with no attributes are the Boolean values: `true` has the
/// one tuple with no attributes, and `false` has none.
pub fn relation_type(attributes: impl IntoIterator<Item = (String, String)>) -> String {
    let mut attributes: Vec<(String, String)> = attributes.into_iter().collect();
    if attributes.is_empty() {
        return "Boolean".to_owned();
    }
    attributes.sort();
    let attributes: Vec<String> = attributes
        .iter()
        .map(|(name, ty)| format!("{name}: {ty}"))
        .collect();

    format!("Relation {{{}}}", attributes.join(", "))
}

/// The canonical text of the tuple type whose heading has these attributes and types:
/// `Tuple {a: A, b: B}`, with the attributes in the order of their names, or `Tuple {}` with
/// none.
pub fn tuple_type(attributes: impl IntoIterator<Item = (String, String)>) -> String {
    let mut attributes: Vec<(String, String)> = attributes.into_iter().collect();
    attributes.sort();
    let attributes: Vec<String> = attributes
        .iter()
        .map(|(name, ty)| format!("{name}: {ty}"))
        .collect();

    format!("Tuple {{{}}}", attributes.join(", "))
}

/// The canonical text of the procedure type whose parameters still to be given have these names
/// and types: `Procedure {a: A, b: B}`, with the parameters in the order of their names, or
/// `Procedure {}` with none.
pub fn procedure_type(parameters: impl IntoIterator<Item = (String, String)>) -> String {
    let mut parameters: Vec<(String, String)> = parameters.into_iter().collect();
    parameters.sort();
    let parameters: Vec<String> = parameters
        .iter()
        .map(|(name, ty)| format!("{name}: {ty}"))
        .collect();

    format!("Procedure {{{}}}", parameters.join(", "))
}

/// The canonical text of the relation types whose headings have these attributes and types, and
/// any others: `Relation {a: A, b: B, ...}`, with the attributes in the order of their names, or
/// `Relation {...}` with none, for any relation type.
pub fn open_relation_type(attributes: impl IntoIterator<Item = (String, String)>) -> String {
    let mut attributes: Vec<(String, String)> = attributes.into_iter().collect();
    attributes.sort();
    let mut written: Vec<String> = attributes
        .iter()
        .map(|(name, ty)| format!("{name}: {ty}"))
        .collect();
    written.push("...".to_owned());

    format!("Relation {{{}}}", written.join(", "))
}

/// `[ statement; ... ]`, or `[ statement; ... value ]` for a function's body, which ends with
/// its result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub statements: Vec<Statement>,
    /// The expression after the last statement, with no `;` after it.
    pub value: Option<Expression>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Statement {
    Call(Call),
    Assignment(Assignment),
    Local(Local),
    Constant(Constant),
    If(IfStatement),
    Loop(Loop),
    /// `break;` or `break name;`, which leaves the innermost loop, or the loop of that name.
    Break(Jump),
    /// `continue;` or `continue name;`, which goes on to the test of the innermost loop, or
    /// of the loop of that name.
    Continue(Jump),
    Transaction(Transaction),
    /// `commit;`, which ends the innermost transaction around it at once, committing it, as
    /// reaching the end of its block does.
    Commit(Span),
}

/// `transaction [ ... ];`, which runs its block as a transaction, committed when the block
/// ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transaction {
    /// Where the `transaction` keyword is.
    pub keyword: Span,
    pub body: Block,
    pub span: Span,
}

/// A `break` or a `continue`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Jump {
    /// The name of the loop it leaves or continues, if it names one.
    pub label: Option<Name>,
    pub span: Span,
}

/// `while condition loop [ ... ];`, which tests its condition before each pass,
/// `loop [ ... ] while condition;`, which tests it after each, or `loop [ ... ];`, which has
/// none, so that only a `break` ends it. Any of them can be named, with `loop as name`, so that
/// `break` and `continue` in loops inside it can name it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Loop {
    pub label: Option<Name>,
    pub test: Test,
    pub body: Block,
    pub span: Span,
}

/// When a loop tests its condition, if it has one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Test {
    /// Before each pass, as `while condition loop [ ... ];` does.
    First(Expression),
    /// After each pass, as `loop [ ... ] while condition;` does.
    Last(Expression),
    /// Never, as `loop [ ... ];` doesn't.
    Never,
}

/// `if c then [ ... ] else if d then [ ... ] else [ ... ];`, where any number of `else if`
/// branches and the final `else` can be left out. The first branch whose condition holds runs,
/// or the `else` block if none does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IfStatement {
    /// Each condition and the block that runs when it is the first to hold: the `if`'s, then
    /// each `else if`'s.
    pub branches: Vec<(Expression, Block)>,
    pub otherwise: Option<Block>,
    pub span: Span,
}

/// `const name = value;` or `const name: Type = value;`: a constant, which is local, in scope
/// from the next statement on, or global, among the declarations. Without a type it has the
/// value's. It can't be declared again or changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constant {
    pub name: Name,
    pub ty: Option<TypeExpression>,
    /// Its keys, if its value is a relation.
    pub keys: Vec<Key>,
    pub value: Expression,
    pub span: Span,
}

/// `var name: Type;`, `var name: Type := value;`, or `var name = value;`: a local variable, in
/// scope from the next statement on. Without a value it has none until one is given, and
/// without a type it has its value's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Name,
    pub ty: Option<TypeExpression>,
    /// Its keys, if its values are relations.
    pub keys: Vec<Key>,
    pub value: Option<Expression>,
    pub span: Span,
}

/// `target := value;`, or one of Date's shorthands for an assignment of a relation, which the
/// parser writes as the assignment it stands for, as `insert names r;` is `names := names union
/// r;`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assignment {
    pub target: Name,
    pub value: Expression,
    /// The shorthand the assignment was written as, if it was.
    pub shorthand: Option<Shorthand>,
    pub span: Span,
}

/// How an assignment was written, where it was written as one of Date's shorthands for it, and
/// where the shorthand's keyword is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shorthand {
    pub kind: ShorthandKind,
    pub keyword: Span,
}

/// Date's shorthands for assignments of relations, each the assignment of what it gives to its
/// target, `T`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShorthandKind {
    /// `insert T r`: `T := T union r`.
    Insert,
    /// `d_insert T r`: `T := T d_union r`, an error where a tuple of `r` is in `T` already.
    DisjointInsert,
    /// `delete T x`, where `x` is a `where`, `matching`, or `not matching`: `T := T minus (T
    /// x)`; and `delete T`: `T := T minus T`.
    Delete,
    /// `i_delete T matching r`: as `delete`, and an error where a tuple of `r` matches none of
    /// `T`'s.
    IncludedDelete,
    /// `update T x replace {…}`: `T := (T minus (T x)) union (T x replace {…})`; and `update T
    /// replace {…}`: `T := T replace {…}`.
    Update,
}

impl ShorthandKind {
    /// The shorthand's keyword.
    pub fn keyword(self) -> &'static str {
        match self {
            ShorthandKind::Insert => "insert",
            ShorthandKind::DisjointInsert => "d_insert",
            ShorthandKind::Delete => "delete",
            ShorthandKind::IncludedDelete => "i_delete",
            ShorthandKind::Update => "update",
        }
    }
}

/// `name{arguments}`: a call of a function, as an expression, or after `call`, of a procedure,
/// as a statement, whose span includes the `call` and the `;`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    /// The name of the function or procedure it calls.
    pub name: Name,
    pub arguments: Vec<Argument>,
    pub span: Span,
}

/// `{a: 1, b}`: a tuple literal, on its own or one of a relation literal's, where `b` is short
/// for `b: b`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TupleLiteral {
    pub attributes: Vec<TupleAttribute>,
    pub span: Span,
}

/// One attribute of a tuple literal, and its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TupleAttribute {
    pub name: Name,
    pub value: Expression,
    pub span: Span,
}

/// One argument of a call.
///
/// `name` is absent in two cases that look the same: the shorthand `{port}`, which means
/// `{port: port}`, and the unnamed argument to a heading with a single attribute. Which one it
/// is depends on the heading being called, so it is settled later.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Argument {
    pub mode: Mode,
    pub name: Option<Name>,
    pub value: Expression,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expression {
    /// The Integer's decimal digits, without underscores, whichever base it is written in.
    Integer {
        digits: String,
        span: Span,
    },
    /// The text between the quotes, with escapes replaced by what they stand for.
    Text {
        value: String,
        span: Span,
    },
    /// A binary literal's bytes, in order. (`Binary` is a binary operator's.)
    BinaryLiteral {
        bytes: Vec<u8>,
        span: Span,
    },
    /// A number with an exponent, as written but without underscores, such as `1.5e3`.
    Approximate {
        digits: String,
        span: Span,
    },
    /// `true` or `false`.
    Boolean {
        value: bool,
        span: Span,
    },
    Name(Name),
    /// `name{arguments}`, a call of a function.
    Call(Call),
    /// `operand group {a, b} as name`: the relation `operand` with its attributes `attributes`
    /// gathered into a relation-valued attribute `name`.
    Group {
        operand: Box<Expression>,
        attributes: Vec<Name>,
        name: Name,
        span: Span,
    },
    /// `operand ungroup name`: the relation `operand` with its relation-valued attribute
    /// `attribute` spread out into its tuples' attributes.
    Ungroup {
        operand: Box<Expression>,
        attribute: Name,
        span: Span,
    },
    /// `operand wrap {a, b} as name`: the relation `operand` with its attributes `attributes`
    /// gathered into a tuple-valued attribute `name`.
    Wrap {
        operand: Box<Expression>,
        attributes: Vec<Name>,
        name: Name,
        span: Span,
    },
    /// `operand unwrap name`: the relation `operand` with its tuple-valued attribute `attribute`
    /// spread out into its tuples' attributes.
    Unwrap {
        operand: Box<Expression>,
        attribute: Name,
        span: Span,
    },
    /// `operand.attribute`: the value of the tuple `operand`'s attribute `attribute`.
    Extract {
        operand: Box<Expression>,
        attribute: Name,
        span: Span,
    },
    /// `element in relation`: whether the relation `relation` has the tuple `element`. `keyword`
    /// is where `in` is written.
    Membership {
        element: Box<Expression>,
        relation: Box<Expression>,
        keyword: Span,
        span: Span,
    },
    /// A shorthand's operand, `operand`, that can be a relation or a tuple, taken as the relation
    /// of it, `Relation{t}`, which `shorthand`, written at `span`, takes either of: the parser
    /// makes it, and a program can't write it.
    AsRelation {
        operand: Box<Expression>,
        shorthand: ShorthandKind,
        span: Span,
    },
    /// `image operand`: the image of the relation `operand` in the tuple in scope, where one is:
    /// its tuples that agree with that tuple on the attributes they share, without those
    /// attributes. `keyword` is where `image` is written.
    Image {
        operand: Box<Expression>,
        keyword: Span,
        span: Span,
    },
    /// `operand where condition`: the tuples of the relation `operand` for which `condition`,
    /// with the tuple's attributes in scope, is `true`. `keyword` is where `where` is written.
    Where {
        operand: Box<Expression>,
        condition: Box<Expression>,
        keyword: Span,
        span: Span,
    },
    /// `operand tclose`: ◄TCLOSE►, the transitive closure of `operand`, a relation with two
    /// attributes of the same type.
    Tclose {
        operand: Box<Expression>,
        span: Span,
    },
    /// `operand project {a, b as c}`: the relation `operand` with only the attributes named,
    /// each renamed if `as` gives it a name.
    Project {
        operand: Box<Expression>,
        attributes: Vec<Renaming>,
        span: Span,
    },
    /// `operand remove {a, b}`: the relation `operand` without the attributes named.
    Remove {
        operand: Box<Expression>,
        attributes: Vec<Name>,
        span: Span,
    },
    /// `operand rename {a as b}`: the relation `operand` with the attributes named renamed, all
    /// at once.
    Rename {
        operand: Box<Expression>,
        attributes: Vec<Renaming>,
        span: Span,
    },
    /// `operand extend {a := value}`: the relation `operand` with the attributes named added,
    /// each with the value computed from each tuple, all at once.
    Extend {
        operand: Box<Expression>,
        attributes: Vec<Computed>,
        span: Span,
    },
    /// `operand replace {a := value}`: the relation `operand` with the values of the attributes
    /// named replaced by those computed from each tuple, all at once.
    Replace {
        operand: Box<Expression>,
        attributes: Vec<Computed>,
        span: Span,
    },
    /// `left join right`, or `join{a, b, c}`: the operands combined as `operator` combines
    /// them, which is the same in any order. `keyword` is where the operator's keyword is.
    Combination {
        operator: Combiner,
        operands: Vec<Expression>,
        keyword: Span,
        span: Span,
    },
    /// `left matching right`, `not matching`, `minus`, or `i_minus`: the tuples of `left` that
    /// `operator` keeps, by how they match `right`'s. `keyword` is where the operator is
    /// written.
    Restriction {
        operator: Restrictor,
        left: Box<Expression>,
        right: Box<Expression>,
        keyword: Span,
        span: Span,
    },
    /// `and{a, b, c}`, `+{a, b, c}`, or `||[a, b, c]`: an associative operator applied to two
    /// or more operands at once. An operator that is commutative too takes them in braces, since
    /// neither their order nor their grouping matters, and one that isn't takes them in
    /// brackets, since their order does. `keyword` is where the operator is written.
    Nary {
        operator: BinaryOperator,
        operands: Vec<Expression>,
        keyword: Span,
        span: Span,
    },
    /// `{a: 1, b: "x"}`, the tuple with those attributes and values, whose heading is inferred
    /// from them.
    Tuple(TupleLiteral),
    /// `Relation{ {a: 1}, t, ... }`, the relation of the tuples written, each an expression,
    /// whose heading is inferred from them, or `Relation {a: Integer} { ... }`, with its heading
    /// given, as an empty one needs.
    Relation {
        heading: Option<Vec<AttributeType>>,
        tuples: Vec<Expression>,
        span: Span,
    },
    /// `+operand`, `-operand`, or `not operand`.
    Unary {
        operator: UnaryOperator,
        operand: Box<Expression>,
        span: Span,
    },
    /// `left operator right`.
    Binary {
        operator: BinaryOperator,
        left: Box<Expression>,
        right: Box<Expression>,
        span: Span,
    },
    /// `if condition then value else otherwise`.
    If {
        condition: Box<Expression>,
        then: Box<Expression>,
        otherwise: Box<Expression>,
        span: Span,
    },
}

/// How an [`Expression::Combination`] combines its operands: the joins by joining their tuples
/// on the attributes they share, and the unions by keeping the tuples of operands with the same
/// attributes. The operators differ in what they require of the operands' headings, and the
/// unions in which tuples they keep.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Combiner {
    /// The operands are connected by shared attributes.
    Join,
    /// The operands share no attributes.
    Times,
    /// The operands have the same attributes.
    Intersect,
    /// The two operands share at least one attribute, which the result doesn't keep.
    Compose,
    /// Every tuple of each operand.
    Union,
    /// Every tuple of each operand, where no two operands have a tuple in common, as they must
    /// not.
    DisjointUnion,
    /// The tuples that an odd number of the operands have, which for two is those that one has
    /// and the other doesn't.
    ExclusiveUnion,
}

impl Combiner {
    /// The keyword the operator is written with.
    pub fn keyword(self) -> &'static str {
        match self {
            Combiner::Join => "join",
            Combiner::Times => "times",
            Combiner::Intersect => "intersect",
            Combiner::Compose => "compose",
            Combiner::Union => "union",
            Combiner::DisjointUnion => "d_union",
            Combiner::ExclusiveUnion => "xunion",
        }
    }

    /// The operator written with `keyword`, if one is.
    pub fn written(keyword: &str) -> Option<Combiner> {
        [
            Combiner::Join,
            Combiner::Times,
            Combiner::Intersect,
            Combiner::Compose,
            Combiner::Union,
            Combiner::DisjointUnion,
            Combiner::ExclusiveUnion,
        ]
        .into_iter()
        .find(|combiner| combiner.keyword() == keyword)
    }

    /// Whether the operator also has a form in braces, of two or more operands, which it has
    /// when it is associative as well as commutative, so that neither the operands' grouping
    /// nor their order matters.
    pub fn has_braces(self) -> bool {
        self != Combiner::Compose
    }

    /// Whether the operator is one of the unions, which keep the tuples of operands with the
    /// same attributes, rather than a join.
    pub fn is_union(self) -> bool {
        matches!(
            self,
            Combiner::Union | Combiner::DisjointUnion | Combiner::ExclusiveUnion
        )
    }
}

/// How an [`Expression::Restriction`] keeps the tuples of its left operand: by whether each
/// matches a tuple of its right operand. Its result always has its left operand's heading.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Restrictor {
    /// The tuples that match a tuple of the right operand on the attributes the operands share,
    /// which are at least one.
    Matching,
    /// The tuples that match none.
    NotMatching,
    /// The tuples that aren't in the right operand, which has the same attributes.
    Minus,
    /// The same, where every tuple of the right operand is in the left one, as it must be.
    IncludedMinus,
}

impl Restrictor {
    /// The keyword, or keywords, the operator is written with.
    pub fn keyword(self) -> &'static str {
        match self {
            Restrictor::Matching => "matching",
            Restrictor::NotMatching => "not matching",
            Restrictor::Minus => "minus",
            Restrictor::IncludedMinus => "i_minus",
        }
    }
}

/// The types of the lists of operands an operator takes, and what its result on one is. A
/// list has no order, so neither may the result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListForm {
    /// It takes no list.
    Never,
    /// It takes a list of any type it takes, a program's own included, since its laws make it
    /// associative: the result is the operator applied to the operands in turn, which any
    /// other grouping gives too.
    Folded,
    /// It takes a list of these of the prelude's types only, and the result is the exact one,
    /// rounded once to their type: the exact sum for `+`, and the exact product for `*`. On
    /// Integers, which aren't rounded, that is the operator applied in turn, but on
    /// Approximates, which are rounded at each step, it can differ.
    Exact(&'static [&'static str]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOperator {
    Plus,
    Minus,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Modulo,
    Quotient,
    Concatenate,
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    And,
    Or,
    Xor,
    Implies,
}

impl UnaryOperator {
    pub const ALL: [UnaryOperator; 3] = [
        UnaryOperator::Plus,
        UnaryOperator::Minus,
        UnaryOperator::Not,
    ];

    /// The operator as it is written.
    pub fn symbol(self) -> &'static str {
        match self {
            UnaryOperator::Plus => "+",
            UnaryOperator::Minus => "-",
            UnaryOperator::Not => "not",
        }
    }

    /// The function the operator calls, as the language's table of symbols gives it, with its
    /// operand as the parameter `operand`. `not` calls none: it is the language's own operator
    /// on relations, which no single function heading could declare.
    pub fn function(self) -> Option<&'static str> {
        match self {
            UnaryOperator::Plus => Some("identity"),
            UnaryOperator::Minus => Some("negate"),
            UnaryOperator::Not => None,
        }
    }
}

impl BinaryOperator {
    pub const ALL: [BinaryOperator; 17] = [
        BinaryOperator::Add,
        BinaryOperator::Subtract,
        BinaryOperator::Multiply,
        BinaryOperator::Divide,
        BinaryOperator::Modulo,
        BinaryOperator::Quotient,
        BinaryOperator::Concatenate,
        BinaryOperator::Equal,
        BinaryOperator::NotEqual,
        BinaryOperator::Less,
        BinaryOperator::LessOrEqual,
        BinaryOperator::Greater,
        BinaryOperator::GreaterOrEqual,
        BinaryOperator::And,
        BinaryOperator::Or,
        BinaryOperator::Xor,
        BinaryOperator::Implies,
    ];

    /// The operator as it is written.
    pub fn symbol(self) -> &'static str {
        match self {
            BinaryOperator::Add => "+",
            BinaryOperator::Subtract => "-",
            BinaryOperator::Multiply => "*",
            BinaryOperator::Divide => "div",
            BinaryOperator::Modulo => "mod",
            BinaryOperator::Quotient => "/",
            BinaryOperator::Concatenate => "||",
            BinaryOperator::Equal => "=",
            BinaryOperator::NotEqual => "<>",
            BinaryOperator::Less => "<",
            BinaryOperator::LessOrEqual => "<=",
            BinaryOperator::Greater => ">",
            BinaryOperator::GreaterOrEqual => ">=",
            BinaryOperator::And => "and",
            BinaryOperator::Or => "or",
            BinaryOperator::Xor => "xor",
            BinaryOperator::Implies => "implies",
        }
    }

    /// The function the operator calls, as the language's table of symbols gives it, with its
    /// operands as the parameters `left` and `right`. The names keep clear of the relational
    /// operators, which is why `*` isn't `times` and `-` isn't `minus`. `and`, `or`, `xor`,
    /// and `implies` call none: they are the language's own operators on relations, which no
    /// single function heading could declare.
    pub fn function(self) -> Option<&'static str> {
        match self {
            BinaryOperator::Add => Some("add"),
            BinaryOperator::Subtract => Some("subtract"),
            BinaryOperator::Multiply => Some("multiply"),
            BinaryOperator::Divide => Some("divide"),
            BinaryOperator::Modulo => Some("modulo"),
            BinaryOperator::Quotient => Some("quotient"),
            BinaryOperator::Concatenate => Some("concatenate"),
            BinaryOperator::Equal => Some("equal"),
            BinaryOperator::NotEqual => Some("not_equal"),
            BinaryOperator::Less => Some("less"),
            BinaryOperator::LessOrEqual => Some("less_or_equal"),
            BinaryOperator::Greater => Some("greater"),
            BinaryOperator::GreaterOrEqual => Some("greater_or_equal"),
            BinaryOperator::And
            | BinaryOperator::Or
            | BinaryOperator::Xor
            | BinaryOperator::Implies => None,
        }
    }

    /// The lists of operands the operator takes.
    pub fn list_form(self) -> ListForm {
        match self {
            BinaryOperator::And
            | BinaryOperator::Or
            | BinaryOperator::Xor
            | BinaryOperator::Concatenate => ListForm::Folded,
            BinaryOperator::Add | BinaryOperator::Multiply => {
                ListForm::Exact(&["Integer", "Approximate"])
            }
            _ => ListForm::Never,
        }
    }

    /// Whether the operator's laws make it commutative: swapping its operands changes neither
    /// its result nor whether it has one, once both are evaluated.
    pub fn commutative(self) -> bool {
        matches!(
            self,
            BinaryOperator::Add
                | BinaryOperator::Multiply
                | BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::And
                | BinaryOperator::Or
                | BinaryOperator::Xor
        )
    }
}

impl Expression {
    pub fn span(&self) -> Span {
        match self {
            Expression::Integer { span, .. }
            | Expression::Text { span, .. }
            | Expression::BinaryLiteral { span, .. }
            | Expression::Approximate { span, .. }
            | Expression::Boolean { span, .. }
            | Expression::Unary { span, .. }
            | Expression::Binary { span, .. }
            | Expression::If { span, .. }
            | Expression::Call(Call { span, .. })
            | Expression::Tuple(TupleLiteral { span, .. })
            | Expression::Relation { span, .. }
            | Expression::Group { span, .. }
            | Expression::Ungroup { span, .. }
            | Expression::Wrap { span, .. }
            | Expression::Unwrap { span, .. }
            | Expression::Extract { span, .. }
            | Expression::Membership { span, .. }
            | Expression::Tclose { span, .. }
            | Expression::Where { span, .. }
            | Expression::Image { span, .. }
            | Expression::AsRelation { span, .. }
            | Expression::Project { span, .. }
            | Expression::Remove { span, .. }
            | Expression::Rename { span, .. }
            | Expression::Extend { span, .. }
            | Expression::Replace { span, .. }
            | Expression::Combination { span, .. }
            | Expression::Nary { span, .. }
            | Expression::Restriction { span, .. } => span.clone(),
            Expression::Name(name) => name.span.clone(),
        }
    }
}
