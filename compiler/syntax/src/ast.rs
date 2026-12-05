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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Type(TypeDeclaration),
    Operator(Operator),
    Program(Program),
}

/// `type Name;`: a type with no definition, which is built in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDeclaration {
    pub name: Name,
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
    pub result: Option<Name>,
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
    pub parameters: Vec<Parameter>,
    pub body: Option<Block>,
    pub span: Span,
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
    pub ty: Name,
    pub span: Span,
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
}

/// A `break` or a `continue`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Jump {
    /// The name of the loop it leaves or continues, if it names one.
    pub label: Option<Name>,
    pub span: Span,
}

/// `while condition loop [ ... ];`, which tests its condition before each pass, or
/// `loop [ ... ] while condition;`, which tests it after each. Either can be named, with
/// `loop as name`, so that `break` and `continue` in loops inside it can name it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Loop {
    pub label: Option<Name>,
    pub condition: Expression,
    pub body: Block,
    /// Whether the condition is tested before each pass rather than after.
    pub tests_first: bool,
    pub span: Span,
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

/// `const name = value;`: a local constant, in scope from the next statement on, with the
/// value's type. It can't be declared again or changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constant {
    pub name: Name,
    pub value: Expression,
    pub span: Span,
}

/// `var name: Type;`, `var name: Type := value;`, or `var name := value;`: a local variable, in
/// scope from the next statement on. Without a value it has none until one is given, and
/// without a type it has its value's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Name,
    pub ty: Option<Name>,
    pub value: Option<Expression>,
    pub span: Span,
}

/// `target := value;`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assignment {
    pub target: Name,
    pub value: Expression,
    pub span: Span,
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
    /// The digits as written. Their range isn't checked until the type of Integer is settled.
    Integer {
        digits: String,
        span: Span,
    },
    /// The text between the quotes, with escapes replaced by what they stand for.
    Text {
        value: String,
        span: Span,
    },
    /// A number with an exponent, as written, such as `1.5e3`.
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
    pub const ALL: [BinaryOperator; 16] = [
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
            BinaryOperator::Implies => "implies",
        }
    }

    /// The function the operator calls, as the language's table of symbols gives it, with its
    /// operands as the parameters `left` and `right`. The names keep clear of the relational
    /// operators, which is why `*` isn't `times` and `-` isn't `minus`. `and`, `or`, and
    /// `implies` call none: they are the language's own operators on relations, which no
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
            BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies => None,
        }
    }
}

impl Expression {
    pub fn span(&self) -> Span {
        match self {
            Expression::Integer { span, .. }
            | Expression::Text { span, .. }
            | Expression::Approximate { span, .. }
            | Expression::Boolean { span, .. }
            | Expression::Unary { span, .. }
            | Expression::Binary { span, .. }
            | Expression::If { span, .. }
            | Expression::Call(Call { span, .. }) => span.clone(),
            Expression::Name(name) => name.span.clone(),
        }
    }
}
