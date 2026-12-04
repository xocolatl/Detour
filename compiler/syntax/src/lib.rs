//! The start of Detour's front end: splitting source text into tokens, parsing them into a
//! syntax tree, and classifying them for syntax highlighting.

pub mod ast;
pub mod highlight;
pub mod lexer;
pub mod parser;
