// SPDX-License-Identifier: BSD-2-Clause

//! Syntax tree and source spans for the restricted Python subset.

use crate::lang::Span;

#[derive(Clone, Debug)]
pub(crate) struct Module {
    pub(crate) items: Vec<Item>,
}

#[derive(Clone, Debug)]
pub(crate) enum Item {
    Import,
    FromImport {
        module: Vec<String>,
        names: Vec<(String, String)>,
    },
    StructDef(StructDef),
    TypeUnion(TypeUnionDef),
    FnDef(FnDef),
    IgnoreAssign,
}

#[derive(Clone, Debug)]
pub(crate) struct StructDef {
    pub(crate) decorators: Vec<Decorator>,
    pub(crate) name: String,
    pub(crate) type_params: Vec<String>,
    pub(crate) bases: Vec<Expr>,
    pub(crate) fields: Vec<(String, Expr)>,
    pub(crate) invalid_member: Option<(Span, String)>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct UnionVariant {
    pub(crate) name: String,
    pub(crate) fields: Vec<(Option<String>, Expr)>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct TypeUnionDef {
    pub(crate) name: String,
    pub(crate) type_params: Vec<String>,
    pub(crate) variants: Vec<UnionVariant>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct Decorator {
    pub(crate) path: Vec<String>,
    pub(crate) args: Vec<CallArg>,
}

#[derive(Clone, Debug)]
pub(crate) struct Param {
    pub(crate) name: String,
    pub(crate) ty: Expr,
}

#[derive(Clone, Debug)]
pub(crate) struct FnDef {
    pub(crate) decorators: Vec<Decorator>,
    pub(crate) name: String,
    pub(crate) level_params: Vec<String>,
    pub(crate) params: Vec<Param>,
    pub(crate) ret_ty: Option<Expr>,
    pub(crate) body: Vec<Stmt>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct MatchArm {
    pub(crate) ctor_path: Vec<String>,
    pub(crate) binders: Vec<String>,
    pub(crate) is_wildcard: bool,
    pub(crate) body: Vec<Stmt>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) enum Stmt {
    Obtain {
        witness: String,
        hyp: String,
        value: Expr,
        span: Span,
    },
    Assign {
        target: String,
        ty: Option<Expr>,
        value: Expr,
    },
    Assert {
        test: Expr,
        proof: Option<Expr>,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    With {
        items: Vec<Expr>,
        body: Vec<Stmt>,
        span: Span,
    },
    Match {
        subject: Expr,
        arms: Vec<MatchArm>,
        span: Span,
    },
    Expr {
        expr: Expr,
    },
    Ellipsis,
    Pass,
}

#[derive(Clone, Debug)]
pub(crate) enum CallArg {
    Pos(Expr),
    Kw { name: String, value: Expr },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnaryOp {
    Pos,
    Neg,
    Not,
    BitNot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    FloorDiv,
    Mod,
}

#[derive(Clone, Debug)]
pub(crate) enum Expr {
    Ident(String, Span),
    IntLit(String, Span),
    StrLit(String, Span),
    BoolLit(bool, Span),
    NoneLit(Span),
    Ellipsis(Span),
    List(Vec<Expr>, Span),
    #[allow(dead_code, reason = "parsed tuple syntax is lowered in a later stage")]
    Tuple(Vec<Expr>, Span),
    #[allow(
        dead_code,
        reason = "parsed generator syntax is lowered in a later stage"
    )]
    GenComp {
        body: Box<Expr>,
        var: String,
        domain: Box<Expr>,
        guard: Option<Box<Expr>>,
        span: Span,
    },
    #[allow(
        clippy::enum_variant_names,
        reason = "IfExpr names the parsed expression form"
    )]
    IfExpr {
        cond: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Box<Expr>,
        span: Span,
    },
    Attr {
        base: Box<Expr>,
        attr: String,
        span: Span,
    },
    Subscript {
        base: Box<Expr>,
        indices: Vec<Expr>,
        span: Span,
    },
    Call {
        func: Box<Expr>,
        args: Vec<CallArg>,
        span: Span,
    },
    Lambda {
        params: Vec<String>,
        body: Box<Expr>,
        span: Span,
    },
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
        span: Span,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
}

impl Expr {
    pub(crate) fn span(&self) -> Span {
        match self {
            Self::Ident(_, s)
            | Self::IntLit(_, s)
            | Self::StrLit(_, s)
            | Self::BoolLit(_, s)
            | Self::NoneLit(s)
            | Self::Ellipsis(s)
            | Self::List(_, s)
            | Self::Tuple(_, s)
            | Self::IfExpr { span: s, .. }
            | Self::GenComp { span: s, .. }
            | Self::Attr { span: s, .. }
            | Self::Subscript { span: s, .. }
            | Self::Call { span: s, .. }
            | Self::Lambda { span: s, .. }
            | Self::Unary { span: s, .. }
            | Self::Binary { span: s, .. } => *s,
        }
    }
}
