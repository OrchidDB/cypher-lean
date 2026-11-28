//! Rust Cypher AST → the Lean `Cypher.Syntax` wire format.
//!
//! OrchidDB's parser encodes some openCypher constructs as internal function
//! calls (`xor`, `mod`, `pow`, `cypher_in`, `cypher_subscript`, `cypher_slice`,
//! `regex_match`). This emitter turns them back into the dedicated Lean
//! constructors, so their meaning comes from the Lean specification and not
//! from the parser's encoding.
//!
//! Trusted: the ANTLR grammar and the parse-tree lowering that builds the Rust
//! AST. Known desugarings it performs before this point: chained comparisons
//! become `AND` (with the shared operand duplicated), slice bounds default to
//! `0` and `i64::MAX`, hex/octal integers become decimal.

use orchiddb::ir::plan::Direction as PlanDirection;
use orchiddb::language::cypher::ast::*;
use serde_json::{Value, json};

type R = Result<Value, String>;

fn opt(e: &Option<Box<Expr>>) -> R {
    e.as_ref().map_or(Ok(Value::Null), |e| expr(e))
}

fn opt_unboxed(e: &Option<Expr>) -> R {
    e.as_ref().map_or(Ok(Value::Null), expr)
}

fn exprs(es: &[Expr]) -> Result<Vec<Value>, String> {
    es.iter().map(expr).collect()
}

fn literal(l: &Literal) -> R {
    Ok(match l {
        Literal::Null => json!({"k": "null"}),
        Literal::Bool(b) => json!({"k": "bool", "v": b}),
        Literal::Integer(s) => json!({"k": "int", "v": s}),
        // Exact: the IEEE bit pattern.
        Literal::Float(f) => json!({"k": "float", "bits": f.to_bits().to_string()}),
        Literal::String(s) => json!({"k": "string", "v": s}),
        Literal::Scalar(_) => return Err("typed scalar literals are an extension".into()),
    })
}

fn cmp_op(op: BinaryOp) -> Option<&'static str> {
    Some(match op {
        BinaryOp::Eq => "eq",
        BinaryOp::Neq => "ne",
        BinaryOp::Lt => "lt",
        BinaryOp::Lte => "le",
        BinaryOp::Gt => "gt",
        BinaryOp::Gte => "ge",
        _ => return None,
    })
}

fn binary(k: &str, a: &Expr, b: &Expr) -> R {
    Ok(json!({"k": k, "a": expr(a)?, "b": expr(b)?}))
}

fn arith(op: &str, a: &Expr, b: &Expr) -> R {
    Ok(json!({"k": "arith", "op": op, "a": expr(a)?, "b": expr(b)?}))
}

pub fn expr(e: &Expr) -> R {
    Ok(match e {
        Expr::Star => return Err("`*` is not an expression".into()),
        Expr::Variable(v) => json!({"k": "var", "name": v}),
        Expr::Property { target, key } => json!({"k": "prop", "target": expr(target)?, "key": key}),
        Expr::LabelPredicate { target, labels } => {
            json!({"k": "labels", "target": expr(target)?, "labels": labels})
        }
        Expr::Parameter(p) => json!({"k": "param", "name": p}),
        Expr::Literal(l) => json!({"k": "lit", "v": literal(l)?}),
        Expr::List(xs) => json!({"k": "list", "items": exprs(xs)?}),
        Expr::Map(es) => json!({"k": "map", "entries": es.iter()
            .map(|(k, v)| Ok(json!([k, expr(v)?]))).collect::<Result<Vec<_>, String>>()?}),
        Expr::Unary { op: UnaryOp::Not, expr: x } => json!({"k": "not", "e": expr(x)?}),
        Expr::Unary { op: UnaryOp::Neg, expr: x } => match x.as_ref() {
            // `-9223372036854775808` is a literal, not the negation of an overflowing one.
            Expr::Literal(Literal::Integer(s)) if !s.starts_with('-') => {
                json!({"k": "lit", "v": {"k": "int", "v": format!("-{s}")}})
            }
            _ => json!({"k": "neg", "e": expr(x)?}),
        },
        Expr::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => binary("and", lhs, rhs)?,
            BinaryOp::Or => binary("or", lhs, rhs)?,
            BinaryOp::Add => arith("add", lhs, rhs)?,
            BinaryOp::Sub => arith("sub", lhs, rhs)?,
            BinaryOp::Mul => arith("mul", lhs, rhs)?,
            BinaryOp::Div => arith("div", lhs, rhs)?,
            other => json!({"k": "cmp", "first": expr(lhs)?,
                "rest": [[cmp_op(*other).unwrap(), expr(rhs)?]]}),
        },
        Expr::IsNull(x) => json!({"k": "isNull", "e": expr(x)?}),
        Expr::IsNotNull(x) => json!({"k": "isNotNull", "e": expr(x)?}),
        Expr::StringPredicate { op, target, pattern } => json!({"k": "str",
            "op": match op {
                StringPredicateOp::StartsWith => "startsWith",
                StringPredicateOp::EndsWith => "endsWith",
                StringPredicateOp::Contains => "contains",
                StringPredicateOp::Regex => "regex",
            },
            "a": expr(target)?, "b": expr(pattern)?}),
        Expr::Function { name, distinct, args } => function(name, *distinct, args)?,
        Expr::Case { case, arms, otherwise } => {
            let arms = arms.iter().map(|(a, b)| Ok(json!([expr(a)?, expr(b)?])))
                .collect::<Result<Vec<_>, String>>()?;
            match case {
                Some(s) => json!({"k": "caseSimple", "scrutinee": expr(s)?, "arms": arms, "else": opt(otherwise)?}),
                None => json!({"k": "caseGeneric", "arms": arms, "else": opt(otherwise)?}),
            }
        }
        Expr::Exists(sub) => {
            let body = match &sub.query {
                Some(q) => json!({"query": query(q)?}),
                None => json!({"pattern": parts(&sub.patterns)?, "pred": opt(&sub.predicate)?}),
            };
            json!({"k": "exists", "body": body})
        }
        Expr::PatternPredicate(ps) => match ps.as_slice() {
            [p] if p.variable.is_none() => json!({"k": "patternPred", "pattern": element(&p.element)?}),
            _ => json!({"k": "exists", "body": {"pattern": parts(ps)?, "pred": null}}),
        },
        Expr::ListComprehension { variable, collection, predicate, map } => json!({"k": "listComp",
            "v": variable, "coll": expr(collection)?, "pred": opt(predicate)?, "proj": expr(map)?}),
        Expr::ListReduce { accumulator, variable, collection, map } => {
            // Kuzu `list_reduce`: the first element is the initial accumulator.
            let coll = expr(collection)?;
            json!({"k": "reduce", "acc": accumulator, "v": variable,
                "init": {"k": "fn", "name": "head", "distinct": false, "args": [coll.clone()]},
                "coll": {"k": "fn", "name": "tail", "distinct": false, "args": [coll]},
                "step": expr(map)?})
        }
        Expr::ListTransform { variable, collection, map } => json!({"k": "listComp",
            "v": variable, "coll": expr(collection)?, "pred": null, "proj": expr(map)?}),
        Expr::ListFilter { variable, collection, predicate } => json!({"k": "listComp",
            "v": variable, "coll": expr(collection)?, "pred": expr(predicate)?, "proj": null}),
        Expr::PatternComprehension { variable, pattern, predicate, map } => {
            if pattern.variable.is_some() {
                return Err("path variable inside a pattern comprehension's pattern".into());
            }
            json!({"k": "patternComp", "pathVar": variable, "pattern": element(&pattern.element)?,
                "pred": opt(predicate)?, "proj": expr(map)?})
        }
        Expr::Quantifier { kind, variable, collection, predicate } => json!({"k": "quant",
            "q": match kind {
                QuantifierKind::All => "all",
                QuantifierKind::Any => "any",
                QuantifierKind::None => "none",
                QuantifierKind::Single => "single",
            },
            "v": variable, "coll": expr(collection)?, "pred": expr(predicate)?}),
        Expr::CountStar => json!({"k": "countStar"}),
    })
}

fn function(name: &str, distinct: bool, args: &[Expr]) -> R {
    Ok(match (name, args) {
        ("xor", [a, b]) => binary("xor", a, b)?,
        ("mod", [a, b]) => arith("mod", a, b)?,
        ("pow", [a, b]) => arith("pow", a, b)?,
        ("cypher_in", [a, b]) => binary("in", a, b)?,
        ("regex_match", [a, b]) => json!({"k": "str", "op": "regex", "a": expr(a)?, "b": expr(b)?}),
        ("cypher_subscript", [t, i]) => json!({"k": "index", "target": expr(t)?, "idx": expr(i)?}),
        ("cypher_slice", [t, lo, hi]) => json!({"k": "slice", "target": expr(t)?,
            "lo": expr(lo)?, "hi": expr(hi)?}),
        _ => json!({"k": "fn", "name": name, "distinct": distinct, "args": exprs(args)?}),
    })
}

fn node(n: &NodePattern) -> R {
    Ok(json!({"var": n.variable, "labels": n.labels, "props": opt_unboxed(&n.properties)?}))
}

fn rel(r: &RelationshipPattern) -> R {
    if r.recursive.is_some() {
        return Err("recursive relationship patterns are an extension".into());
    }
    let range = if r.range.explicit {
        json!({"min": r.range.min, "max": r.range.max})
    } else {
        Value::Null
    };
    let dir = match r.direction {
        PlanDirection::Out => "right",
        PlanDirection::In => "left",
        PlanDirection::Both => "both",
    };
    Ok(json!({"var": r.variable, "types": r.types, "range": range, "dir": dir,
        "props": opt_unboxed(&r.properties)?}))
}

fn element(e: &PatternElement) -> R {
    let chain = e.chains.iter().map(|c| Ok(json!([rel(&c.relationship)?, node(&c.node)?])))
        .collect::<Result<Vec<_>, String>>()?;
    Ok(json!({"start": node(&e.start)?, "chain": chain}))
}

fn parts(ps: &[PatternPart]) -> Result<Vec<Value>, String> {
    ps.iter().map(|p| Ok(json!({"pathVar": p.variable, "elem": element(&p.element)?}))).collect()
}

fn projection(p: &ProjectionBody) -> R {
    let items = p.items.iter().map(|i| {
        let name = i.alias.clone().ok_or("projection item without a name")?;
        Ok(json!({"e": expr(&i.expr)?, "name": name, "explicit": i.explicit_alias}))
    }).collect::<Result<Vec<_>, String>>()?;
    let order = p.order_by.iter().map(|s| Ok(json!([expr(&s.expr)?,
        match s.direction { SortDirection::Asc => "asc", SortDirection::Desc => "desc" }])))
        .collect::<Result<Vec<_>, String>>()?;
    Ok(json!({"distinct": p.distinct, "star": p.include_existing, "items": items, "order": order,
        "skip": opt_unboxed(&p.skip)?, "limit": opt_unboxed(&p.limit)?}))
}

fn clause(c: &Clause) -> R {
    Ok(match c {
        Clause::Match(m) => json!({"k": "match", "optional": m.optional,
            "pattern": parts(&m.patterns)?, "pred": opt_unboxed(&m.predicate)?}),
        Clause::Unwind(u) => json!({"k": "unwind", "e": expr(&u.expr)?, "v": u.alias}),
        Clause::Call(call) => {
            let args = if call.implicit_arguments { Value::Null } else { Value::Array(exprs(&call.args)?) };
            let yields = if call.yield_all || call.yields.is_empty() { Value::Null } else {
                Value::Array(call.yields.iter().map(|y| json!([y.field, y.alias])).collect())
            };
            json!({"k": "call", "proc": call.name, "args": args, "yields": yields,
                "pred": opt_unboxed(&call.predicate)?})
        }
        Clause::With(w) => json!({"k": "with", "proj": projection(&w.projection)?,
            "pred": opt_unboxed(&w.predicate)?}),
        Clause::Return(r) => json!({"k": "return", "proj": projection(&r.projection)?}),
        Clause::Create(c) => json!({"k": "create", "pattern": parts(&c.patterns)?}),
        Clause::Subquery(_) => return Err("CALL { … } subqueries are not openCypher 9".into()),
        Clause::Merge(_) | Clause::Set(_) | Clause::Delete(_) => {
            return Err("updating clauses are not part of the read-only specification".into());
        }
    })
}

pub fn query(q: &Query) -> R {
    let first = q.clauses.iter().map(clause).collect::<Result<Vec<_>, String>>()?;
    let rest = q.unions.iter().map(|u| {
        if !u.query.unions.is_empty() {
            return Err("nested UNION".to_string());
        }
        let cs = u.query.clauses.iter().map(clause).collect::<Result<Vec<_>, String>>()?;
        Ok(json!([u.all, cs]))
    }).collect::<Result<Vec<_>, String>>()?;
    Ok(json!({"first": first, "rest": rest}))
}

/// Parse Cypher text with OrchidDB's parser and emit the Lean AST.
pub fn parse(text: &str) -> R {
    let q = orchiddb::language::cypher::parse_query(text).map_err(|e| e.to_string())?;
    query(&q)
}
