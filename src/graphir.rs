//! Field-for-field JSON encoding of OrchidDB Graph IR for the Lean mirror in
//! `CypherLean/GraphIR.lean`.
//!
//! This module makes no planning decisions. It copies every field that the
//! Lean mirror declares and rejects, by name, any variant the mirror does not
//! declare. Whether a mirrored value is inside the supported fragment is
//! decided by the Lean lowerer.

use orchiddb::ir::expr::{AggCall, AggKind, BinaryOp, IrExpr, Lit, StringOp};
use orchiddb::ir::plan::{
    ApplyKind, Direction, DistinctBulk, DistinctMode, GraphPlan, LabelExpr, Length, Node,
    NullsOrder, PathMaterialization, PathUpdate, ProjectErrorPolicy, ProjectMode, QuantifierKind,
    SortDir, SortKey, TargetMode, UnionAlign,
};
use orchiddb::ir::policy::{
    GraphPlanPolicy, Language, MatchMode, Multiplicity, OptionalMissing, PathMode, PropertyMissing,
    ResultForm,
};
use serde_json::{Value, json};

type Result<T> = std::result::Result<T, String>;

fn outside(kind: &str, variant: &str) -> String {
    format!("{kind} {variant} is not in the Lean Graph IR mirror")
}

/// A constructor with named fields, as Lean's derived `ToJson` writes it.
fn ctor(name: &str, fields: Value) -> Value {
    json!({ name: fields })
}

pub fn plan(plan: &GraphPlan) -> Result<Value> {
    Ok(json!({ "policy": policy(&plan.policy)?, "root": node(&plan.root)? }))
}

fn policy(p: &GraphPlanPolicy) -> Result<Value> {
    Ok(json!({
        "language": match p.language {
            Language::Cypher => "cypher",
            Language::Gql => "gql",
            Language::Sparql => "sparql",
            Language::Gremlin => "gremlin",
        },
        "resultForm": result_form(p.result_form),
        "multiplicity": match p.multiplicity {
            Multiplicity::Bag => "bag",
            Multiplicity::BulkAwareBag => "bulkAwareBag",
            Multiplicity::Set => "set",
        },
        "propertyMissing": property_missing(p.property_missing),
        "optionalMissing": optional_missing(p.optional_missing),
    }))
}

fn result_form(r: ResultForm) -> &'static str {
    match r {
        ResultForm::RowSet => "rowSet",
        ResultForm::TraverserStream => "traverserStream",
        ResultForm::RdfGraph => "rdfGraph",
        ResultForm::Boolean => "boolean",
    }
}

fn property_missing(p: PropertyMissing) -> &'static str {
    match p {
        PropertyMissing::NullOnMissing => "nullOnMissing",
        PropertyMissing::DropUnproductive => "dropUnproductive",
        PropertyMissing::Unbound => "unbound",
        PropertyMissing::Error => "error",
        PropertyMissing::ProviderDefined => "providerDefined",
    }
}

fn optional_missing(o: OptionalMissing) -> &'static str {
    match o {
        OptionalMissing::Null => "null",
        OptionalMissing::Unbound => "unbound",
    }
}

fn labels(l: &LabelExpr) -> Value {
    match l {
        LabelExpr::Any => json!("any"),
        LabelExpr::AnyOf(ls) => ctor("anyOf", json!({ "labels": ls })),
        LabelExpr::AllOf(ls) => ctor("allOf", json!({ "labels": ls })),
        LabelExpr::Not(inner) => ctor("not", json!({ "inner": labels(inner) })),
    }
}

fn length(l: &Length) -> Value {
    json!({ "min": l.min, "max": l.max })
}

fn node(n: &Node) -> Result<Value> {
    Ok(match n {
        Node::GraphReturn { fields, result_form: form, input } => ctor(
            "graphReturn",
            json!({ "fields": fields, "resultForm": result_form(*form), "input": node(input)? }),
        ),
        Node::GraphNodeScan { graph, binding, labels: ls } => ctor(
            "graphNodeScan",
            json!({ "graph": graph, "binding": binding, "labels": labels(ls) }),
        ),
        Node::GraphOneRow => json!("graphOneRow"),
        Node::GraphCorrelate { bindings } => ctor("graphCorrelate", json!({ "bindings": bindings })),
        Node::GraphExpand {
            graph,
            source,
            target,
            target_mode,
            target_labels,
            rel_binding,
            rel_types,
            dir,
            length: len,
            history,
            path,
            path_mode,
            match_mode,
            path_materialization,
            path_update,
            input,
        } => ctor(
            "graphExpand",
            json!({
                "spec": {
                    "graph": graph,
                    "source": source,
                    "target": target,
                    "targetMode": match target_mode {
                        TargetMode::BindNew => "bindNew",
                        TargetMode::ReplaceCurrent => "replaceCurrent",
                        TargetMode::ReplaceCurrentAndBindLabel => "replaceCurrentAndBindLabel",
                        TargetMode::Existing => "existing",
                        TargetMode::BindNewOrReplaceCurrent => "bindNewOrReplaceCurrent",
                    },
                    "targetLabels": labels(target_labels),
                    "relBinding": rel_binding,
                    "relTypes": labels(rel_types),
                    "dir": match dir {
                        Direction::Out => "out",
                        Direction::In => "inbound",
                        Direction::Both => "both",
                    },
                    "length": length(len),
                    "history": history,
                    "path": path,
                    "pathMode": match path_mode {
                        PathMode::None => "none",
                        PathMode::Walk => "walk",
                        PathMode::Trail => "trail",
                        PathMode::Simple => "simple",
                        PathMode::Acyclic => "acyclic",
                        PathMode::TraverserHistory => "traverserHistory",
                    },
                    "matchMode": match match_mode {
                        MatchMode::None => "none",
                        MatchMode::DifferentRelationships => "differentRelationships",
                        MatchMode::RepeatableElements => "repeatableElements",
                        MatchMode::ProviderDefined => "providerDefined",
                    },
                    "pathMaterialization": match path_materialization {
                        PathMaterialization::None => "none",
                        PathMaterialization::EndpointsOnly => "endpointsOnly",
                        PathMaterialization::NodesAndRelationships => "nodesAndRelationships",
                        PathMaterialization::VisitedEdgesAndVertices => "visitedEdgesAndVertices",
                        PathMaterialization::VerticesOnly => "verticesOnly",
                    },
                    "pathUpdate": match path_update {
                        PathUpdate::None => "none",
                        PathUpdate::AppendTargetVertex => "appendTargetVertex",
                        PathUpdate::AppendEdgeAndTargetVertex => "appendEdgeAndTargetVertex",
                    },
                },
                "input": node(input)?,
            }),
        ),
        Node::GraphFilter { condition, input } => ctor(
            "graphFilter",
            json!({ "condition": expr(condition)?, "input": node(input)? }),
        ),
        Node::GraphProject { mode, items, error_policy, input } => ctor(
            "graphProject",
            json!({
                "mode": match mode {
                    ProjectMode::PreserveVisible => "preserveVisible",
                    ProjectMode::ReplaceScope => "replaceScope",
                    ProjectMode::ReplaceCurrent => "replaceCurrent",
                },
                "items": items
                    .iter()
                    .map(|i| Ok(json!({ "alias": i.alias, "expr": expr(&i.expr)? })))
                    .collect::<Result<Vec<_>>>()?,
                "errorPolicy": match error_policy {
                    ProjectErrorPolicy::PropagateError => "propagateError",
                    ProjectErrorPolicy::UnboundOnExpressionError => "unboundOnExpressionError",
                },
                "input": node(input)?,
            }),
        ),
        Node::GraphApply { kind, correlation, outputs, optional_missing: om, left, right } => ctor(
            "graphApply",
            json!({
                "kind": match kind {
                    ApplyKind::Inner => "inner",
                    ApplyKind::Optional => "optional",
                    ApplyKind::Semi => "semi",
                    ApplyKind::Anti => "anti",
                    ApplyKind::Scalar => "scalar",
                },
                "correlation": correlation,
                "outputs": outputs,
                "optionalMissing": optional_missing(*om),
                "left": node(left)?,
                "right": node(right)?,
            }),
        ),
        Node::GraphDistinct { keys, mode, bulk, input } => ctor(
            "graphDistinct",
            json!({
                "keys": keys,
                "mode": match mode {
                    DistinctMode::Row => "row",
                    DistinctMode::Traverser => "traverser",
                    DistinctMode::Solution => "solution",
                },
                "bulk": match bulk {
                    DistinctBulk::NotApplicable => "notApplicable",
                    DistinctBulk::ResetToOne => "resetToOne",
                    DistinctBulk::Preserve => "preserve",
                },
                "input": node(input)?,
            }),
        ),
        Node::GraphSort { keys, input } => ctor(
            "graphSort",
            json!({ "keys": sort_keys(keys)?, "input": node(input)? }),
        ),
        Node::GraphSlice { slice, input } => ctor(
            "graphSlice",
            json!({ "offset": slice.offset, "fetch": slice.fetch, "tail": slice.tail, "input": node(input)? }),
        ),
        Node::GraphAggregate { group, aggs, fields, input } => ctor(
            "graphAggregate",
            json!({
                "group": group
                    .iter()
                    .map(|i| Ok(json!({ "alias": i.alias, "expr": expr(&i.expr)? })))
                    .collect::<Result<Vec<_>>>()?,
                "aggs": aggs.iter().map(agg_call).collect::<Result<Vec<_>>>()?,
                "fields": fields,
                "input": node(input)?,
            }),
        ),
        Node::GraphCollect { value, distinct, order, alias, input } => ctor(
            "graphCollect",
            json!({
                "value": expr(value)?,
                "distinct": distinct,
                "order": sort_keys(order)?,
                "alias": alias,
                "input": node(input)?,
            }),
        ),
        Node::GraphUnwind { input_expr, bind, outer, input } => ctor(
            "graphUnwind",
            json!({ "inputExpr": expr(input_expr)?, "bind": bind, "outer": outer, "input": node(input)? }),
        ),
        Node::GraphQuantifier { kind, item_binding, input_expr, predicate, output, input } => ctor(
            "graphQuantifier",
            json!({
                "kind": match kind {
                    QuantifierKind::All => "all",
                    QuantifierKind::Any => "any",
                    QuantifierKind::None => "none",
                    QuantifierKind::Single => "single",
                },
                "itemBinding": item_binding,
                "inputExpr": expr(input_expr)?,
                "predicate": expr(predicate)?,
                "output": output,
                "input": node(input)?,
            }),
        ),
        Node::GraphUnion { all, align, left, right } => ctor(
            "graphUnion",
            json!({
                "all": all,
                "align": match align {
                    UnionAlign::ByPosition => "byPosition",
                    UnionAlign::ByVariableName => "byVariableName",
                },
                "left": node(left)?,
                "right": node(right)?,
            }),
        ),
        other => return Err(outside("Node", variant_name(&format!("{other:?}")))),
    })
}

fn sort_keys(keys: &[SortKey]) -> Result<Vec<Value>> {
    keys.iter()
        .map(|k| {
            Ok(json!({
                "expr": expr(&k.expr)?,
                "dir": match k.dir { SortDir::Asc => "asc", SortDir::Desc => "desc" },
                "nulls": match k.nulls {
                    NullsOrder::First => "first",
                    NullsOrder::Last => "last",
                    NullsOrder::ProviderDefined => "providerDefined",
                },
            }))
        })
        .collect()
}

fn agg_call(a: &AggCall) -> Result<Value> {
    Ok(json!({
        "kind": match a.kind {
            AggKind::EngineFunction => "engineFunction",
            AggKind::CountRows => "countRows",
            AggKind::CountBulk => "countBulk",
            AggKind::CountDistinct => "countDistinct",
            AggKind::CountIf => "countIf",
            AggKind::Sum => "sum",
            AggKind::Avg => "avg",
            AggKind::Min => "min",
            AggKind::Max => "max",
            AggKind::SumOrZero => "sumOrZero",
            AggKind::AvgOrZero => "avgOrZero",
            AggKind::AvgOrNull => "avgOrNull",
            AggKind::MinOrNull => "minOrNull",
            AggKind::MaxOrNull => "maxOrNull",
            AggKind::StDev => "stDev",
            AggKind::StDevP => "stDevP",
            AggKind::PercentileCont => "percentileCont",
            AggKind::PercentileDisc => "percentileDisc",
            AggKind::CollectRows => "collectRows",
            AggKind::CollectNonNull => "collectNonNull",
            AggKind::CollectTraversers => "collectTraversers",
        },
        "alias": a.alias,
        "arg": a.arg.as_ref().map(expr).transpose()?,
        "distinct": a.distinct,
    }))
}

fn lit(l: &Lit) -> Result<Value> {
    Ok(match l {
        Lit::Null => json!("null"),
        Lit::Bool(b) => ctor("bool", json!({ "value": b })),
        Lit::Int(i) => ctor("int", json!({ "value": i })),
        Lit::String(s) => ctor("string", json!({ "value": s })),
        Lit::Float(f) => ctor("float", json!({ "bits": f.to_bits() })),
        Lit::Scalar(_) => return Err(outside("Lit", "Scalar")),
    })
}

fn binary_op(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Eq => "eq",
        BinaryOp::Neq => "neq",
        BinaryOp::Lt => "lt",
        BinaryOp::Lte => "lte",
        BinaryOp::Gt => "gt",
        BinaryOp::Gte => "gte",
        BinaryOp::Add => "add",
        BinaryOp::Sub => "sub",
        BinaryOp::Mul => "mul",
        BinaryOp::Div => "div",
        BinaryOp::And => "and",
        BinaryOp::Or => "or",
    }
}

fn expr(e: &IrExpr) -> Result<Value> {
    Ok(match e {
        IrExpr::Lit(l) => ctor("lit", json!({ "value": lit(l)? })),
        IrExpr::Binding(b) => ctor("binding", json!({ "name": b })),
        IrExpr::Property { binding, name, policy } => ctor(
            "property",
            json!({ "binding": binding, "name": name, "policy": property_missing(*policy) }),
        ),
        IrExpr::Binary { op, lhs, rhs } => ctor(
            "binary",
            json!({ "op": binary_op(*op), "lhs": expr(lhs)?, "rhs": expr(rhs)? }),
        ),
        IrExpr::StringPredicate { op, target, pattern } => ctor(
            "stringPredicate",
            json!({
                "op": match op {
                    StringOp::StartsWith => "startsWith",
                    StringOp::EndsWith => "endsWith",
                    StringOp::Contains => "contains",
                },
                "target": expr(target)?,
                "pattern": expr(pattern)?,
            }),
        ),
        IrExpr::Not(inner) => ctor("not", json!({ "inner": expr(inner)? })),
        IrExpr::IsNull(inner) => ctor("isNull", json!({ "inner": expr(inner)? })),
        IrExpr::IsNotNull(inner) => ctor("isNotNull", json!({ "inner": expr(inner)? })),
        IrExpr::Call { name, args } => ctor(
            "call",
            json!({ "name": name, "args": args.iter().map(expr).collect::<Result<Vec<_>>>()? }),
        ),
        IrExpr::List(items) => ctor(
            "list",
            json!({ "items": items.iter().map(expr).collect::<Result<Vec<_>>>()? }),
        ),
        IrExpr::Case { arms, otherwise } => ctor(
            "caseWhen",
            json!({
                "arms": arms
                    .iter()
                    .map(|(c, v)| Ok(json!([expr(c)?, expr(v)?])))
                    .collect::<Result<Vec<_>>>()?,
                "otherwise": otherwise.as_deref().map(expr).transpose()?,
            }),
        ),
        other => return Err(outside("IrExpr", variant_name(&format!("{other:?}")))),
    })
}

/// The variant name from a `Debug` rendering, for diagnostics only.
fn variant_name(debug: &str) -> &str {
    debug
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .next()
        .unwrap_or(debug)
}
