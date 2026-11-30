//! Translate planner list lambdas into correlated Graph IR before Lean lowering.
use serde_json::{Value, json};
use std::collections::BTreeSet;

type Names = BTreeSet<String>;

fn visit(value: &Value, f: &mut impl FnMut(&Value)) {
    f(value);
    match value {
        Value::Array(values) => values.iter().for_each(|v| visit(v, f)),
        Value::Object(fields) => fields.values().for_each(|v| visit(v, f)),
        _ => {}
    }
}

fn contains_lambda(value: &Value) -> bool {
    match value {
        Value::Array(items) => items.iter().any(contains_lambda),
        Value::Object(fields) => {
            fields.contains_key("listFilter")
                || fields.contains_key("listTransform")
                || fields.values().any(contains_lambda)
        }
        _ => false,
    }
}

fn references(expr: &Value) -> Names {
    let mut names = Names::new();
    visit(expr, &mut |v| {
        if let Some(name) = v
            .pointer("/binding/name")
            .or_else(|| v.pointer("/property/binding"))
            .and_then(Value::as_str)
        {
            names.insert(name.to_owned());
        }
    });
    names
}

struct NameSupply {
    used: Names,
    next: usize,
}

impl NameSupply {
    fn fresh(&mut self) -> String {
        loop {
            let name = format!("__list_{}", self.next);
            self.next += 1;
            if self.used.insert(name.clone()) {
                return name;
            }
        }
    }
}

fn binding(name: &str) -> Value {
    json!({"binding": {"name": name}})
}

fn correlate(names: &Names) -> Value {
    json!({"graphCorrelate": {"bindings": names}})
}

fn apply(input: &mut Value, right: Value, correlation: Names, alias: &str) {
    *input = json!({"graphApply": {"kind": "scalar", "correlation": correlation, "outputs": [alias],
        "optionalMissing": "null", "left": input.take(), "right": right}});
}

fn expression(expr: &mut Value, input: &mut Value, names: &mut NameSupply) -> Result<(), String> {
    // Hoisting a lambda out of a lazy branch could evaluate a discarded expression.
    let lazy = expr.get("caseWhen").is_some()
        || expr.pointer("/call/name").and_then(Value::as_str) == Some("cypher_coalesce");
    if lazy && contains_lambda(expr) {
        return Err("list comprehension in a conditional branch requires lazy evaluation".into());
    }
    let is_filter = expr.get("listFilter").is_some();
    if is_filter || expr.get("listTransform").is_some() {
        let op = if is_filter {
            "listFilter"
        } else {
            "listTransform"
        };
        let mut lambda = expr[op].take();
        let mut volatile = false;
        visit(&lambda, &mut |v| {
            volatile |= v.pointer("/call/name").and_then(Value::as_str) == Some("rand");
        });
        if volatile {
            return Err("rand() in a list comprehension requires per-row evaluation".into());
        }
        let item = lambda["item"]
            .as_str()
            .ok_or("missing list item binding")?
            .to_owned();
        let mut source = lambda["list"].take();
        // The planner nests a filter under a transform for WHERE ... | ... .
        // Use one traversal when their lexical item bindings agree.
        let mut predicate = if is_filter {
            Some(lambda["predicate"].take())
        } else if source.pointer("/listFilter/item").and_then(Value::as_str) == Some(&item) {
            let mut filter = source["listFilter"].take();
            source = filter["list"].take();
            Some(filter["predicate"].take())
        } else {
            None
        };
        expression(&mut source, input, names)?;
        if source.pointer("/lit/value") == Some(&json!("null"))
            || source
                .pointer("/list/items")
                .and_then(Value::as_array)
                .is_some_and(Vec::is_empty)
        {
            *expr = source;
            return Ok(());
        }
        // Bind the source separately so the NULL guard and UNWIND read the same value.
        let source_name = names.fresh();
        let captures = references(&source);
        let project = json!({"graphProject": {"mode": "replaceScope", "errorPolicy": "propagateError",
            "items": [{"alias": source_name, "expr": source}], "input": correlate(&captures)}});
        apply(input, project, captures, &source_name);

        let mut body = if is_filter {
            binding(&item)
        } else {
            lambda["map"].take()
        };
        let mut captures = references(&body);
        if let Some(p) = &predicate {
            captures.extend(references(p));
        }
        captures.remove(&item);
        captures.insert(source_name.clone());
        let mut rows = json!({"graphUnwind": {"inputExpr": binding(&source_name), "bind": item,
            "outer": false, "input": correlate(&captures)}});
        if let Some(p) = &mut predicate {
            expression(p, &mut rows, names)?;
            rows = json!({"graphFilter": {"condition": p, "input": rows}});
        }
        expression(&mut body, &mut rows, names)?;
        let result = names.fresh();
        let aggregate = json!({"graphAggregate": {"group": [], "fields": [&result],
            "aggs": [{"kind": "collectList", "distinct": false, "arg": body, "alias": result}], "input": rows}});
        apply(input, aggregate, captures, &result);
        *expr = json!({"caseWhen": {"arms": [[{"isNull": {"inner": binding(&source_name)}},
            {"lit": {"value":"null"}}]], "otherwise": binding(&result)}});
        return Ok(());
    }
    match expr {
        Value::Array(xs) => {
            for x in xs {
                expression(x, input, names)?;
            }
        }
        Value::Object(fields) => {
            for child in fields.values_mut() {
                expression(child, input, names)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn node(n: &mut Value, names: &mut NameSupply) -> Result<(), String> {
    let Some((kind, args)) = n.as_object_mut().and_then(|o| o.iter_mut().next()) else {
        return Ok(());
    };
    for key in ["left", "right", "input"] {
        if let Some(child) = args.get_mut(key) {
            node(child, names)?;
        }
    }
    let Some(fields) = args.as_object_mut() else {
        return Ok(());
    };
    let Some(mut input) = fields.remove("input") else {
        return Ok(());
    };
    for (key, value) in fields.iter_mut() {
        if kind == "graphQuantifier" && key == "predicate" {
            if contains_lambda(value) {
                return Err(
                    "list comprehensions inside a quantifier predicate require its item scope"
                        .into(),
                );
            }
            continue;
        }
        expression(value, &mut input, names)?;
    }
    fields.insert("input".into(), input);
    Ok(())
}

pub fn lower(root: &mut Value) -> Result<(), String> {
    let mut used = Names::new();
    if !contains_lambda(root) {
        return Ok(());
    }
    visit(root, &mut |v| {
        if let Some(name) = v.as_str() {
            used.insert(name.to_owned());
        }
    });
    node(root, &mut NameSupply { used, next: 0 })
}
