use serde_json::Value;
use std::{
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};

fn run(query: &str, emit: &str) -> Output {
    let mapping = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/mapping.json");
    let mut child = Command::new(env!("CARGO_BIN_EXE_cypher-lean"))
        .arg(mapping)
        .args(["--emit", emit])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(query.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn ok(query: &str, emit: &str) -> String {
    let out = run(query, emit);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

fn err(query: &str) -> String {
    let out = run(query, "ir");
    assert!(!out.status.success());
    String::from_utf8(out.stderr).unwrap()
}

const OPTIONAL_FILTER: &str = "MATCH (p:Person) OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee) \
    WHERE e.name = 'Mary' RETURN p.name AS person, e.name AS employee";

#[test]
fn rust_hands_lean_the_planner_graph_ir() {
    let graph: Value = serde_json::from_str(&ok(OPTIONAL_FILTER, "graph")).unwrap();
    let apply = &graph["root"]["graphReturn"]["input"]["graphProject"]["input"]["graphApply"];
    assert_eq!(apply["kind"], "optional");
    assert_eq!(apply["correlation"], serde_json::json!(["p"]));
    let filter = &apply["right"]["graphFilter"];
    assert_eq!(filter["condition"]["call"]["name"], "cypher_eq");
}

#[test]
fn optional_hop_filter_is_placed_in_the_left_join() {
    let ir: Value = serde_json::from_str(&ok(OPTIONAL_FILTER, "ir")).unwrap();
    assert_eq!(ir["filter"], serde_json::json!([]));
    let mut predicate = &ir["from"][1]["leftJoin"]["on"];
    while let Some(and) = predicate.get("and") {
        predicate = &and["b"];
    }
    assert_eq!(predicate, &serde_json::json!({"cmp": {
        "op": "eq",
        "a": {"col": {"lvl": 0, "pos": 2, "column": "display_name"}},
        "b": {"lit": {"string": {"value": "Mary"}}}
    }}));
}

#[test]
fn return_projection_reads_the_scanned_table() {
    let ir: Value = serde_json::from_str(&ok("MATCH (p:Person) RETURN p.name AS n", "ir")).unwrap();
    assert_eq!(ir["from"], serde_json::json!([{"item": {"table": "people"}}]));
    assert_eq!(ir["items"], serde_json::json!([{
        "expr": {"col": {"column": "display_name", "lvl": 0, "pos": 0}}, "name": "n"
    }]));
}

#[test]
fn unsupported_plans_and_invalid_mappings_fail_explicitly() {
    assert!(err("MATCH (p:Person) RETURN count(p) AS c").contains("single-column key"));
    assert!(err("MATCH (p:Unknown) RETURN p.name AS n").contains("missing node mapping"));
    assert!(err("MATCH (p:Person) RETURN p.missing AS n").contains("missing property Person.missing"));
    assert!(err("MATCH (p:Person)<-[:KNOWS]-(e:Employee) RETURN p.name AS n").contains("missing relationship mapping"));
}

#[test]
fn union_checks_every_column_and_resolves_nulls_at_each_union() {
    assert!(err("RETURN 1 AS x, 0 AS y UNION ALL RETURN 2 AS x, true AS y")
        .contains("compatible column types"));
    assert!(err("RETURN null AS x UNION ALL RETURN null AS x UNION ALL RETURN 1 AS x")
        .contains("compatible column types"));
    ok("RETURN null AS x UNION ALL RETURN true AS x", "ir");
    assert!(err("MATCH (p:Person) RETURN p.name AS x UNION ALL RETURN true AS x")
        .contains("compatible column types"));
}

#[test]
fn output_alias_limit_counts_utf8_bytes_on_plain_returns() {
    let name = "é".repeat(31);
    ok(&format!("RETURN 1 AS `{name}a`"), "ir");
    assert!(err(&format!("RETURN 1 AS `{name}aa`")).contains("invalid PostgreSQL output column name"));
}

#[test]
fn rejects_unsafe_numeric_coercions_and_ill_typed_expressions() {
    assert!(err("RETURN 9007199254740993 AS x UNION ALL RETURN 1.0 AS x")
        .contains("compatible column types"));
    for query in [
        "RETURN 1 / 0 AS n",
        "RETURN 'hello' = 1 AS x",
        "RETURN size('abc') AS n",
        "MATCH (p:Person) WHERE p.name RETURN p.id AS id",
        "MATCH (p:Person) RETURN p.name / 2 AS x",
        "MATCH (p:Person) RETURN CASE WHEN p.name THEN 1 ELSE 2 END AS x",
    ] {
        assert!(err(query).contains("unsupported SQL expression type"), "{query}");
    }
}

#[test]
fn emits_postgresql_sql_from_verified_ir() {
    let sql = ok(OPTIONAL_FILTER, "sql");
    assert!(sql.contains("LEFT OUTER JOIN"), "{sql}");
    assert!(sql.contains("\"people\" AS \"t0_0\""), "{sql}");
    assert!(sql.contains("\"t0_2\".\"display_name\" = 'Mary'"), "{sql}");
}
