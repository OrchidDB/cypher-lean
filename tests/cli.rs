use serde_json::Value;
use std::{
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};

fn run(query: &str, emit: &str) -> Output {
    run_with_mapping(query, emit, "examples/mapping.json")
}

fn run_with_mapping(query: &str, emit: &str, fixture: &str) -> Output {
    let mapping = Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture);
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
    assert!(ok("MATCH (p:Person) RETURN count(p) AS c", "sql").contains("COUNT("));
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
    assert!(sql.starts_with("SELECT\n  \"t0_0\".\"display_name\" AS \"person\",\n"), "{sql}");
    assert!(sql.contains("\n  LEFT OUTER JOIN"), "{sql}");
    assert!(sql.contains("\"people\" AS \"t0_0\""), "{sql}");
    assert!(sql.contains("\"t0_2\".\"display_name\" = 'Mary'"), "{sql}");
}

#[test]
fn sql_formatting_preserves_literal_newlines() {
    let sql = ok(r"RETURN '\n' AS s", "sql");
    assert!(sql.contains("'\n' AS \"s\""), "{sql}");
}

fn trail_sql(query: &str) -> String {
    let out = run_with_mapping(query, "sql", "tests/fixtures/trails.json");
    assert!(
        out.status.success(),
        "{query}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn recursive_trails_seed_from_filtered_sources() {
    let sql = trail_sql(
        "MATCH (a:Person)-[:FOLLOWS*1..]->(b:Person) \
        WHERE a.name = 'Alice' AND b.name = 'Bob' RETURN a.id AS a, b.id AS b",
    );
    assert_eq!(sql.matches("WITH RECURSIVE").count(), 1, "{sql}");
    assert!(!sql.contains("LATERAL"), "{sql}");
    let seed = sql
        .split("SELECT DISTINCT")
        .nth(1)
        .unwrap()
        .split(") AS \"_m\"")
        .next()
        .unwrap();
    assert!(
        seed.contains("\"t0_0\".\"display_name\" = 'Alice'"),
        "{sql}"
    );
    assert!(
        seed.contains("\"__mk0\"") && seed.contains("\"__mk1\""),
        "{sql}"
    );
    assert!(!seed.contains("'Bob'"), "{sql}");
}

#[test]
fn recursive_trails_seed_backwards_from_filtered_targets() {
    for (pattern, reversed_edge_key) in [
        ("(a:Person)-[:FOLLOWS*2..]->(b:Person)", "dst"),
        ("(a:Person)<-[:FOLLOWS*2..]-(b:Person)", "src"),
    ] {
        let sql = trail_sql(&format!(
            "MATCH {pattern} WHERE b.name = 'Bob' AND b.tenant = 7 \
            RETURN a.id AS a, b.id AS b"
        ));
        assert_eq!(sql.matches("WITH RECURSIVE").count(), 1, "{sql}");
        assert!(!sql.contains("LATERAL"), "{sql}");
        let (anchor, step) = sql.split_once("UNION ALL").unwrap();
        assert!(anchor.contains("SELECT 0, ARRAY[]::TEXT[]"), "{sql}");
        assert!(
            anchor.contains("\"t0_1\".\"display_name\" = 'Bob'"),
            "{sql}"
        );
        assert!(
            step.contains(&format!(
                "\"_e\".\"{reversed_edge_key}\" = \"_r\".\"__mk1\""
            )),
            "{sql}"
        );
        assert!(step.contains("\"_depth\" >= 2"), "{sql}");
    }
}

#[test]
fn zero_depth_recursive_trails_keep_the_source_row() {
    let sql = trail_sql(
        "MATCH (a:Person)-[:FOLLOWS*0..]->(b:Person) \
        WHERE b.name = 'Bob' RETURN a.id AS a, b.id AS b",
    );
    assert!(sql.contains("LATERAL (WITH RECURSIVE"), "{sql}");
    assert!(sql.contains("\"_depth\" >= 0"), "{sql}");
}

#[test]
fn disjoint_endpoint_trails_use_one_hop_or_a_typed_empty_relation() {
    for range in ["1..", "1..4", "0.."] {
        let sql = trail_sql(&format!(
            "MATCH (a:Person)-[:WORKS_AT*{range}]->(b:Company) \
            RETURN a.id AS a, b.id AS b"
        ));
        assert!(
            !sql.contains("WITH RECURSIVE") && !sql.contains("UNION ALL"),
            "{sql}"
        );
        assert!(
            sql.contains("\"jobs\"") && sql.contains("\"companies\""),
            "{sql}"
        );
    }
    let sql = trail_sql("MATCH (a:Company)<-[:WORKS_AT*1..]-(b:Person) RETURN b.id AS b");
    assert!(!sql.contains("WITH RECURSIVE"), "{sql}");
    assert!(
        sql.contains("\"jobs\"") && sql.contains("\"people\""),
        "{sql}"
    );

    for range in ["2..", "2..4", "0..0"] {
        let sql = trail_sql(&format!(
            "MATCH (a:Person)-[:WORKS_AT*{range}]->(b:Company) \
            RETURN b.id + 1 AS b UNION ALL RETURN 42 AS b"
        ));
        assert!(
            !sql.contains("WITH RECURSIVE") && !sql.contains("\"jobs\""),
            "{sql}"
        );
        assert!(sql.contains("WHERE false"), "{sql}");
    }
}

#[test]
fn join_predicates_move_to_the_first_inner_join_that_can_read_both_sides() {
    let query = "MATCH (p:Person)-[:KNOWS]->(e:Employee) \
        WHERE p.name = 'Alice' AND e.name = 'Mary' RETURN p.name AS p, e.name AS e";
    let ir: Value = serde_json::from_str(&ok(query, "ir")).unwrap();
    assert_eq!(ir["filter"].as_array().unwrap().len(), 2);
    for (pos, table, first) in [(1, "links", 0), (2, "employees", 1)] {
        let join = &ir["from"][pos]["innerJoin"];
        assert_eq!(join["item"]["table"], table);
        let on = join["on"].as_array().unwrap();
        assert_eq!(on.len(), 2);
        for predicate in on {
            assert_eq!(predicate["cmp"]["a"]["col"]["pos"], first);
            assert_eq!(predicate["cmp"]["b"]["col"]["pos"], pos);
        }
    }
    let sql = ok(query, "sql");
    assert_eq!(sql.matches("INNER JOIN").count(), 2, "{sql}");
    assert!(sql.contains("\nWHERE\n  (\"t0_0\".\"display_name\" = 'Alice')"), "{sql}");
}

#[test]
fn inner_join_placement_preserves_cartesian_products_and_optional_filters() {
    let cartesian = ok("MATCH (p:Person) UNWIND [1, 2] AS x RETURN p.name AS n, x", "sql");
    assert!(cartesian.contains("CROSS JOIN"), "{cartesian}");

    // A downstream filter that rejects null-padded rows turns the optional
    // match into an inner join (verified by `outerToInner_sound`).
    let null_rejecting = ok("MATCH (p:Person) OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee) \
        WITH p, e WHERE p.id <> e.id RETURN p.name AS p, e.name AS e", "sql");
    assert!(!null_rejecting.contains("LEFT OUTER JOIN"), "{null_rejecting}");
    assert!(null_rejecting.contains("(\"t0_0\".\"id\" <> \"t0_2\".\"id\")"), "{null_rejecting}");

    // A filter that keeps null-padded rows must stay outside the LEFT JOIN.
    let optional = ok("MATCH (p:Person) OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee) \
        WITH p, e WHERE p.id <> e.id OR e.id IS NULL RETURN p.name AS p, e.name AS e", "sql");
    assert!(optional.contains("LEFT OUTER JOIN"), "{optional}");
    assert!(optional.contains("\nWHERE\n  ((\"t0_0\".\"id\" <> \"t0_2\".\"id\") OR"), "{optional}");
}

#[test]
fn join_predicates_use_the_subquery_level() {
    let sql = ok("MATCH (p:Person) WHERE EXISTS { MATCH (p)-[:KNOWS]->(e:Employee) \
        WHERE e.name = 'Mary' } RETURN p.name AS p", "sql");
    assert!(sql.contains("INNER JOIN \"employees\" AS \"t1_1\" ON (\"t1_0\".\"tenant\""), "{sql}");
    assert!(sql.contains("WHERE (\"t0_0\".\"tenant\" = \"t1_0\".\"tenant\")"), "{sql}");
}

fn typed_query_sql(query: &str) -> String {
    let out = run_with_mapping(query, "sql", "tests/fixtures/typed-queries.json");
    assert!(
        out.status.success(),
        "{query}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn membership_lowers_native_scalar_arrays_including_projected_collects() {
    for (property, pg_type) in [
        ("id", "BIGINT"),
        ("title", "TEXT"),
        ("enabled", "BOOLEAN"),
        ("price", "NUMERIC"),
        ("day", "DATE"),
        ("seenAt", "TIMESTAMP"),
    ] {
        let sql = typed_query_sql(&format!(
            "MATCH (e:Entry) WITH collect(e.{property}) AS xs \
             MATCH (other:Entry) RETURN other.{property} IN xs AS result"
        ));
        assert!(sql.contains("= ANY("), "{sql}");
        assert!(sql.contains(&format!("::{pg_type}[]")), "{sql}");
        assert!(!sql.contains("jsonb_array_elements"), "{sql}");
        if pg_type == "TEXT" {
            assert!(sql.contains("COLLATE \"C\""), "{sql}");
        }
    }
}

#[test]
fn membership_types_null_only_arrays_and_rejects_mixed_arrays() {
    let sql = typed_query_sql(
        "MATCH (e:Entry) RETURN e.id IN [] AS empty, e.id IN [null] AS missing, \
         NOT (e.id IN [1, null]) AS negated",
    );
    assert_eq!(sql.matches("= ANY(").count(), 3, "{sql}");
    assert!(!sql.contains("jsonb_array_elements"), "{sql}");

    let mixed = run_with_mapping(
        "MATCH (e:Entry) RETURN e.id IN [1, 'one'] AS result",
        "sql",
        "tests/fixtures/typed-queries.json",
    );
    assert!(!mixed.status.success());
}

#[test]
fn schema_forced_mixed_trail_uses_one_join_and_one_recursive_mapping() {
    for lower in ["0..", "1.."] {
        let sql = typed_query_sql(&format!(
            "MATCH (e:Entry)-[:CLASSIFIED_AS|PARENT*{lower}]->(c:Category) RETURN c.id AS id"
        ));
        assert_eq!(sql.matches("WITH RECURSIVE").count(), 1, "{sql}");
        let (prefix, recursive) = sql.split_once("WITH RECURSIVE").unwrap();
        assert!(prefix.contains("INNER JOIN \"entries\""), "{sql}");
        assert!(!prefix.contains("INNER JOIN \"categories\""), "{sql}");
        assert!(!recursive.contains("\"entries\" AS \"_e\""), "{sql}");
        assert!(recursive.contains("\"categories\" AS \"_e\""), "{sql}");
    }
}

#[test]
fn list_comprehensions_filter_then_project_in_source_order() {
    let sql = ok("MATCH (p:Person) RETURN [x IN [3,1,3,null] WHERE x > p.id | x * 2] AS xs", "sql");
    assert_eq!(sql.matches("WITH ORDINALITY").count(), 1, "{sql}");
    assert!(sql.contains("ARRAY_AGG(") && sql.contains(".ordinality)"), "{sql}");
    assert!(sql.contains("WHERE") && sql.contains(" * 2"), "{sql}");

    let sql = ok("RETURN [x IN [1,2] | null] AS xs", "sql");
    assert!(sql.contains("::TEXT ORDER BY"), "{sql}");
    assert!(!sql.contains("FILTER (WHERE"), "{sql}");

    for query in [
        "RETURN [x IN null | x] AS xs",
        "RETURN [x IN [] | x + 1] AS xs",
        "RETURN [x IN [1,2] | size([y IN [1,2,3] WHERE y > x])] AS xs",
        "MATCH (p:Person) WITH collect(p.id) AS ids RETURN [x IN ids WHERE x > 1] AS xs",
    ] {
        ok(query, "sql");
    }
}

#[test]
fn lean_frontend_compiles_cypher_ast_end_to_end() {
    let run_lean_fe = |query: &str, emit: &str| -> String {
        let mapping = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/mapping.json");
        let mut child = Command::new(env!("CARGO_BIN_EXE_cypher-lean"))
            .arg(mapping)
            .args(["--lean-frontend", "--emit", emit])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(query.as_bytes()).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };

    let sql = run_lean_fe(
        "MATCH (p:Person)-[:KNOWS]->(e:Employee) WHERE p.tenant = 1 RETURN p.name AS person, e.id AS eid",
        "sql",
    );
    assert!(sql.contains("FROM") && sql.contains("\"people\"") && sql.contains("\"links\""), "{sql}");
    assert!(!sql.contains("\"employees\""), "PK-FK join elimination should drop employees table:\n{sql}");

    let sql_opt = run_lean_fe(OPTIONAL_FILTER, "sql");
    assert!(sql_opt.contains("LEFT OUTER JOIN"), "{sql_opt}");

    let sql_ret = run_lean_fe("RETURN 1 + 2 AS three", "sql");
    assert!(sql_ret.contains("\"three\""), "{sql_ret}");

    let ast = ok("RETURN 1 AS x", "ast");
    let parsed: Value = serde_json::from_str(&ast).unwrap();
    assert!(parsed.is_object(), "{ast}");
}
