# `flink-cypher-udfs` (Optional Separately-Published Flink 2.x UDFs)

By default, `cypher-lean --unified cypher flink` emits **100% stock Apache Flink SQL** (no external JARs required), lowering standard Cypher functions (`toLower`, `toUpper`, `log`, `substring`, `STARTS WITH`/`ENDS WITH` via `LEFT`/`RIGHT`, `REGEXP`, `SPLIT`, `REPLACE`, `CARDINALITY`, etc.) directly to built-in Flink SQL functions.

For workloads that require **strict openCypher edge-case conformance**, this standalone package provides optional Flink 2.x `ScalarFunction`s:

| Flink UDF | Cypher Operation | Why Stock Flink SQL Differs |
| :--- | :--- | :--- |
| `cypher_subscript(arr, idx)` | `list[i]` | openCypher is 0-based, supports negative indices (`list[-1]`), and returns `NULL` on out-of-bounds. |
| `cypher_slice(arr, start, end)` | `list[s..e]` | openCypher supports negative bounds, null bounds, and clamps out-of-bounds indices without throwing. |
| `cypher_range(start, end[, step])` | `range(a, b[, s])` | Stock Flink SQL has no inclusive integer `range()` generator function. |
| `cypher_in(val, arr)` | `x IN list` | openCypher uses 3-valued NULL logic (`1 IN [2, NULL]` evaluates to `NULL`, not `FALSE`). |
| `cypher_round(x)` | `round(x)` | openCypher rounds half-away-from-zero (`round(-1.5) = -2.0`). |
| `cypher_haversin(x)` | `haversin(x)` | Convenience UDF for `(1 - cos(x)) / 2`. |

## Build & Publish Independently

```bash
cd flink-cypher-udfs
mvn clean package
# Outputs target/flink-cypher-udfs-0.1.0.jar
```

Register in Flink SQL using [`register_udfs.sql`](register_udfs.sql), then compile with `useCypherUdfs := true`.
