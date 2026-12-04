# Spark SQL native dialect

Use `--dialect spark` (alias `sparksql`), or `"dialect": "spark"` in a
compile request. This uses the shared native portable profile, not PostgreSQL SQL
or Rust helpers. Target: Apache Spark **3.5+** (tested on 3.5.8).

The renderer supports typed/nested arrays, named structs and mixed-value carriers,
list lambdas, indexed UNWIND, ordered collect, scalar functions, and the native
calendar/local-time/local-datetime operations. Cypher runtime failures use
`raise_error('CypherError:…')`. Array indexing is null-safe, including negative
Cypher indices. Dates use integer calendar arithmetic; local times retain
nanoseconds rather than being rounded to Spark timestamp precision.

Identifiers use backticks. SQL literal escaping targets Spark's default
`spark.sql.parser.escapedStringLiterals=false`. Tests use
`spark.sql.ansi.enabled=true` and `spark.sql.session.timeZone=UTC`. Configure UTC
when reading timestamp-with-session-time-zone columns; stored timestamps have
Spark's microsecond precision, while constructed local times retain nanoseconds.

## Limitations

- Recursive CTE capability is false for this profile. Variable-length recursive
  trails/reachability are rejected explicitly. No vendor-specific recursive CTE
  extension is assumed.
- The shared portable profile still rejects unsupported graph/optional joins,
  table functions, and dynamic zoned-time/duration constructors rather than
  emitting approximate SQL. Compile-time temporal constants remain available.
- Spark has no general native JSON type: structured wire results are JSON **text**;
  plain scalar and supported list results remain native SQL values.
- No full Spark TCK/conformance claim: the regression suite checks generated SQL,
  and the live smoke suite covers representative values, functions, ordering,
  temporal operations, escaping, and runtime errors. Engine BIGINT/DATE and
  collection-size limits still apply. Ordered collection needs the portable
  renderer's row-order keys; unordered source table scans have no stable order.

## Validation

```sh
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake build CypherLean cypher-tests cypher-lean
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib .lake/build/bin/cypher-tests
# spark-sql on PATH; set SPARK_HOME if required by the Spark installation
python3 tools/spark_native_smoke.py
# or run the same suite in a Docker Spark image
SPARK_DOCKER_IMAGE=apache/spark:3.5.8 python3 tools/spark_native_smoke.py
```

The smoke runner creates temporary Spark working/metastore files outside the
repository and needs no Python Spark dependency. `SPARK_SQL` can override the
`spark-sql` executable.
