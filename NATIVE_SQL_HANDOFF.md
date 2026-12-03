# Native SQL handoff, 2026-12-03

This note picks up the plan in [NATIVE_SQL_CONFORMANCE.md](NATIVE_SQL_CONFORMANCE.md). Lean owns all Cypher function and dialect lowering. OrchidDB is moving its lowering to Lean.

## Where things stand

All numbers cover the 2,415 graph-independent catalog scenarios, with Lean as the reference. "Pass" means the engine ran the generated SQL and matched Lean's result or error.

| Engine | Last full audit | Pass | Not passing |
|---|---|---:|---|
| DuckDB 2.0.1 | build before the lowering-order fix | 2,370 | 45 rejected, all `UNION in a subquery` (fixed since, not re-audited) |
| PostgreSQL 16 | same build | 2,375 | 38 SQL errors, 2 mismatches (39 fixed since, spot-checked, not re-audited) |
| Trino 484 | none complete on current code | — | its earlier runs were stopped by the planner issue below (now fixed) |

For comparison, the previous baseline was DuckDB and Trino at 921 and PostgreSQL at 1,877.

**These counts include temporal constant folding.** The plan asks for a native count with folding disabled. That audit has not been run yet. See the next steps.

## What changed

- **`CypherLean/Sql/Values.lean`** (new). Static Cypher value types (`VTy`) and their physical SQL types. Typed equality and comparison, ORDER BY keys, and wire-JSON results.
  - Values of mixed types are a tagged struct.
  - Times, datetimes, and durations are BIGINT arrays:
    - time: `[nanosecond of day, offset seconds]`
    - datetime: `[days, nanosecond, offset seconds, zone]`
    - duration: `[months, days, seconds, nanoseconds]`
  - The zone is the 1-based index into `NativeTemporal.zones`, which is sorted to match Lean's zone-name ordering.
- **`CypherLean/Sql/Portable.lean`** (rewritten). Renders the SQL IR for DuckDB, Trino, and PostgreSQL. It rejects anything outside its profile with `unsupported in <engine>: ...`.
  - List subqueries (comprehensions, quantifiers, pattern-free EXISTS) fold into array functions. These are lambdas on DuckDB and Trino, and `ARRAY(SELECT ... unnest ... WITH ORDINALITY)` on PostgreSQL.
  - Every query carries a hidden `#ord` BIGINT array that reproduces the evaluator's row order.
- **Constant temporal folding.** A closed expression over literals that calls a temporal function is evaluated by Lean's own semantics (`callFn`, `propOf`, `Value.arith`) and emitted as a typed constant. `--no-fold` on the CLI, or `fold: false` in `--compile-request`, turns this off.
- **Runtime temporal support** for values the engine computes: properties of time, datetime, and duration values, `toString`, and JSON output. Datetime and duration constructors, truncation, and arithmetic over computed values are still rejected.
- **`NativeTemporal.lean`**: offset, zone, and duration formatting. DuckDB lambdas use `lambda x:` syntax, because DuckDB 2.0 rejects `->`.
- **Lowering order (`Main.lean`)**. Native SQL tries `compileOptimizedUnchecked` first, then `compileMappedResults`, and keeps the first IR that Portable accepts.
  - `compileOptimizedUnchecked` is `lowerPlan` without the legacy PostgreSQL `checkOutput`.
  - That check rejected `0.0 / 0.0`, and the mapped fallback replaced it with a JSON carrier.
- **`tools/lean_native_tck.py`**:
  - a 60 s per-query deadline on all engines, which also cancels Trino queries;
  - PostgreSQL `statement_timeout` and a 1 GB `temp_file_limit`, plus DuckDB `max_temp_directory_size`;
  - new flags `--progress` and `--no-fold`.
  - `tools/audit_diff.py` compares two runs: it lists lost passes and groups failures.

## Engine hazards found (keep these)

- **Do not carry large arrays through sorts.** `UNWIND range(1000000, 2000000) ... LIMIT 3000` once carried an ~8 MB array on every row. That filled PostgreSQL's temp space and the host disk, and hung Docker.
  - PostgreSQL, and Trino for non-struct elements, now use `UNNEST(arr) WITH ORDINALITY`.
  - DuckDB computes the array once per row in a `LATERAL` subquery and indexes into it.
- **DuckDB binds nested lambdas in exponential time.** `share` therefore repeats column and field-access chains instead of binding them. Lists of null, bool, int, and text use the engine's own JSON.
- **Trino plans nested `ROW` dereferences in exponential time**: 24 levels take about 34 s. Map JSON on Trino therefore casts the whole value to a `ROW` named by the map's keys and then to JSON, reading no fields.
  - An empty map becomes the sentinel field `$cypher-lean:empty`, which is rewritten to `{}`.
  - A map with an empty-string key, or with a key equal to that sentinel, falls back to the field-by-field rendering.

## Next steps

1. **Re-audit all three engines on the current build**, in both modes:
   ```sh
   python tools/lean_native_tck.py --progress --database duckdb --out target/lean-native-duckdb.json
   python tools/lean_native_tck.py --progress --no-fold --database duckdb --out target/lean-native-duckdb-nofold.json
   python tools/audit_diff.py target/lean-native-duckdb.json <previous run>.json
   ```
   PostgreSQL also needs `GRAPH_PG_URL`, and Trino needs `ORCHIDDB_TEST_TRINO_URL`. Run Trino only one engine at a time on a loaded machine. Publish the folded and `--no-fold` counts separately.
2. **Known open failures:**
   - PostgreSQL `WithOrderBy1:1151` orders times wrongly.
   - Any `DISTINCT` or `ORDER BY` inside a list subquery is still rejected.
3. **Engine-computed temporals.** For `--no-fold` coverage, implement datetime, time, and duration construction, truncation, `duration.between` and `in*`, and temporal ± duration over computed values. The zone rules are small and fixed (`Temporal.ianaOffsetSeconds`), so they can be expressed as SQL `CASE`. Until then, these cases pass only through folding.
4. **Housekeeping:**
   - Rerun the date and localtime profiles (`tools/lean_temporal_profile.py`) on all three engines.
   - Update the status tables in `NATIVE_SQL_CONFORMANCE.md` and `README.md` with the re-audited numbers.
   - Lean has no diagnostic codes for invalid temporal components, so folded temporal errors report `InvalidArgumentValue`.

## Environment notes

- PostgreSQL and Trino run in the `orchid-lean-trino` Docker stack, on 127.0.0.1:15439 and localhost:18089. DuckDB runs through the Python package (2.0.1).
- Docker Desktop hung after the disk filled. It was force-restarted, and `orchiddb/target` was cleaned with `cargo clean`.
- `orchiddb-test-suite/artifacts` still holds about 28 GB of month-old run output, which can be removed.
