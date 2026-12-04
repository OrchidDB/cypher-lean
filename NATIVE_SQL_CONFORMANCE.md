# Cypher conformance plan

## What 100% means

**Execution conformance** means every scenario in the pinned openCypher 9 catalog passes through the supported public execution path for a backend. A pass includes result types and values, required ordering, the phase and diagnostic code of expected errors, and the committed effects or rollback of mutations.

**Native SQL coverage** means generated SQL runs directly on the target engine and satisfies the same result or error contract. A case that needs Lean evaluation or another completion engine can satisfy execution conformance. It adds no native SQL pass. Publish both numbers for each backend and version.

The native target is full coverage of a **declared pushdown profile**. The profile states the query families, types, overloads, representations, and engine capabilities it promises. Publish the profile alongside the full-catalog denominator so exclusions stay visible. Engine-specific functions, extensions, and UDFs each need their own contracts and tests.

## Recorded baseline

The pinned catalog contains **3,897 scenarios**, with **3,579 read cases** and **318 mutation cases**. The mutation cases include **81 MERGE scenarios**. Those totals describe the catalog. The available execution paths and the checks they passed are documented in the [project README](README.md#orchiddb-integration-probe).

The latest native audit covered **2,415 read scenarios** that need no graph schema, fixture setup, or registered procedure. That includes **2,154 cases expecting rows** and **261 cases expecting errors**. The counts below are row-result matches under the audit's comparator. The audit captures native errors, and exact diagnostic parity remains open.

| Backend | Native row-result matches | Row-result cases audited |
|---|---:|---:|
| DuckDB | 979 | 2,154 |
| PostgreSQL | 869 | 2,154 |
| Trino 484 | 863 | 2,154 |

The other **1,164 read scenarios** need additional native audit coverage. Mutations have their own execution and storage checks. SQLite has managed and mapped graph execution through Lean. Its checks focus on SQLite's actual storage classes, type affinity, round trips, constraints, and rollback.

## Next pass · Native dates

Start with PostgreSQL, DuckDB, and Trino reading actual typed columns. Use Lean as the reference. Disable optional constant folding and require an executed SQL result from the target engine.

| Work | Cases to verify |
|---|---|
| Read and construct dates | Map a stored SQL `DATE`, pass it through `date()`, and lower supported ISO strings and calendar component maps. Cover nulls, leap days, century years, month boundaries, and invalid input. |
| Read date components | Check year, month, day, ordinal day, quarter, day of quarter, ISO week, ISO week-year, and ISO weekday. Include dates around January 1 and December 31 that cross an ISO week-year boundary. |
| Compare and order dates | Compare stored values with each other and with constructed dates. Check all six comparison operators, both sort directions, required null placement, and ordered pagination. |
| Verify representations and errors | Check that a date returns as a Cypher date, and that a missing date stays null. Check invalid calendars and argument types against Lean's diagnostic. Keep compact ISO forms, ordinal dates, ISO week dates, and extended years visible in the report until each form is verified. |
| Exercise SQLite storage | Reopen mapped graphs and verify supported ISO TEXT and tagged temporal values after writes. Check fractional precision for timestamp properties independently of date-only values. |

A native cast is safe only when the compiler or a validated storage contract establishes equivalent parsing and range. Arbitrary text, extended years, and engine-specific date values need an explicit decision. Route inputs outside the proven native domain through the supported evaluator and keep those cases visible in the audit.

**Exit criteria.** Every case in the declared date profile matches Lean on each target, including nulls and invalid inputs. The wider native audit loses zero existing passes. Reports identify which cases ran natively, which used completion, and which still fail.

### Status, 2026-12-02

Lean now owns the date lowering for all three engines. PostgreSQL keeps its full renderer. DuckDB and Trino SQL come from `CypherLean/Sql/Portable.lean`, which rejects any construct outside its profile. All three use the same checked date constructors, component extraction, literal handling, and `toString`.

| Check | PostgreSQL | DuckDB | Trino |
|---|---:|---:|---:|
| Date profile, `tests/fixtures/date-profile.json` (35 queries vs. Lean) | 35 | 35 | 35 |
| Date-only catalog scenarios (48) | 48 | 47 | 47 |
| Graph-independent catalog scenarios passing natively (2,415) | 1,802 | 695 | 695 |
| Rendered natively but wrong | 613 | 18 | 18 |
| Rejected by the renderer and left to evaluation | 0 | 1,702 | 1,702 |

The PostgreSQL audit lost zero passes against the pre-change baseline. The date profile found 10 PostgreSQL defects in the previous date templates, and all of them are fixed: invalid components rolled over, null components and the default year were wrong, and extended and BC years failed. On DuckDB and Trino, every rendered case either passes or is one of the 18 parse-error cases that also fail on PostgreSQL: `--compile-request` returns parse failures without their diagnostic code. The DuckDB and Trino date miss is `WithOrderBy1:1149`, which needs `collect`, list comprehensions, and `range`.

Remaining before this pass closes:

- Compare diagnostic codes. Lean gives no code for invalid date components today, so the profile checks only that a runtime error occurs.
- Parse computed calendar text natively, or keep routing it to evaluation. Literal text is parsed by Lean, and `date(toString(d))` lowers to `d`.
- Decide on years outside each engine's `DATE` range. Lean allows ±999,999,999.
- Extend the date audit to SQLite stored columns and cover the remaining items in the table above; the initial SQLite native profile is recorded in the newer status below.

### Status, 2026-12-03

The local time, zoned temporal, and duration work and the current audit numbers are in [NATIVE_SQL_HANDOFF.md](NATIVE_SQL_HANDOFF.md).

### SQLite native dialect, 2026-12-04

Lean now accepts `sqlite`/`sqlite3` as a native SQL dialect. SQLite uses JSON1-backed JSON TEXT for compound values and an explicit per-connection helper/collation contract. It supports JSON list operations, date/localtime/localdatetime profile operations, and recursive key reachability for `EXISTS`; full path/trail recursion remains unsupported. `SQLITE_NATIVE.md` documents the exact SQL functions, physical representations, limits, and commands. The executable reference harness in `tools/sqlite_native_test.py` passed 37 SQLite 3.45.3 checks, including live SQL execution and a cyclic recursive-reachability fixture. This is a smoke/profile check, not a run of the 2,415-case native catalog, and must not be compared with the PostgreSQL/DuckDB/Trino audit totals above.

### Additional native dialect profiles, 2026-12-04

Lean now accepts `spark`/`sparksql`, `clickhouse`, and `mysql` dialects in addition to PostgreSQL, DuckDB, Trino, and SQLite. These are declared pushdown profiles, not claims of full-catalog native conformance:

| Engine | Validation performed | Important profile limits |
|---|---|---|
| Spark SQL 3.5.8 | Docker smoke: 29 value cases and 2 runtime-error cases; live runner: `tools/spark_native_smoke.py` | Typed arrays/structs, scalar functions, and local temporal operations are covered; recursive CTEs and dynamic zoned/duration constructors are rejected. |
| ClickHouse 24.8.14.39 | Docker smoke of generated SQL covering arrays, maps, strings, dates/local datetimes, aggregates, and joins | Experimental profile. Nullable compound values, checked runtime-error paths, recursive CTEs, and correlated UNWIND remain unsupported. See `CLICKHOUSE.md`. |
| MySQL 8.4.13 | Docker execution of generated scalar SQL, paging/order, grouping/counts, date JSON output, booleans, Unicode, and `NO_BACKSLASH_ESCAPES` quoting | Restricted scalar profile; lists/maps and compound temporal operations are explicitly rejected. See `MYSQL_NATIVE_SQL.md`. |
| SQLite 3.54.1 | 37 live execution checks via `tools/sqlite_native_test.py` | Requires JSON1 and documented per-connection helper/collation registration. Recursive support is limited to key reachability in `EXISTS`; full path/trail recursion is unsupported. See `SQLITE_NATIVE.md`. |

These checks exercise representative profile behavior and do **not** run the 2,415-case native catalog audit. `tools/lean_native_tck.py`, `tools/lean_temporal_profile.py`, and `tools/native_function_tck.py` still provide the older PostgreSQL/DuckDB/Trino execution harnesses; use the engine-specific scripts and documented Docker smoke checks for these additional dialects until dedicated catalog adapters are added.

## Passes after dates

1. **Local times and timestamps.** Check nanoseconds, negative epochs, day rollover, extraction, comparison, and truncation. A backend whose timestamp type loses precision needs an exact representation or evaluation path that preserves it.
2. **Zoned times and timestamps.** Check both instant and zone-sensitive behavior, including offset preservation, daylight-saving gaps and overlaps, and equal instants with different offsets or zone names.
3. **Durations and calendar arithmetic.** Preserve months, days, seconds, and nanoseconds as distinct components. Verify end-of-month behavior, truncation, and arithmetic across clock changes. Compare mixed date, time, and duration operations with Lean before adding them to the profile.
4. **Extend the audit to mapped fixtures and exact errors.** Materialize the remaining pinned fixtures as typed tables and run reads through the actual compilation and execution path. Check parser and semantic errors separately from backend execution errors. Verify registered procedures and their return types, graph identities, ordered aggregates, and correlated queries.
5. **Close coverage gaps by function overload and execution path.** Track null propagation, numeric width and overflow, regex behavior and Unicode indexing, heterogeneous collections, and missing fields. For writes, independently verify constraints, generated keys, triggers, concurrent changes, and rollback on the supported storage paths.

## Release gate

- Pin the conformance catalog, compiler revision, engine versions, connector configuration, and session settings. Save the query, generated SQL, execution path, and diagnostic for each case.
- For full execution conformance, require **3,897 of 3,897** passing scenarios on each supported full-Cypher execution profile. Check the final database state for mutations, including failures.
- For native SQL coverage, require every case in each published pushdown profile to execute on that engine and pass. Give each excluded case a concrete reason and retain the full-catalog coverage count alongside the profile count.
- Rerun the full audit after changes to lowering, physical types, codecs, or execution. Compare case IDs with the previous baseline and investigate every lost pass or change of execution path.
