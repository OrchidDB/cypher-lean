# Lean-emitted native SQL for SQLite

`CypherLean.Sql.Dialect.sqlite` is selected with `--dialect sqlite` (the CLI also accepts `sqlite3`; `(dialect "sqlite")` works in a compile request). Lean parses, checks, lowers, and renders this dialect. No Rust SQL lowering is involved.

```sh
lake build CypherLean
LEAN_CC=/usr/bin/clang LIBRARY_PATH="$(lean --print-prefix)/lib" lake exe cypher-lean
python3 tools/sqlite_native_test.py
```

The execution checks use Python's standard `sqlite3` module. SQLite **3.44 or later** is required because ordered JSON aggregates are emitted for Cypher `collect`; JSON1 must be available. The current validation environment used SQLite 3.45.3.

## Physical representation

- Integers, reals, booleans, and text use SQLite's ordinary INTEGER, REAL, INTEGER, and TEXT values. SQLite has no separate BOOLEAN storage class.
- Dates are canonical ISO date TEXT (including signed extended years). Comparisons and ordering use the registered `cypher_epoch_days` helper, not textual order.
- Lists, temporal tuples, maps, mixed values, and hidden order keys are compact JSON TEXT. The renderer uses JSON arrays for ordered positions and JSON objects for statically known map fields. The SQL driver must pass JSON text through unchanged.
- Mapped `DATE` values must use the canonical date format. Mapped `TIMESTAMP` values must be ISO local timestamps (`YYYY-MM-DD HH:MM:SS[.fraction]` or `YYYY-MM-DDTHH:MM:SS[.fraction]`); `cypher_timestamp_nanos` retains at most nine fractional digits.

## SQLite built-ins required

Enable JSON1 and provide these functions (standard in the supported SQLite versions):

- `json`, `json_array`, `json_object`, `json_each`, `json_extract`, `json_array_length`, `json_group_array`, and `json_quote`.
- `char`, `instr`, `printf`, `rtrim`, `substr`, scalar `min`/`max`, and window `row_number`.

The renderer registers/uses the `CYPHER_ORD` collation for hidden JSON ordinal arrays. It compares decoded JSON arrays lexicographically; SQLite's default text ordering is not a substitute. Register it on every connection used to execute generated SQL.

## Registered SQL helper contract

SQLite has no native arrays, regular expressions, nanosecond timestamp arithmetic, or all of the scalar operations used by the declared profile. Register these scalar functions when generated SQL can call them. The reference registration (including argument handling and compact JSON encoding) is `register_helpers` in [`tools/sqlite_native_test.py`](tools/sqlite_native_test.py).

| SQL function | Signature and required behavior |
|---|---|
| `cypher_list_at` | `(json, integer) -> scalar or JSON text`; one-based positive index, negative index from end, out-of-range returns NULL. Compound values return JSON text. |
| `cypher_list_concat` | `(json, json) -> json`; concatenate two lists. |
| `cypher_list_join` | `(json, text) -> text`; join serialized text fragments in order. |
| `cypher_list_slice` | `(json, integer, integer) -> json`; one-based start and non-negative count. |
| `cypher_list_distinct`, `cypher_list_reverse` | `(json) -> json`; preserve first-occurrence order for distinct values and preserve element JSON types. |
| `cypher_range` | `(integer, integer, integer) -> json`; inclusive endpoints and either step direction; zero step raises an error carrying `CypherError:NumberOutOfRange`. |
| `cypher_split` | `(text, text) -> json`; return a JSON list of split text values. |
| `cypher_regex` | `(text, text) -> integer/boolean`; return whether the pattern matches. |
| `cypher_reverse` | `(text) -> text`; reverse text by Unicode code point. |
| `cypher_to_integer` | `(text) -> integer or NULL`; parse Cypher-style integer/decimal text and truncate a finite decimal toward zero. |
| `cypher_fail` | `(text) -> raises`; raise instead of returning when a generated checked operation fails. The argument is `CypherError:<code>`. |
| `cypher_floor`, `cypher_trunc` | `(real) -> integer`; floor and truncation toward zero. |
| `cypher_math_sign`, `cypher_math_ceil`, `cypher_math_sqrt`, `cypher_math_exp`, `cypher_math_log`, `cypher_math_log10`, `cypher_math_sin`, `cypher_math_cos`, `cypher_math_tan`, `cypher_math_asin`, `cypher_math_acos`, `cypher_math_atan`, `cypher_math_degrees`, `cypher_math_radians` | Each takes one REAL and implements the correspondingly named scalar operation; `log` is the natural logarithm. |
| `cypher_math_power`, `cypher_math_atan2` | `(real, real) -> real`; power and `atan2` (argument order is the emitted SQL order). |
| `cypher_pi`, `cypher_random` | `() -> real`; π and a value in `[0, 1)`. Random values are engine-generated and do not reproduce Lean's seeded random stream. |
| `cypher_epoch_date` | `(integer) -> ISO date text`; convert days since 1970-01-01 using proleptic Gregorian/astronomical years. |
| `cypher_epoch_days` | `(ISO date text) -> integer`; inverse of `cypher_epoch_date`. |
| `cypher_date_part` | `(part text, date text) -> integer`; support `YEAR`, `MONTH`, `DAY`, `QUARTER`, `DOY`, `WEEK`, `ISOYEAR`, and `ISODOW`. |
| `cypher_format_time` | `(integer nanoseconds) -> text`; local time formatted with Cypher's fractional-second trimming. |
| `cypher_format_zoned_time` | `(JSON [nanos, offset-seconds]) -> text`; local time plus Cypher offset. |
| `cypher_format_datetime` | `(JSON [epoch-days, nanos, offset-seconds, zone-id]) -> text`; use the zone-id order in `NativeTemporal.zones`. |
| `cypher_format_duration` | `(JSON [months, days, seconds, nanoseconds]) -> text`; Cypher ISO duration formatting. |
| `cypher_timestamp_nanos` | `(ISO local timestamp text) -> integer`; extract nanoseconds since midnight. |

SQLite reports exceptions raised by Python UDFs as generic user-defined-function errors; exact Cypher diagnostic-code parity is not provided by SQLite's callback API. The bundled Python implementations are executable reference helpers, not a substitute for validating an application's own numeric overflow, regex, collation, and error policies.

## Declared SQLite profile and exclusions

The shared portable renderer supports typed scalar values, JSON-backed lists and maps, list operations and comprehensions, three-valued list membership, `UNWIND`, `UNION ALL`, aggregates, `DISTINCT`, ordering and paging, supported date/localtime/localdatetime construction and truncation, and SQLite's recursive **deduplicated reachability used for `EXISTS`**. The recursive CTE uses `UNION` on the target's composite key, so cyclic graphs terminate; the CTE is correlated to the current source row and the existence result does not depend on CTE traversal order.

Full path/trail materialization (`recTrail`/`magicRecTrail`), arbitrary recursive-path ordering, optional-match joins, computed text parsing for temporals, and runtime datetime/time/duration construction or arithmetic remain outside this dialect profile. The renderer returns an explicit `unsupported in SQLite: ...` error for these IR shapes rather than emitting guessed or invalid SQL. Closed temporal expressions may be Lean-folded unless `--no-fold` is specified. `--no-fold` therefore rejects more temporal expressions by design.

Run the test suite and live SQLite execution checks with:

```sh
LEAN_CC=/usr/bin/clang LIBRARY_PATH="$(lean --print-prefix)/lib" lake build CypherLean
LEAN_CC=/usr/bin/clang LIBRARY_PATH="$(lean --print-prefix)/lib" lake exe cypher-tests
python3 tools/sqlite_native_test.py
```
