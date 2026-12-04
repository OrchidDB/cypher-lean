# ClickHouse native SQL (experimental)

Select with `--dialect clickhouse`, or `(dialect "clickhouse")` in a compile
request. This uses the Lean portable renderer; no Rust implementation is changed.

The dialect supplies bracket arrays, `Array` types, named `Tuple` structs,
`tupleElement`, `arrayMap`/`arrayFilter`, zipped lambdas, array indexing/slicing,
array aggregates, `groupArray`-based ordered collection, `throwIf` errors,
ClickHouse string/conversion functions, and `Date32` calendar operations.
Local times retain integer nanoseconds; literal local datetimes retain day/nanosecond
pairs. Stored DateTime64 timestamps are interpreted in UTC.

## Limits

This is rendering support, **not a server-certified conformance profile**. The
Lean tests check SQL generation, not execution against ClickHouse.

* ClickHouse cannot represent `Nullable(Array(...))` or `Nullable(Tuple(...))`.
  Explicit null compound values and compound-valued runtime errors are rejected.
  Other shared expressions that conditionally produce null compounds (for example
  list concatenation/slicing, mixed-value coercion, and dynamic local datetimes)
  still need a validity-tag carrier before they can be relied on in ClickHouse.
  In particular, runtime `range` currently rejects its compound-valued error arm.
* Recursive CTEs are disabled in this profile, even on newer servers with analyzer
  support. Variable-length trails and recursive reachability remain unsupported.
* Standalone UNWIND uses `arrayJoin`; correlated UNWIND/lateral arrays are rejected
  pending an `ARRAY JOIN` lowering. OPTIONAL MATCH and the other existing portable
  renderer restrictions still apply.
* Date32's supported calendar range (1900–2299) is narrower than Cypher's. Inputs
  outside it are not supported; server date conversions may clamp them.
* Runtime errors use `throwIf` with `CypherError:` messages. ClickHouse constant
  folding and short-circuit settings can affect error timing. Eager evaluation,
  overflow, empty-set aggregates, Unicode string operations, regexp escaping,
  and heterogeneous/null compound semantics need server conformance tests.
* Float formatting uses `toDecimalString` (requires a sufficiently recent server).
  Wire JSON is emitted as String, not ClickHouse's experimental JSON type.

Validation commands:

```sh
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake build CypherLean cypher-tests cypher-lean
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake exe cypher-tests
```
