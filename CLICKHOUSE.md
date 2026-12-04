# ClickHouse native SQL (experimental)

Select with `--dialect clickhouse`, or `(dialect "clickhouse")` in a compile
request. This uses the Lean portable renderer; no Rust implementation is changed.

The dialect supplies bracket arrays, `Array` types, named `Tuple` structs,
`tupleElement`, `arrayMap`/`arrayFilter`, zipped lambdas, checked scalar array
indexing, slicing, array aggregates, `groupArray`-based ordered collection,
ClickHouse string/conversion functions, and `Date32` calendar operations.
Local times retain integer nanoseconds. Literal local datetimes, zoned temporal
values, and durations use integer arrays; dates are represented by `Date32`.

## Limits

This is rendering support, **not a server-certified conformance profile**. The
Lean tests check SQL generation. A Docker smoke pass was also run against
ClickHouse 24.8.14.39; it is not a full semantic conformance suite.

* ClickHouse cannot represent `Nullable(Array(...))` or `Nullable(Tuple(...))`.
  Explicit null compound values, arrays of compound values, compound-valued map
  fields, and mixed-type values are rejected. Dynamic localdatetime construction,
  null localdatetimes, and stored timestamp-to-localdatetime conversion are also
  rejected until a validity-tag carrier is available.
* Operations whose correct result requires a runtime error are rejected rather
  than emitting a guarded `throwIf`. ClickHouse evaluates conditional branches
  eagerly in array lambdas, so runtime-checked date/localtime constructors,
  integer division/modulo, dynamic substring bounds, and runtime `range` are not
  in this profile. Constant-folded valid temporal literals remain supported.
* Dynamic date and localtime map constructors, localdatetime truncation, and
  temporal truncation adjustment maps are unsupported. Date/localtime truncation
  without runtime error checks is supported where its result stays in range;
  date `millennium`, `week`, and `weekyear` truncations are rejected because
  boundary dates can leave the `Date32` range.
* Recursive CTEs are disabled in this profile, even on newer servers with
  analyzer support. Variable-length trails and recursive reachability remain
  unsupported.
* Standalone UNWIND uses `arrayJoin`; correlated UNWIND/lateral arrays are rejected
  pending an `ARRAY JOIN` lowering. OPTIONAL MATCH and the other existing portable
  renderer restrictions still apply.
* The accepted `Date32` calendar profile is 1900–2299; out-of-range date,
  localdatetime, and datetime literals are rejected. Dynamic date constructors
  are unsupported rather than relying on server clamping.
* Float formatting uses `toDecimalString` (requires a sufficiently recent server).
  Wire JSON is emitted as String, not ClickHouse's experimental JSON type.
  Overflow behavior, empty-set aggregate edge cases beyond smoke coverage,
  regexp escaping, and heterogeneous/null compound semantics still need broader
  server conformance tests.

Validation commands:

```sh
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake build CypherLean cypher-tests cypher-lean
LEAN_CC=/usr/bin/clang LIBRARY_PATH=$(lean --print-prefix)/lib lake exe cypher-tests
```
