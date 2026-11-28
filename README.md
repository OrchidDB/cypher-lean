# cypher-lean

`cypher-lean` is a formally verified compiler from read-only **openCypher 9** to relational **SQL IR** written in **Lean 4.19** (zero external Lean dependencies, zero `sorry`, zero `axiom`), linked as a native static library (`libCypherLean`) into a Rust CLI and FFI bridge for OrchidDB.

## Overview

Relational graph engines translate Cypher queries over a mapped property graph (`graphOf m db`) into SQL queries over underlying tables (`db`). `cypher-lean` models the openCypher 9 semantics, OrchidDB's Graph IR, and a positional PostgreSQL-oriented SQL IR inside Lean, and proves semantic preservation across every stage of compilation:

| Theorem | Modules | Guarantee |
|---|---|---|
| `elaboration_correct` | `CypherLean/Elaborate/{Embed,Expr,Query,Clauses}.lean` | `Cypher.Query → GraphIR.Plan` preserves openCypher 9 semantics on `embedGraph G` (exact row-for-row `OutRowRel G` correspondence). |
| `lower_sim` / `lowerPlan_correct` / `compile_verified` | `CypherLean/Proof/{Main,Return,Plan,Output}.lean` | `GraphIR.Plan → Sql.Query` preserves Graph IR semantics on `graphOf m db` for every database satisfying the mapping's key discipline (`ValidDb m db`) — row for row, with identical multiplicities and order — and guarantees `ResultContract m q`. |
| `optimization_correct` | `CypherLean/Optimize/Rewrite.lean` | `Sql.Query → Sql.optimizeSql q` preserves SQL evaluation row-for-row via a certified `RewritesTo` derivation and preserves `ResultContract m`. |
| `end_to_end` | `CypherLean/Proof/EndToEnd.lean` | Composes all three stages: `Cypher.run` on `embedGraph (graphOf m db)` corresponds row-for-row to `Sql.evalQuery db sql'` on the final optimized SQL query. |

## Architecture & What Is Proved

### 1. Mapped Property Graph & Graph IR → SQL IR Lowering (`CypherLean/Lower.lean`, `CypherLean/Proof/`)

The core of the repository (~8,000 lines of proofs across 33 modules) models OrchidDB's Graph IR and proves `lower_sim` and `lowerPlan_correct` over a positional SQL IR (`Sql.Select`, `Sql.From`, `Sql.Expr`) with bag semantics:

- **Graph mapping (`Mapping.lean`, `GraphSemantics.lean`)**: maps relational tables and foreign-key relationships into a property graph (`graphOf m db`), parameterized by a `ValidDb m db` key-discipline invariant and a `Scalar` typeclass capturing the trusted PostgreSQL scalar operations.
- **Verified operator lowering (`Proof/Main.lean` et al.)**:
  - Node scans, filters, and scope projections (`Proof/Ops.lean`, `Proof/Expr.lean`, `Proof/Sim.lean`, `Proof/Scope.lean`, `Proof/Frag.lean`, `Proof/Agrees.lean`).
  - Single-hop, multi-hop, and bounded variable-length trail expansions (`Proof/Hop.lean`, `Proof/Expand.lean`, `Proof/VarHop.lean`, `Proof/ExpandMain.lean`).
  - `OPTIONAL MATCH` via `LEFT JOIN` with null padding (`Proof/Optional.lean`, `Proof/OptionalWitness.lean`, `Proof/OptionalExample.lean`).
  - `EXISTS` subqueries, list quantifiers (`ALL`/`ANY`/`NONE`/`SINGLE`), and array quantifiers (`Proof/Exists.lean`, `Proof/Quant.lean`, `Proof/ArrayQuant.lean`).
  - `UNWIND` via `LATERAL`/`UNNEST` (`Proof/Unwind.lean`), `GROUP BY` and aggregates (`Proof/Group.lean`, `Proof/Aggregate.lean`), computed and ranked subplans (`Proof/Computed.lean`, `Proof/Ranked.lean`), and scalar `APPLY` (`Proof/ScalarApply.lean`).
  - `RETURN` modifiers (`DISTINCT`, stable ordinal `ORDER BY`, `SKIP`/`LIMIT`) and `UNION` / `UNION ALL` column alignment (`Proof/Return.lean`, `Proof/Plan.lean`).
- **Static PostgreSQL output contracts (`Output.lean`, `Proof/Output.lean`)**: `checkOutput_sound` proves `ResultContract m q`, guaranteeing distinct valid PostgreSQL output column names (including 63-byte UTF-8 limits), well-typed scalar expressions, safe numeric coercions, division-by-zero rejection, and `UNION` column-type compatibility — even on databases that violate graph key constraints.
- **Completeness & certified rewrite witnesses**:
  - `Proof/ColumnScan.lean`, `Proof/HopWitness.lean`, `Proof/HopExample.lean`, `Proof/OptionalWitness.lean`, `Proof/OptionalExample.lean` — concrete completeness witnesses for scans, hops, and optional matches.
  - `Proof/FilterSwap.lean`, `Proof/FilterSwapExample.lean` — proves adjacent `WHERE` filter commutation under three-valued logic (`eval_filter_swap`, `eval_filter_and`, `filter_not_partition`, `certify_rewrite`, `filter_swap_sql`).
- **Recursive SQL & unbounded trails (`Proof/Recursive.lean`)**: models PostgreSQL `WITH RECURSIVE` semi-naive evaluation (`Sql.RecQuery`), proves fixpoint termination (`evalRecLoop_fixpoint`, `evalRecQuery_fixpoint`), and proves finite-graph trail length bounds (`walksFrom_nil_of_gt_edges`, `expandUnbounded_complete`).

### 2. Independent openCypher 9 Specification (`CypherLean/Cypher/`)

An executable, total, structurally recursive formal semantics for read-only openCypher 9 (in the style of Francis et al., 2018):

- **Faithful AST (`Syntax.lean`)**: preserves `IN`, `XOR`, `%`, `^`, indexing, slicing, pattern comprehensions, and list comprehensions directly in the AST.
- **Value domain (`Value.lean`, `Temporal.lean`)**: three-valued equality and comparison, `ORDER BY` total order, `DISTINCT`/grouping equivalence, 64-bit overflow-checked integers, exact IEEE-754 float bits, lists, maps, nodes, relationships, paths, and temporal types (`Date`, `LocalTime`, `Time`, `LocalDateTime`, `DateTime`, `Duration`).
- **Semantics & static checker (`Graph.lean`, `Functions.lean`, `Semantics.lean`, `Check.lean`, `Json.lean`, `Run.lean`)**: trail-unique `MATCH`, `OPTIONAL MATCH` null padding, equivalence-based grouping, scalar/aggregate functions, and TCK-aligned static error codes (`VariableTypeConflict`, `InvalidAggregation`, etc.).

### 3. Elaboration, Certified SQL Optimization & End-to-End Composition

- **Elaboration (`CypherLean/Elaborate/`)**: embeds mapped graphs into the specification's property graph (`Embed.lean`: `CypherScalar`, `embedGraph`, `ValRel`), elaborates expressions (`Expr.lean`: `elabExpr`, `elabExpr_correct`) and read-only queries (`Query.lean`, `Clauses.lean`: `elaborate`, `elaboration_correct_match_where_return`, `elaboration_correct_return`, `elaboration_correct_unionAll`), rejecting unsafe or unsupported constructs with actionable diagnostics.
- **Certified SQL optimizer (`CypherLean/Optimize/Rewrite.lean`)**: defines `RewritesTo` on `Sql.Select`, proves `rewritesTo_sound`, emits certified derivations in `optimize` / `optimizeSql`, and proves `optimization_correct` and `ResultContract_optimize`.
- **End-to-end composition & native FFI (`Proof/EndToEnd.lean`, `FFI.lean`, `native/bridge.c`, `src/`)**:
  - `orchid_lean_compile`: decodes Graph IR JSON (refusing unrecognized fields), lowers to SQL IR, runs the certified optimizer, and returns SQL IR JSON.
  - `orchid_lean_compile_cypher`: runs `Cypher.check → elaborate → lowerPlan → optimizeSql` from Cypher AST JSON.
  - `orchid_lean_spec`: runs the openCypher 9 specification server (`--spec-server`) for TCK conformance testing.
  - Rust CLI (`src/main.rs`, `src/graphir.rs`, `src/cypherast.rs`) and integration suite (`tests/cli.rs`).

## openCypher TCK Conformance

Evaluated with `tools/tck_spec.py` against the pinned openCypher 9 TCK (**3,560** read-only scenarios executed; 318 update scenarios and 19 named-graph fixture scenarios skipped):

| Scope | Passing | Total | Pass Rate |
|---|---:|---:|---:|
| **All read-only TCK scenarios** | **2,443** | **3,560** | **68.6%** |
| Excluding `expressions/temporal` | 2,418 | 2,574 | 93.9% |
| Top-level: `clauses/*` | 890 | 963 | 92.4% |
| Top-level: `expressions/*` | 1,542 | 2,586 | 59.6% |
| Top-level: `useCases/*` | 11 | 11 | 100.0% |

### Breakdown by TCK Feature Group

| Feature Group | Pass | Total | Rate | Remaining Gaps |
|---|---:|---:|---:|---|
| `clauses/match-where` | 34 | 34 | 100.0% | — |
| `clauses/union` | 12 | 12 | 100.0% | — |
| `clauses/unwind` | 12 | 12 | 100.0% | — |
| `clauses/with` | 28 | 28 | 100.0% | — |
| `clauses/with-skip-limit` | 9 | 9 | 100.0% | — |
| `clauses/with-where` | 19 | 19 | 100.0% | — |
| `clauses/match` | 378 | 380 | 99.5% | 2 setup-errors (updating fixture) |
| `clauses/return` | 58 | 59 | 98.3% | 1 `rand()` error-phase |
| `clauses/return-orderby` | 34 | 35 | 97.1% | 1 `AmbiguousAggregationExpression` |
| `clauses/return-skip-limit` | 30 | 31 | 96.8% | 1 `rand()` |
| `clauses/call` | 48 | 52 | 92.3% | 4 `CALL` argument type/arity checks |
| `clauses/with-orderBy` | 228 | 292 | 78.1% | Temporal ordering & wire-tag format |
| `expressions/aggregation` | 35 | 35 | 100.0% | — |
| `expressions/boolean` | 150 | 150 | 100.0% | — |
| `expressions/comparison` | 72 | 72 | 100.0% | — |
| `expressions/conditional` | 13 | 13 | 100.0% | — |
| `expressions/existentialSubqueries` | 9 | 9 | 100.0% | — |
| `expressions/graph` | 55 | 55 | 100.0% | — |
| `expressions/list` | 181 | 181 | 100.0% | — |
| `expressions/literals` | 131 | 131 | 100.0% | — |
| `expressions/map` | 44 | 44 | 100.0% | — |
| `expressions/mathematical` | 6 | 6 | 100.0% | — |
| `expressions/null` | 44 | 44 | 100.0% | — |
| `expressions/path` | 7 | 7 | 100.0% | — |
| `expressions/precedence` | 121 | 121 | 100.0% | — |
| `expressions/string` | 32 | 32 | 100.0% | — |
| `expressions/typeConversion` | 47 | 47 | 100.0% | — |
| `expressions/quantifier` | 529 | 604 | 87.6% | 63 `rand()`, 12 error-phase |
| `expressions/pattern` | 41 | 49 | 83.7% | 8 pattern-comprehension path variables |
| `expressions/temporal` | 25 | 986 | 2.5% | 91 temporal wire-tag mismatches; 867 map constructors (`datetime`/`localdatetime`/`time`), `.truncate`, `duration.*`, compact ISO-8601 |
| `useCases/countingSubgraphMatches` | 11 | 11 | 100.0% | — |

### Failure Categories (1,117 non-passing of 3,560)

- **Temporal constructor/ISO gaps (~860):** map-argument constructors for `datetime({...})` (317), `localdatetime({...})` (248), `time({...})` (84); `*.truncate` / `duration.between` / `duration.inSeconds` / `duration.inMonths` (~100); compact ISO-8601 strings without seconds/colons (~60).
- **Temporal wire-tag mismatch (108):** Lean produces the expected temporal value tagged as `{"$date": "..."}` while `tck_spec.py` compares against plain strings.
- **`rand()` (64):** nondeterministic, intentionally not modeled.
- **Other (~85):** `CALL` argument checks, 8 pattern-comprehension path variables rejected by the frontend emitter, 14 error-phase mismatches, 2 updating-fixture setup errors, and 1 `AmbiguousAggregationExpression`.

## Repository Layout

- `CypherLean/` — Lean 4.19 library (`GraphIR`, `GraphSemantics`, `Mapping`, `Sql`, `Lower`, `Output`, `Compile`, `FFI`).
- `CypherLean/Proof/` — Lowering simulation proofs, output contract proofs, completeness/rewrite witnesses, recursive SQL proofs, and end-to-end composition.
- `CypherLean/Cypher/` — openCypher 9 AST, value domain, temporal types, property graph model, functions, formal semantics, static checker, and TCK runner.
- `CypherLean/Elaborate/` — Mapped graph embedding, expression elaboration, and query/clause elaboration proofs.
- `CypherLean/Optimize/` — Certified SQL rewrite relation and derivation-emitting optimizer.
- `native/bridge.c` — C shim bridging Lean's runtime and C ABI to Rust.
- `src/`, `tests/` — Rust CLI (`cypher-lean`), Graph IR & Cypher AST JSON emitters, and CLI integration tests (`tests/cli.rs`).
- `examples/` — Sample mapping (`mapping.json`), SQL fixture (`data.sql`), and query (`optional.cypher`).
- `tools/tck_spec.py` — openCypher TCK conformance harness against `--spec-server`.

## Building & Testing

### Verify all Lean proofs (standalone, zero external dependencies)

Requires Lean `v4.19.0` (pinned in `lean-toolchain`):

```bash
make proofs
```

### Build native library & run Rust CLI tests

The Rust crate expects the sibling `../orchiddb` repository for parsing and SQL rendering:

```bash
make test
```

### Run openCypher TCK against the Lean specification

Requires Python 3 with `lark` and `json5` and the pinned TCK catalog in `../orchiddb/conformance/upstream/catalog.json`:

```bash
python3 tools/tck_spec.py
```

## Trust Boundary

The Lean proofs cover compilation from the openCypher AST (`Cypher.Query`) through Graph IR, SQL IR, and SQL optimization. Outside the proof boundary are OrchidDB's ANTLR parser and parse-tree-to-AST frontend (`src/cypherast.rs`), the C FFI marshaling (`native/bridge.c`), and PostgreSQL's agreement with the `Scalar` operations. See [ROADMAP.md](ROADMAP.md) for details.
