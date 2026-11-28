# cypher-lean

Formally verified compilation of read-only **openCypher 9** queries to relational **SQL IR** in **Lean 4.19** (zero external Lean dependencies, zero `sorry`, zero `axiom`), linked as a native static library into the OrchidDB Rust toolchain.

## Verified Architecture

`cypher-lean` proves semantic equivalence across three compiler stages and composes them into an end-to-end guarantee over any relational database satisfying the graph mapping's key discipline (`ValidDb m db`):

| Theorem | Module | Guarantee |
|---|---|---|
| `elaboration_correct` | `CypherLean/Elaborate/{Embed,Expr,Query,Clauses}.lean` | `Cypher.Query → GraphIR.Plan` preserves openCypher 9 semantics on `embedGraph G` (exact row-for-row `OutRowRel G` correspondence). |
| `lowerPlan_correct` / `compile_verified` | `CypherLean/Proof/{Plan,Output}.lean` | `GraphIR.Plan → Sql.Query` preserves Graph IR semantics on `graphOf m db` row-for-row with identical multiplicities and order, plus `ResultContract m q`. |
| `optimization_correct` | `CypherLean/Optimize/Rewrite.lean` | `Sql.Query → Sql.optimizeSql q` preserves SQL evaluation row-for-row (via a certified `RewritesTo` derivation) and preserves `ResultContract m`. |
| `end_to_end` | `CypherLean/Proof/EndToEnd.lean` | Composes all three stages: `Cypher.run` on `embedGraph (graphOf m db)` corresponds row-for-row to `Sql.evalQuery db sql'` on the final optimized SQL query. |

### Highlights

- **Independent openCypher 9 specification** (`CypherLean/Cypher/`): faithful read-only AST (`Syntax.lean`), openCypher 9 value domain including 64-bit overflow-checked integers, three-valued logic, `ORDER BY` total order, `DISTINCT`/grouping equivalence, temporal types (`Temporal.lean`: `Date`, `LocalTime`, `Time`, `LocalDateTime`, `DateTime`, `Duration`), structurally recursive clause semantics (`Semantics.lean`, in the style of Francis et al., 2018), and a static checker (`Check.lean`).
- **Recursive SQL & unbounded trails** (`CypherLean/Proof/Recursive.lean`): models PostgreSQL `WITH RECURSIVE` semi-naive evaluation (`Sql.RecQuery`), proves fixpoint termination (`evalRecLoop_fixpoint`, `evalRecQuery_fixpoint`), and proves finite-graph trail length bounds (`walksFrom_nil_of_gt_edges`, `expandUnbounded_complete`).
- **Certified SQL optimizer** (`CypherLean/Optimize/Rewrite.lean`): inductive `RewritesTo` relation, `rewritesTo_sound`, derivation-emitting `optimize`, and `ResultContract_optimize`.
- **Error-free compilation**: unsupported or potentially erroring queries are rejected with clear diagnostics so users can rewrite them safely.
- **Native FFI** (`CypherLean/FFI.lean`):
  - `orchid_lean_compile`: Graph IR JSON → verified lowering → certified SQL optimizer → SQL IR JSON.
  - `orchid_lean_compile_cypher`: Cypher AST JSON → static check → elaborate → lower → optimize → SQL IR JSON.
  - `orchid_lean_spec`: executable openCypher 9 specification server for TCK conformance testing.

## Repository Layout

- `CypherLean/Cypher/` — openCypher 9 AST, value domain, temporal types, property graph model, scalar/aggregate functions, formal semantics, static checker, JSON wire format.
- `CypherLean/Elaborate/` — graph embedding (`Embed.lean`), expression elaboration + proof (`Expr.lean`), query & clause elaboration + proofs (`Query.lean`, `Clauses.lean`).
- `CypherLean/GraphIR.lean`, `GraphSemantics.lean`, `Mapping.lean`, `Sql.lean`, `Lower.lean`, `Output.lean` — Graph IR, mapped property graph semantics, positional SQL IR, lowerer, and static output contract checker.
- `CypherLean/Optimize/` — `RewritesTo` relation, soundness proof, and certified SQL optimizer (`Rewrite.lean`).
- `CypherLean/Proof/` — lowering proofs (`Plan.lean`, `Output.lean`, `Hop.lean`, `Optional.lean`, `Aggregate.lean`, `VarHop.lean`, `Unwind.lean`, etc.), recursive SQL fixpoint/trail-bound proofs (`Recursive.lean`), and end-to-end composition (`EndToEnd.lean`).
- `src/`, `tests/` — Rust CLI, FFI bridge to `libCypherLean`, and integration tests (`tests/cli.rs`).
- `tools/tck_spec.py` — openCypher TCK runner against the Lean specification (`--spec-server`).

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

The Lean proofs cover everything from the openCypher AST (`Cypher.Query`) through Graph IR, SQL IR, and SQL optimization. Outside the proof boundary are OrchidDB's ANTLR parser and parse-tree-to-AST frontend (`src/cypherast.rs`), the C FFI marshaling, and PostgreSQL's agreement with the `Scalar` operations. See [ROADMAP.md](ROADMAP.md) for details.
