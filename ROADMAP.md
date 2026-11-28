# End-to-end correctness roadmap

Goal: three theorems that compose into one, covering what OrchidDB actually runs
on the mapped-SQL path.

| Theorem | Statement |
|---|---|
| `elaboration_correct` | Cypher AST → Graph IR preserves the meaning given by an independent Cypher semantics |
| `lowering_correct` | Graph IR → `Sql.Select` preserves meaning (today: `compile_verified`) |
| `optimization_correct` | `Sql.Select` → optimized `Sql.Select` preserves meaning |
| `end_to_end` | composition: Cypher query on the mapped graph = SQL on the tables |

Decisions (2026-11-27):
- Relational IR is cypher-lean's `Sql` IR. ProvSQL is not a dependency (the
  `../cypher-provsql` experiment stays a side project).
- Lean elaborates in production: Rust parses to an AST, Lean runs
  elaborate → lower → optimize → render.
- Source language: openCypher 9, read-only, faithful to the grammar. Desugaring
  that Rust's parser does today (IN, XOR, %, ^, indexing, slicing, chained
  comparisons, …) moves into the Lean elaborator so it is covered by the proof.
- Stays on Lean 4.19 with no dependencies.

## What "in full" means per theorem
- `elaboration_correct`: proved for every query the elaborator accepts, **plus**
  `elaboration_complete`: the elaborator accepts every well-scoped openCypher 9
  read-only query. Errors are part of the semantics (`Except`), so a query that
  fails at runtime must fail in both.
- `lowering_correct`: proved for every Graph IR plan the lowerer accepts. SQL
  without recursion cannot express unbounded variable-length paths, so lowering
  stays partial; coverage is tracked by completeness theorems per fragment.
- `optimization_correct`: soundness of a `RewritesTo` relation on `Sql.Select`;
  the optimizer emits derivations, so any rule set it uses is covered.

## Phases (each ends sorry-free and building)
1. **Spec**: `Cypher/Syntax` (faithful AST, JSON), `Cypher/Value` (null, bool,
   Int64 with overflow errors, float, string, list, map, node, relationship,
   path), `Cypher/Graph` (multi-label property graph), `Cypher/Semantics`
   (Francis et al. 2018 + openCypher 9 functions). Executable.
2. **Rust bridge + TCK**: Rust emits the Lean AST straight from the parse tree
   (no normalization); run the TCK against the Lean semantics and log
   disagreements. Temporal types come after the core passes.
3. **Graph IR widening**: `GVal` gets lists and maps of graph values; Graph IR
   gets constructors elaboration needs; repair the lowering proofs.
4. **Elaborator**: Lean `elaborate : Query → Except String Plan`, with
   `elaboration_correct` over mapped-shape graphs (`embed (graphOf m db)`) and
   `elaboration_complete`.
5. **Optimizer**: `RewritesTo`, rules (projection elimination, filter
   merge/swap, …), `optimization_correct`.
6. **Pipeline**: FFI entry point from AST JSON, `end_to_end`, switch the
   cypher-lean CLI, then OrchidDB's mapped engine.

## Status

**Phase 1–6 (2026-11-27): end-to-end verified pipeline built with zero `sorry`.**
- **Temporal types (Phase A):** `CypherLean/Cypher/Temporal.lean` models `Date`,
  `LocalTime`, `Time`, `LocalDateTime`, `DateTime`, and `Duration` with ISO-8601
  parsing/formatting, comparison/ordering, temporal property accessors, and
  arithmetic, wired into `Value`, `Graph`, `Functions`, and `Json`.
- **Graph IR & `Scalar` widening:** `ArithOp` (`mod`, `pow`), `Scalar` (`cypherEq`,
  `equiv`, `neg`, `strPred`, `evalFn`), and `GVal` (`gpath`, `list`, `map`)
  widened while keeping all existing lowering proofs green.
- **Elaborator & `elaboration_correct`:**
  - `CypherLean/Elaborate/Embed.lean`: `CypherScalar`, `embedGraph`, `ValRel`
    (exact float-bit correspondence, lists, maps, nodes, relationships).
  - `CypherLean/Elaborate/Expr.lean`: `elabExpr` + `elabExpr_correct`.
  - `CypherLean/Elaborate/Query.lean` & `CypherLean/Elaborate/Clauses.lean`:
    `elaborate : Cypher.Query → Except String GraphIR.Plan` (rejecting unsafe or
    unsupported queries with actionable diagnostics) and kernel-checked
    `elaboration_correct_match_where_return`, `elaboration_correct_return`, and
    `elaboration_correct_unionAll`.
- **Recursive SQL (`WITH RECURSIVE`) & unbounded trails:**
  - `CypherLean/Proof/Recursive.lean`: `Sql.RecQuery`, semi-naive `evalRecLoop` /
    `evalRecQuery`, `evalRecLoop_fixpoint`, `evalRecQuery_fixpoint`,
    `walksFrom_nil_of_gt_edges`, and `expandUnbounded_complete`.
- **Certified SQL Optimizer (`optimization_correct`):**
  - `CypherLean/Optimize/Rewrite.lean`: `RewritesTo`, `rewritesTo_sound`,
    derivation-emitting `optimize` / `optimizeSql`, `optimization_correct`, and
    `ResultContract_optimize`.
  - `CypherLean/Optimize/Decorrelate.lean` (`decorrelateSql_sound`) and
    `CypherLean/Optimize/CountDecorrelate.lean` (`countDecorrelate_sound`): LATERAL
    decorrelation, composed with the filter simplifier as `optimizeFor m` in
    `CypherLean/Optimize/Pipeline.lean` (`optimizeFor_correct`, `ResultContract_optimizeFor`).
- **End-to-End Composition & FFI (`end_to_end`):**
  - `CypherLean/Proof/EndToEnd.lean`: `compileOptimized_verified`, `compileCypher`,
    `end_to_end`, `end_to_end_match_where_return`, `end_to_end_return`.
  - `CypherLean/FFI.lean`: `orchid_lean_compile` runs `compileOptimized`;
    `orchid_lean_compile_cypher` runs `check → elaborate → lowerPlan → optimizeFor`.
- **Spec + TCK harness:**
  - `CypherLean/Cypher/{Syntax,Temporal,Value,Graph,Functions,Semantics,Check,Json,Run}.lean`.
  - Trust boundary: OrchidDB's ANTLR parser + parse-tree lowering
    (`orchiddb/src/language/cypher/parser`), then `src/cypherast.rs`.
  - Run: `make test` (proofs + native static lib + `cargo test --locked`), and
    `python3 tools/tck_spec.py` (needs `lark`, `json5`).

## Open questions
- Result order: the spec fixes graph iteration order and a stable ORDER BY, and
  theorems state list equality. If an elaboration step must reorder, relax to
  `List.Perm` outside ORDER BY.
- Procedures (`CALL`): semantics are parameterized by a procedure environment.
