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

## Candidate future proofs

- **Carry correctness through an optional match and an aggregate.** Start with `MATCH (p:Person) OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee) RETURN p.id AS id, count(e.name) AS n`. Prove that Cypher and optimized SQL IR form the same groups and count the same non-null names. A person with no match contributes a null-padded row, two matching edges to the same named employee contribute twice, and people with the same projected ID belong to the same group. Compose the clause proofs so the end-to-end theorem follows directly from successful compilation and the mapping assumptions.
- **Characterize a fragment that always compiles.** Start with a labeled node scan, one directed edge, and a projection of mapped scalar properties. State sufficient conditions on endpoint labels, key columns, property types, and output aliases. Then prove that *every* query satisfying those conditions compiles. Paired with correctness, this tells a caller both when translation will succeed and what the result means.
- **Prove which result orders a client can observe.** For an unordered query, compare bags so every duplicate counts. For `ORDER BY`, characterize the permitted permutations within ties. Prove that when the sort keys determine a unique order, applying `SKIP` and `LIMIT` on either side selects the same sequence. This connects the evaluator’s list semantics to a contract a SQL client can rely on.
- **Connect mapped keys to database constraints.** For a mapping backed by ordinary node and edge tables, prove that specified primary keys, non-null endpoint columns, and composite foreign keys imply the key and referential-integrity hypotheses used by the graph proofs. For a multi-tenant schema, the argument must match the whole `(tenant, id)` key at each endpoint.
- **Extend equivalence through PostgreSQL rendering.** Begin with scans, projections, equality filters, and joins over a stated set of scalar types. Give the emitted SQL constructs a PostgreSQL semantics and prove that decoding their result yields the rows of the SQL IR evaluator under the ordering contract above. A first case is an optional hop whose target predicate belongs in `LEFT JOIN … ON`: the rendered statement must retain the source row when every target fails the predicate.

## Candidate optimization proofs

Each candidate pairs a cheaper relational plan with the condition that makes it equivalent. A rule can join the verified optimizer once its proof preserves the result rows, their multiplicities, the required order, and the output contract.

| Candidate | Example rewrite | What to prove |
|---|---|---|
| Eliminate a redundant endpoint join | For `MATCH (p:Person)-[:KNOWS]->(e:Employee) RETURN e.id AS id`, read the employee ID from the edge’s foreign key and omit the join to employees. | Every surviving edge refers to exactly one employee on the full composite key. The projected value equals the referenced key component, and the query uses no other employee properties or filters. Parallel edges still produce separate rows. |
| Remove an unused optional branch | For `MATCH (p:Person) OPTIONAL MATCH (p)-[:HAS_PROFILE]->(x:Profile) RETURN p.name AS name`, scan only people if each person can match at most one profile. | With zero matches, null padding contributes one row. With one match, projection contributes that same row. The cardinality bound must cover matching edges as well as target nodes, since two edges would duplicate the name. |
| Convert a filtered outer join to an inner join | After an optional employee match, `WITH p, e WHERE e.name IS NOT NULL` lets SQL use an inner join. | The downstream predicate rejects every null-padded row under three-valued logic. A predicate inside the optional pattern has different scope and must still preserve an unmatched person. |
| Evaluate existence as a semijoin | For `WHERE EXISTS { MATCH (p)-[:KNOWS]->(:Employee) }`, stop searching for each person after the first witness. | A source row survives exactly when the correlated pattern has a match. Multiple witnesses contribute one decision, and repeated source rows each retain their own decision and position. |
| Prune columns through a subquery | If an outer query reads only an employee name, carry just that value and the columns still needed by inner operators. | Track dependencies through join keys, filters, grouping, and sorting. In particular, dropping an ID before `DISTINCT` can merge two employees with the same name even when the outer query never displays the ID. |
| Push a row limit into ordered union branches | For two branches combined with `UNION ALL`, take the first `k` rows of each under the final ordering, then merge and take the first `k` overall. | Under a common total ordering with a unique tie-breaker, every discarded row already has at least `k` predecessors in its own branch. For `SKIP s LIMIT k`, retain `s + k` rows per branch and apply the offset only after the merge. |

### Proving endpoint join elimination from a foreign key

In the `KNOWS` example above, the mapping pairs `links.(tenant, employee_id)` with `employees.(tenant, id)`. Prove a lemma for one link row first. Referential integrity supplies an employee matching both key components, and node-key uniqueness makes that employee unique. Projecting `employees.id` therefore yields exactly one copy of `links.employee_id` for that link. Applying the lemma to each link preserves duplicate results when several links reach the same employee. [Example mapping](examples/mapping.json)

The compiler theorem assumes `ValidDb`, which supplies uniqueness. A candidate optimizer rule would also carry evidence of the target-existence condition for the specific foreign key it uses. Lean’s `RefIntegrity` already implies that condition. It matters even when the query reads only the ID: a dangling link would contribute an extra row if the join were removed. [Key discipline](CypherLean/Mapping.lean) · [Referential integrity](CypherLean/Proof/WellFormed.lean) · [Compiler theorem](CypherLean/Proof/EndToEnd.lean)

## Possible graph optimizations

- **Start with reachability for recursive `EXISTS`.** For two bound nodes, consider `EXISTS { MATCH (a)-[:R*1..]->(b) }` with no path-dependent predicates. Prove that a recursive SQL query seeded with the one-hop neighbors of `a`, deduplicating reached node keys with `UNION`, gives the same Boolean answer as enumerating edge-distinct trails. For distinct endpoints, a shortest witness never repeats a node. When `a = b`, a positive-length witness requires a cycle back to the origin, which is why the seed starts one hop out. This would let SQL explore a shared destination once even when many routes reach it.
- **Omit visited-edge history on directed acyclic traversals.** If a rank strictly increases on every traversed edge, a directed walk cannot revisit a node or reuse an edge. Prove that removing the visited-edge array and membership check from the recursive SQL preserves every emitted trail. Keep `UNION ALL` so parallel edges and distinct routes to the same node retain their multiplicities.
- **Infer graph cardinality bounds from relational keys.** Prove that a uniqueness constraint on a relationship table’s full source key, together with a unique target lookup, gives each source at most one outgoing match for that relationship type. Such a theorem would let the compiler apply the optional-branch elimination above directly from schema evidence. A unique source–target pair alone still permits one source to reach several targets.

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
