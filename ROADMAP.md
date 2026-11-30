# End-to-end correctness roadmap

Goal: three theorems that compose into one, covering what OrchidDB actually runs
on the mapped-SQL path.

| Theorem | Statement |
|---|---|
| `elaboration_correct` | Cypher AST → Graph IR preserves the meaning given by an independent Cypher semantics |
| `lowering_correct` | Graph IR → `Sql.Select` preserves meaning (`compile_verified` / `lowerPlan_correct`) |
| `optimization_correct` | `Sql.Select` → optimized `Sql.Select` preserves meaning (`optimizeFor_correct`) |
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
- `optimization_correct`: soundness of the SQL optimization pipeline
  (`RewritesTo` derivations + verified pass composition in `optimizeFor`);
  every rule in the pipeline is covered.

---

## Completed (zero `sorry`)

- **OpenCypher 9 executable spec & TCK conformance:**
  `CypherLean/Cypher/{Syntax,Temporal,Value,Graph,Functions,Semantics,Check,Json,Run}.lean`
  including full ISO-8601 temporal types (`Date`, `LocalTime`, `Time`,
  `LocalDateTime`, `DateTime`, `Duration`). Passes **3,515 / 3,515 (100.0%)**
  deterministic read-only openCypher 9 TCK scenarios (`tools/tck_spec.py`).
- **Validated mappings ⇒ well-formed graphs:**
  `CypherLean/Proof/WellFormed.lean` defines `validateMapping`, `RefIntegrity`,
  `PGraph.WellFormed`, and `Cypher.Graph.WellFormed`, proving
  `graphOf_uniqueNodeKeys`, `graphOf_wellFormed`, and
  `validatedMapping_embedGraph_wellFormed`.
- **Graph IR widening & lowering (`lowering_correct`):**
  Widened `Scalar`, `ArithOp`, `GVal` (paths, lists, maps), and recursive SQL
  (`Sql.RecQuery` / `Sql.Item.recTrail`, `evalRecLoop_fixpoint`,
  `expandUnbounded_complete`). `compile_verified` and `lowerPlan_correct` cover
  the full lowered fragment, plus `Completeness.lean` (`optionalHop_lowers`).
- **Certified SQL optimization pipeline (`CypherLean/Optimize/Pipeline.lean`):**
  `optimizeFor_correct` and `ResultContract_optimizeFor` compose:
  - `CountDecorrelate.lean` (`countDecorrelate_sound`): correlated `COUNT` → grouped `LEFT JOIN`
  - `PullupDecorrelate.lean` (`pullupDecorrelate_sound`): correlated `LATERAL` filter pull-up
  - `UnionPullup.lean` (`unionPullup_sound`): `UNION ALL LATERAL` decorrelation & ancestor filter lifting
  - `RecPushdown.lean` (`recPushdown_sound`): invariant predicate pushdown across `WITH RECURSIVE`
  - `Decorrelate.lean` (`decorrelateSql_sound`): uncorrelated `LATERAL` → derived tables
  - `MagicSets.lean` (`magicSets_sound`): set-at-a-time magic seeding for `WITH RECURSIVE`
  - `JoinElim.lean` (`joinElim_sound`): redundant PK–FK endpoint join elimination under `ValidDb` + `RefIntegrity`
  - `OuterToInner.lean` (`outerToInner_sound`): `LEFT JOIN` → inner join when a downstream `WHERE` predicate rejects null-padded rows
  - `ExistsSemijoin.lean` (`existsSemijoin_sound`): first-witness `EXISTS` evaluation (`LIMIT 1`, drops redundant `DISTINCT` / `ORDER BY`)
  - `Rewrite.lean` (`optimization_correct`): derivation-emitting filter simplifier
  - Plus `InnerJoin.lean` (inner join predicate placement during JSON serialization) and `RecTrailReduce.lean` (fixed-point reduction theorems: trail finiteness, disjoint-endpoint elimination, bounded-depth DAG reduction).
- **Proved rewrites not yet wired into `optimizeFor`:**
  - `OptionalElim.lean`: `cardAtMostOne_of_uniqueKeys` (unique relationship source key + unique target key ⇒ at most one optional match) and `evalSelect_drop_unused_leftJoin` (drop an unread `LEFT JOIN` under that bound)
  - `RecTrailReduce.lean`: `evalRecTrail_eq_noHist_of_dag` (omit visited-edge history when a rank strictly increases along edges) and `exists_trail_iff_reachable` (trail existence = `UNION`-deduplicated reachability)
  - `HistoryElide.lean`: `expandRow_elideHistory` / `expandRow_twoHop_elideHistory`, the soundness argument for `graphir::elide_disjoint_match_histories`
- **Lean frontend in the CLI:** `orchid_lean_compile_cypher` is exposed through
  `native/bridge.c` and selectable with `cypher-lean --lean-frontend`.
- **Compile-success guarantee:** `Proof/Completeness.lean` (`optionalHop_lowers`,
  `compileCypher_complete_hop`).
- **Elaboration & end-to-end composition (`CypherLean/Elaborate/`, `CypherLean/Proof/EndToEnd.lean`):**
  `elaborate : Cypher.Query → Except String GraphIR.Plan` and `compileCypher`
  (exported as `orchid_lean_compile_cypher`), with kernel-checked end-to-end
  theorems:
  - `end_to_end` (general composition schema)
  - `end_to_end_return`
  - `end_to_end_match_where_return`
  - `end_to_end_match_hop_where_return` (directed `->` and `<-`, named & anonymous relationships)
  - `end_to_end_unwind_return` and `end_to_end_unionAll`
- **PostgreSQL lowering & differential testing:**
  `src/sqlrender.rs` lowers optimized SQL IR to PostgreSQL (JSONB boxing, list
  ops, maps, `collectDistinct`, temporal lowering, UDFs, table functions,
  dependent window tables). 34/34 differential tests match `specRun` row-for-row;
  1,412 TCK scenarios pass end-to-end on local PostgreSQL.

---

## Next priorities

### 1. Close the production frontend trust gap
By default `src/main.rs` still compiles through OrchidDB's Rust frontend
(`prepare` → `src/graphir.rs` → `orchid_lean_compile`); the verified path is
opt-in via `--lean-frontend`.
- **Make `--lean-frontend` the default** once it is differentially tested
  against the Rust frontend and PostgreSQL on real workloads.
- **Move unverified Rust Graph IR rewrites into Lean:**
  `graphir::elide_disjoint_match_histories` (soundness proved in
  `HistoryElide.lean`, but still executed in Rust) and `src/comprehension.rs`
  transform Graph IR outside Lean. Run them inside the verified pipeline (or
  handle them in `Elaborate`).
- **Extend `CypherLean/Elaborate/` to production feature parity:**
  anonymous pattern nodes, path variable bindings, `EXISTS { ... }` subqueries,
  list comprehensions, `WITH` chaining, and mapping-declared UDFs / table
  functions / dependent window tables.

### 2. Widen `elaboration_correct`, `end_to_end`, and completeness
- **Carry correctness through `OPTIONAL MATCH` and aggregation:** start with
  `MATCH (p:Person) OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee) RETURN p.id AS id, count(e.name) AS n`.
  Prove that Cypher and optimized SQL IR form the same groups and count the
  same non-null names (null-padded rows for unmatched sources, duplicate
  contributions for parallel edges, grouping by projected keys), and compose
  into `end_to_end`.
- **Cover the remaining core clauses:** multi-hop chains, undirected hops,
  variable-length trails (`*1..`), `WITH`, `DISTINCT`, `ORDER BY`, and
  `EXISTS { ... }`, working toward a general `elaboration_correct` over all
  queries `elaborate` accepts (including error preservation on `Except.error`).
- **Widen the compile-success guarantee** beyond `compileCypher_complete_hop`
  to the same clauses as they gain `end_to_end` theorems.

### 3. Next verified SQL & graph optimizations
Each rule joins `optimizeFor` once its proof preserves result rows,
multiplicities, required order, and `ResultContract`.
- **Wire the proved rewrites into `optimizeFor`:** optional-branch elimination
  (`OptionalElim.lean`, with schema evidence for the cardinality bound),
  history-free DAG trails, and `UNION`-deduplicated reachability for recursive
  `EXISTS` (`RecTrailReduce.lean`). Each needs a syntactic pass plus a
  checker that establishes its side conditions.

| Candidate | Example rewrite | What to prove |
|---|---|---|
| Prune columns through a subquery | If an outer query reads only an employee name, carry just that value and the columns still needed by inner operators. | Track dependencies through join keys, filters, grouping, and sorting. Dropping an ID before `DISTINCT` can merge two employees with the same name even when the outer query never displays the ID. |
| Push a row limit into ordered union branches | For two branches combined with `UNION ALL`, take the first `k` rows of each under the final ordering, then merge and take the first `k` overall. | Under a common total ordering with a unique tie-breaker, every discarded row already has at least `k` predecessors in its own branch. For `SKIP s LIMIT k`, retain `s + k` rows per branch and apply the offset only after the merge. |

### 4. Ordering contract, database constraints, & PostgreSQL parity
- **Close remaining PostgreSQL TCK gaps:** fix the remaining non-temporal
  PostgreSQL TCK failures (currently 1 `pg_err` and 20 `pg_diff`), then
  address temporal precision/timezone alignment where PostgreSQL's microsecond
  timestamps differ from openCypher's nanosecond spec.
- **Prove which result orders a client can observe:** for an unordered query,
  compare bags (`List.Perm`) so every duplicate counts. For `ORDER BY`,
  characterize permitted permutations within ties and prove that when sort keys
  determine a unique order, `SKIP` and `LIMIT` select the same sequence on both
  sides.
- **Connect mapped keys to SQL DDL constraints:** model primary keys, `NOT NULL`
  endpoint columns, unique indexes, and composite foreign keys so they directly
  imply the `ValidDb`, `RefIntegrity`, and cardinality hypotheses (including
  multi-tenant composite keys `(tenant, id)`).
- **Extend equivalence through PostgreSQL rendering:** begin with scans,
  projections, equality filters, and joins (including `LEFT JOIN … ON`
  predicate placement for optional hops) over a stated scalar fragment. Give
  emitted SQL constructs a PostgreSQL semantics—or move rendering for the core
  fragment into Lean—and prove that decoding results matches `Sql.evalQuery`
  under the ordering contract.

---

## Open questions
- **Result order:** the spec fixes graph iteration order and a stable `ORDER BY`,
  and current theorems state exact list equality. If an elaboration or
  optimization step must reorder outside `ORDER BY`, relax those theorems to
  `List.Perm`.
- **Procedures (`CALL`):** semantics are parameterized by a procedure
  environment; decide which read-only procedures (if any) should lower to SQL
  table functions.
