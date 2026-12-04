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
- The production CLI parses, elaborates, lowers, optimizes, and renders in Lean.
- The source language is openCypher 9. The parser retains expression structure
  such as chained comparisons and omitted slice bounds. Fixture setup queries
  use CREATE and DELETE through the specification runner.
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
  `LocalDateTime`, `DateTime`, `Duration`). Passes **3,579 / 3,579 (100.0%)**
  read-only openCypher 9 TCK scenarios, including seeded `rand()` (`tools/tck_spec.py`).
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
  - `JoinElim.lean` (`joinElim_sound`, `elimSelectLoop_mk`): redundant PK–FK endpoint join elimination under `ValidDb` + `RefIntegrity`, covering both endpoints of self-looping relationships (`findFkEdges`) and dropping eliminated non-NULL PK–FK equality conjuncts
  - `OuterToInner.lean` (`outerToInner_sound`): bottom-up `LEFT JOIN` → inner join conversion when a downstream `WHERE` predicate rejects null-padded rows, flattening promoted `ON` conjunctions so `joinElim` can eliminate endpoints of filtered `OPTIONAL MATCH`
  - `ExistsSemijoin.lean` (`existsSemijoin_sound`): first-witness `EXISTS` evaluation (`LIMIT 1`, drops redundant `DISTINCT` / `ORDER BY`)
  - `SchemaShapes.lean`: edge mappings may declare `acyclic` and `unchained` relationship tables, which `ValidDb` and the DDL checker enforce. `hasNonChainable_of_validDb` lets `recTrailReduceSql` run on `unchained` tables, and `recTrailStep_eq_noHist_of_acyclic` and `recTrailStepNoHist_long_nil` justify the PostgreSQL renderer dropping trail history on `acyclic` tables
  - `ReachExists.lean` (`reachExists_sound`): an `EXISTS` subquery over an unbounded trail that reads only the trail's target key becomes deduplicated reachability (`Sql.Item.reach`, `WITH RECURSIVE ... UNION`) on valid databases. Built on `exists_trail_iff_reachable`, with edge-id uniqueness taken from `ValidDb`. A variable-length hop to a bound node, as in `WHERE (a)-[:R*]->(b)`, elaborates to a fresh endpoint plus an identity filter, so it reaches this pass
  - `OrderContract.lean` (`orderRows_perm_ties`, `orderRows_perm_eq`, `compileChosen_observable`): sorting permutations of the same rows agrees up to ties at every position, with the same rows and duplicate counts when nothing is cut off, and exactly when sort keys determine rows
  - `JoinOrder.lean` & `Pipeline.lean` (`joinOrderExists_sound`, `joinOrderCount_sound`, `joinElimCount_sound`, `joinOrderTop_answers`, `chooseTopPlan_answers`, `chooseTopPlan_observes`, `compileChosen_verified`, `optimizeWithContext_correct`): base tables join in any order and leading unused vertices (`j < i`) are eliminated. Inside `EXISTS` and global `COUNT` aggregates (`GROUP BY ()`), the answer is exact; at the top (including `GROUP BY` + `COUNT` and outer derived-table projection wrappers such as `MappedResults.publicRows`), rows before sorting are a permutation of the original's. `compileMappedResults` runs `optimizeWithContext (OutputContext.forPostgres m)` and `chooseTopPlan` (`compileMappedResults_outputNames`, `compileMappedResults_checkOutput`)
  - `ReachDirection.lean` (`reachDirection_sound`): a reachability `EXISTS` with both endpoints bound can run backward from the target. The proof holds for every direction chooser, and `magicSets_sound` for every seeding chooser, so `Statistics.planChoice` (`Optimize/Cost.lean`) picks both from estimates without affecting results
  - `Rewrite.lean` (`optimization_correct`): derivation-emitting filter simplifier
  - Plus `InnerJoin.lean` (inner join predicate placement during JSON serialization) and `RecTrailReduce.lean` (fixed-point reduction theorems: trail finiteness, disjoint-endpoint elimination, bounded-depth DAG reduction).
- **Proved rewrites not yet wired into `optimizeFor`:**
  - `OptionalElim.lean`: `cardAtMostOne_of_uniqueKeys` (unique relationship source key + unique target key ⇒ at most one optional match) and `evalSelect_drop_unused_leftJoin` (drop an unread `LEFT JOIN` under that bound)
  - `HistoryElide.lean`: `expandRow_elideHistory` / `expandRow_twoHop_elideHistory` justify omitting redundant history for disjoint explicit relationship types.
- **Lean frontend in the CLI:** `CypherLean/Cypher/Parser.lean` parses query
  text and `CypherLean/Elaborate/Frontend.lean` builds the Graph IR plan.
- **Compile-success guarantee:** `Proof/Completeness.lean` (`optionalHop_lowers`,
  `compileCypher_complete_hop`).
- **Elaboration & end-to-end composition (`CypherLean/Elaborate/`, `CypherLean/Proof/EndToEnd.lean`):**
  `elaborate : Cypher.Query → Except String GraphIR.Plan` and `compileCypher`
  with kernel-checked end-to-end
  theorems:
  - `end_to_end` (general composition schema)
  - `end_to_end_return`
  - `end_to_end_match_where_return`
  - `end_to_end_match_hop_where_return` (directed `->` and `<-`, named & anonymous relationships)
  - `end_to_end_unwind_return` and `end_to_end_unionAll`
- **PostgreSQL lowering & differential testing:**
  `CypherLean/Render.lean` emits PostgreSQL from optimized SQL IR. The CLI
  regression suite uses the captured parser and compilation fixtures.

---

## Next priorities

### 1. Extend proof coverage for the CLI

Prove correspondence between the runtime elaboration extensions and the
Cypher specification. Expand PostgreSQL execution coverage for temporal values,
list operations, and mappings with dependent tables and table functions.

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
- **Variable-length trails need a bag statement:** Cypher's `trails`
  enumerates depth-first (each trail, then its extensions), while Graph IR's
  `walksFrom` enumerates trails grouped by length. The two lists are
  permutations of each other, not equal. So `elaboration_correct` for `*min..max`
  should relate them with `List.Perm`, and the end-to-end theorem holds under
  the observable-order contract (`Sql.Observes`) rather than as list equality.
  `Elaborate/Trail.lean` proves the core: `trails_correspond` (Cypher trails
  for `*lo..hi`, reordered, match the walks `expandVar` uses one to one) and
  `matchVarHop_row` (one directed variable-length hop from a bound node: Cypher
  rows, reordered, relate row by row to `expandVar`'s rows). Next: carry the
  permutation through `WHERE` and `RETURN` into a query-level
  `elaboration_correct` for `MATCH (a)-[:R*lo..hi]->(b)`, then undirected hops
  (`walksFromBoth`).
- **Widen the compile-success guarantee** beyond `compileCypher_complete_hop`
  to the same clauses as they gain `end_to_end` theorems.

### 3. Next verified SQL & graph optimizations
Each rule joins `optimizeFor` once its proof preserves result rows,
multiplicities, required order, and `ResultContract`.
- **More statistics-driven choices:** each new choice joins `PlanChoice`,
  which the soundness theorems quantify over. Join order and leading-node
  elimination cover ungrouped `SELECT`s, global `COUNT` aggregates (exact),
  `GROUP BY` + `COUNT` queries, `EXISTS` subqueries, and outer derived-table
  projection wrappers (`JoinOrder.lean`, `Pipeline.lean`). Next: joins next to
  `LATERAL` items that do not read the moved tables, and PK–FK vertex
  elimination inside `LEFT OUTER JOIN` (`OPTIONAL MATCH`) right-hand branches.
- **Wire the remaining proved rewrites into `optimizeFor`:** optional-branch
  elimination with DDL cardinality evidence (`OptionalElim.lean`). Derive
  `acyclic` from a `CHECK (source < target)` on an ordered key once `Scalar`
  states that its comparison is a strict order.

| Candidate | Example rewrite | What to prove |
|---|---|---|
| Prune columns through a subquery | If an outer query reads only an employee name, carry just that value and the columns still needed by inner operators. | Track dependencies through join keys, filters, grouping, and sorting. Dropping an ID before `DISTINCT` can merge two employees with the same name even when the outer query never displays the ID. |
| Push a row limit into ordered union branches | For two branches combined with `UNION ALL`, take the first `k` rows of each under the final ordering, then merge and take the first `k` overall. | Under a common total ordering with a unique tie-breaker, every discarded row already has at least `k` predecessors in its own branch. For `SKIP s LIMIT k`, retain `s + k` rows per branch and apply the offset only after the merge. |

### 4. Ordering contract, database constraints, & PostgreSQL parity
- **Close remaining PostgreSQL TCK gaps:** fix the remaining non-temporal
  PostgreSQL TCK failures (currently 1 `pg_err` and 20 `pg_diff`), then
  address temporal precision/timezone alignment where PostgreSQL's microsecond
  timestamps differ from openCypher's nanosecond spec.
- **Prove `Scalar.OrderLaws` for the production scalar:** the observable-order
  contract (`OrderContract.lean`, `compileChosen_observable`) holds for any
  scalar whose `order` is a total preorder. Discharging that for
  `CypherScalar` needs a model of IEEE comparison, including integer–float
  comparison, that Lean can reason about.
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
  and most theorems state exact list equality. Join order at the top of a query
  is the first step stated under the observable contract (`Sql.Observes`)
  instead.
- **Procedures (`CALL`):** semantics are parameterized by a procedure
  environment; decide which read-only procedures (if any) should lower to SQL
  table functions.
