# cypher-lean

**When `compileOptimized` accepts a Graph IR plan, Lean proves that the plan and its optimized SQL IR return the same rows on every database satisfying the mapping’s key and referential-integrity assumptions.** The comparison includes duplicate counts, nulls, and row order in the model. The compiler also checks the SQL output contract and preserves the plan’s declared column names. These are the conclusions of `compileOptimized_verified`. [Compiler theorem](CypherLean/Proof/EndToEnd.lean)

A mapping describes how to read relational tables as a property graph. For example, an edge can refer to a person by a composite key. The theorem assumes the database satisfies `ValidDb` and `RefIntegrity` for that mapping. The latter matters when the optimizer removes an endpoint join and reads the person’s key directly from the edge. [Database assumptions](CypherLean/Proof/WellFormed.lean) · [Join elimination](CypherLean/Optimize/JoinElim.lean)

## How far the proof reaches

For supported forms of standalone `RETURN`, node matches, and directed single-hop matches, concrete theorems connect the Cypher evaluator to the optimized SQL IR evaluator. The general `end_to_end` theorem takes elaboration correctness (`helabCorrect`) as a hypothesis. An open goal is to prove that hypothesis for every query in a specified read-only fragment. A separate completeness goal is to characterize which queries always compile. [End-to-end theorems](CypherLean/Proof/EndToEnd.lean) · [Roadmap](ROADMAP.md)

The CLI uses Lean for parsing, elaboration, lowering, optimization, and SQL rendering. The PostgreSQL execution results are recorded separately from the model theorems. [PostgreSQL execution results](#2-full-opencypher-9-tck-corpus-through-postgresql)

## Verify the proofs

From the repository root, build the proof library with the pinned Lean toolchain, then ask Lean which axioms the main theorems depend on.

```bash
make proofs
lake env lean --stdin <<'LEAN'
import CypherLean
#print axioms CypherLean.compile_verified
#print axioms CypherLean.Sql.optimizeFor_correct
#print axioms CypherLean.Sql.optimizeWith_correct
#print axioms CypherLean.compileChosen_verified
#print axioms CypherLean.compileChosen_observable
#print axioms CypherLean.SExpr.decode_encode
#print axioms CypherLean.Elaborate.matchVarHop_row
#print axioms CypherLean.compileOptimized_verified
#print axioms CypherLean.end_to_end
#print axioms CypherLean.end_to_end_match_hop_where_return
LEAN
```

Each of these five theorems reports `[propext, Classical.choice, Quot.sound]`. Lean includes dependencies from the lemmas used in each proof. An admitted step anywhere in that chain would add `sorryAx` to the report. [Pinned toolchain](lean-toolchain)

## Two translations using the same mapping

### A node scan with a filter

In the [example mapping](examples/mapping.sexp), a `Person` is a row of `people`, and its `name` property comes from `display_name`. To prove this translation, pair each node with its source row. Both evaluators read the same tenant value, retain the row when the predicate is true, and project the same name. Two matching people with the same name contribute two rows.

```cypher
MATCH (p:Person)
WHERE p.tenant = 1
RETURN p.name AS person
```

```sql
SELECT "t0_0"."display_name" AS "person"
FROM "people" AS "t0_0"
WHERE ("t0_0"."tenant" = 1)
```

### An optional hop

```cypher
MATCH (p:Person)
OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee)
RETURN p.name AS person, e.name AS employee
```

```sql
SELECT "t0_0"."display_name" AS "person", "t0_2"."display_name" AS "employee"
FROM "people" AS "t0_0"
LEFT OUTER JOIN ("links" AS "t0_1" CROSS JOIN "employees" AS "t0_2")
  ON (("t0_0"."tenant" = "t0_1"."tenant") AND
      (("t0_0"."id" = "t0_1"."person_id") AND
       (("t0_1"."tenant" = "t0_2"."tenant") AND
        ("t0_1"."employee_id" = "t0_2"."id"))))
```

Fix one person and consider two cases. If the hop succeeds, each matching link and employee contributes one row on both sides. Comparing both tenant and ID at each endpoint keeps people in different tenants distinct even when their IDs coincide. If the hop finds no employee, Cypher keeps the person and binds `e` to null. The left join pads the right side with nulls exactly once, yielding the same row.

Run the example with the Lean CLI.

```bash
./.lake/build/bin/cypher-lean examples/mapping.sexp --emit sql < examples/optional.cypher
```

The CLI is a Lean executable. The proof suite uses Lean 4.19.0 with zero external Lean dependencies, no `sorry`, and no custom `axiom`.

## What is proved

The prepared core frontend has an exact plan equality theorem, and `frontend_end_to_end` composes that equality with the CLI's optimized compiler under an elaboration correctness hypothesis. `ElaborationResultRel` relates successful rows and runtime failure between Cypher and Graph IR. [Frontend theorems](CypherLean/Frontend.lean)

The clause proofs cover optional node and hop matches, grouping with COUNT, plain WITH followed by RETURN, and DISTINCT up to row permutation. Completeness includes typed WHERE predicates, optional hops, DISTINCT, constant SKIP and LIMIT, standalone COUNT(*), and literal projections ordered by return aliases. [Clause proofs](CypherLean/Elaborate/MoreClauses.lean) · [Completeness proofs](CypherLean/Proof/CompletenessWide.lean)


Variable-length hops correspond up to order: Cypher lists trails depth-first, while Graph IR groups them by length. `trails_correspond` proves that, after reordering, the Cypher trails for `*lo..hi` match Graph IR's walks one to one, relationship by relationship. `matchVarHop_row` lifts this to the rows of one directed variable-length hop from a bound node, on well-formed graphs with no duplicate edges. [Trail proofs](CypherLean/Elaborate/Trail.lean)

Standalone ORDER BY preserves the single projected row. For the frontend's anonymous node-pattern EXISTS case, Lean proves that the local binding preserves matched node IDs and that the generated semi-join retains exactly the rows accepted by the Cypher predicate. Scalar IN uses the same three-valued membership operation in both evaluators. [Ordering proof](CypherLean/Elaborate/MoreClauses.lean) · [Existence proofs](CypherLean/Elaborate/Existence.lean) · [Membership proof](CypherLean/Elaborate/Embed.lean)

The output checker validates required table-function arguments inside nested FROM items, EXISTS predicates, and scalar subqueries. The S-expression codec round-trips every canonical value: null, booleans, exact decimal numbers, strings with any characters (escapes included), and lists and maps at any depth (`decode_encode`). `decode` sorts map entries by key and rejects duplicate keys, so a map round-trips exactly when its keys are strictly ascending, which is the form `decode` itself produces. [Output checker](CypherLean/Output.lean) · [Codec proofs](CypherLean/SExpr.lean)

### 1. Graph IR → SQL IR lowering (`CypherLean/Proof/Output.lean`, `CypherLean/Proof/Plan.lean`)

Every accepted Graph IR plan lowers to a SQL query whose evaluation over any database `db` satisfying the mapping's key discipline (`ValidDb m db`) matches the Graph IR evaluator over the mapped property graph (`graphOf m db`) — row for row, with identical multiplicities and order — and satisfies a static `ResultContract`:

```lean
theorem compile_verified {req : Request} {q : Query} (h : compile req = .ok q) :
    ResultContract req.mapping q ∧ req.plan.root.resultNames = some q.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α), ValidDb req.mapping db →
        run (graphOf req.mapping db) req.plan = some ((evalQuery db q).map outS)
```

The lowering proofs (`lower_sim` in `CypherLean/Proof/Main.lean`) cover:
- node scans, `WHERE` filters (three-valued logic), scope projections
- single-hop, multi-hop, and bounded variable-length trail expansions
- `OPTIONAL MATCH` (`LEFT JOIN` with null padding)
- `EXISTS` subqueries, list and array quantifiers (`ALL`/`ANY`/`NONE`/`SINGLE`)
- `UNWIND` (`LATERAL`/`UNNEST`), `GROUP BY` and aggregates, computed/ranked subplans, scalar `APPLY`
- `DISTINCT`, stable ordinal `ORDER BY`, `SKIP`/`LIMIT`, `UNION` and `UNION ALL`
- static PostgreSQL output contracts (valid identifier names, 63-byte UTF-8 limit, column type inference, `UNION` type compatibility)
- rewrite and completeness witnesses (`ColumnScan`, `HopWitness`, `OptionalWitness`, `FilterSwap`)

Unbounded variable-length trails (`*`, `*min..`) that can chain lower to `Sql.Item.recTrail` (`LATERAL (WITH RECURSIVE ...)` with injective edge-ID trail uniqueness), proved in `CypherLean/Proof/VarHop.lean` (`row_var_unbounded`) and `CypherLean/Proof/Recursive.lean` (`evalRecQuery_fixpoint`, `walksFrom_nil_of_gt_edges`, `expandUnbounded_complete`).

### 2. Certified SQL optimization, decorrelation & fixed-point reductions (`CypherLean/Optimize/`)

The [query optimization catalog](docs/optimization-catalog/README.md) compares cypher-lean with relational, graph, and streaming optimizers and includes a buildable one-page reference.

`RewritesTo` is an inductive equivalence relation on `Sql.Select`. The filter simplifier returns a query paired with its soundness derivation (`optimize : (q : Select) → { q' : Select // RewritesTo q q' }`).

The compiler decorrelates `LATERAL` joins, eliminates redundant PK-FK joins and unused `LEFT JOIN`s with unique matches, reduces degenerate recursive trails, and simplifies filters. Before lowering, `compileOptimized` also tries eliding histories for disjoint relationship types. [SQL pipeline](CypherLean/Optimize/Pipeline.lean) · [Executable passes](CypherLean/Optimize/Passes.lean)

`compileOptimized_verified` and `end_to_end` are stated over the optimized SQL.

```lean
theorem optimizeFor_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (optimizeFor m q) = evalQuery db q

theorem ResultContract_optimizeFor {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (optimizeFor m q)
```

`CypherLean/Optimize/RecTrailReduce.lean` proves exact conditions under which an unbounded fixed-point trail (`WITH RECURSIVE`) reduces identically to a **non-recursive** normal SQL query:

1. **Trail Finiteness & Cardinality Bound (`recTrailStep_gt_avail`, `evalRecTrail_eq_bounded`)**: Because trails forbid reusing any edge ID (`!usedIds.contains eid`), any trail has length `≤ availEdges ≤ edges.length`. For any known bound `B ≥ edges.length`, `evalRecTrail` is provably identical to the finite non-recursive union of depths `minDepth..B`.
2. **Disjoint-Endpoint / Non-Chainable Elimination (`recTrailStep_nonchainable_ge2`, `evalRecTrail_nonchainable_one`, `evalRecTrail_nonchainable_ge2`)**: Whenever no target row's key can match any edge's source key, no trail of length `≥ 2` exists — so `minDepth = 1` reduces identically to a **single non-recursive 1-hop join**, and `minDepth ≥ 2` reduces identically to the **empty relation `[]`**.
3. **Bounded-Depth Acyclic DAG Reduction (`recTrailStep_dag_rank_nil`)**: Whenever a rank function strictly increases across every edge and is bounded above by `B`, no trail exceeds length `B - rank curKey`, reducing `WITH RECURSIVE` identically to a non-recursive union up to depth `B`.

#### Declared relationship shapes and recursive `EXISTS`

An edge mapping can declare two shapes of its relationship table, `(acyclic true)` and `(unchained true)`. `ValidDb` requires every declared shape to hold, and `checkValidDbDdl` requires the matching `acyclic` or `unchained` DDL constraint. SQL cannot state either one as a single-row `CHECK`, so a trigger or the application enforces it.

- `unchained`: no relationship ends where another one starts. `recTrailReduceSql` then replaces `[:R*1..]` with a one-hop join and `[:R*2..]` with an empty table, in either direction. `hasNonChainable_of_validDb` supplies its hypothesis to `optimizeFor_correct`.
- `acyclic`: the table has a topological order, so no trail can revisit a relationship. The PostgreSQL renderer drops the visited-relationship array from `WITH RECURSIVE` for these trails. `recTrailStep_eq_noHist_of_acyclic` proves that the recursion without history yields the same rows, and `recTrailStepNoHist_long_nil` that it terminates. On a layered graph with 5.6 million paths from one node, PostgreSQL counted them in 6.8 s instead of 16.8 s.

`reachExists` (`CypherLean/Optimize/ReachExists.lean`) answers `WHERE (a)-[:R*]->(b)` and `EXISTS { MATCH (a)-[:R*]->(b) }` by deduplicated reachability (`Sql.Item.reach`, `WITH RECURSIVE ... UNION`) instead of enumerating trails. It needs no declaration: on every valid database, an edge id determines its row, and `reachExists_sound` follows from `exists_trail_iff_reachable`. On a complete graph with 5 nodes, the reachability query took 0.15 s, and the trail query did not finish within 60 s.

#### Optional statistics

A statistics document sits next to the mapping and uses the same S-expression form. Every field except table and relationship names is optional, and the compiler runs without one.

```
(map
  (tables (list
    (map (name "people") (rows 1000)
      (columns (list
        (map (name "id") (distinct 1000) (nulls 0)
          (frequent (list (list 7 40)))
          (histogram (list 1 250 500 750 1000))))))
    (map (name "follows") (rows 50000))))
  (relationships (list
    (map (relationship "FOLLOWS") (edges 50000) (sources 50) (targets 1000)))))
```

`frequent` lists common values with their row counts, `histogram` lists ascending equi-depth bucket bounds, and `indexes` lists indexed column sets. `Statistics.validate` rejects a document that names a table, column or relationship missing from the mapping, or that has a histogram out of order. It does not compare numbers with each other or with the data, so stale numbers are accepted.

```bash
./.lake/build/bin/cypher-lean tests/fixtures/trails.sexp --statistics tests/fixtures/trails.stats.sexp --emit sql < query.cypher
```

`--compile-request` accepts the same document in a `statistics` field.

Statistics choose only among plans that have already been proved to return the same result. `Sql.optimizeWith m choice` takes every open choice as a `PlanChoice`, and `optimizeWith_correct` and `compileOptimized_verified` hold for every `PlanChoice`, so neither stale nor wrong statistics can change rows, duplicate counts or order. `optimizeFor m` is `optimizeWith m {}`, the plan without statistics. `Statistics.planChoice` (`CypherLean/Optimize/Cost.lean`) fills in the choice from estimates; where the document says too little, it keeps the plan without statistics.

**Reachability direction.** `WHERE (a)-[:R*]->(b)` with both endpoints bound can explore descendants of `a` or ancestors of `b`. `reachDirection` (`CypherLean/Optimize/ReachDirection.lean`) can rewrite the reachability subquery to start from `b` and follow relationships from target to source. It applies when both endpoints of the relationship table map to the same node table and key. Referential integrity then places every relationship endpoint in that table, and `walk_reverse` turns each forward walk into a backward one (`reachDirection_sound`). The cost of each direction counts index probes and relationships returned:

- The first step from a start key bound to a literal in the enclosing `WHERE` uses that value's `frequent` count in the relationship's key column. Other values share the remaining rows over the remaining `distinct` values. A literal range uses the histograms of the relationship column and the node column.
- Later steps use the average fan-out (`edges / sources` or `edges / targets`, else table rows, `nulls` and column `distinct`). A walk visits at most the distinct keys relationships point to in that direction.
- When `indexes` lists indexes for the relationship table and none can look up the walk's columns, each probe adds a scan of the table.

**Magic seeding.** `magicSets` takes a `MagicChooser` and `magicSets_sound` holds for every one. Seeding pays for the `FROM` prefix twice and runs the recursion once per distinct source key. Per-row recursion runs it once per prefix row, but stops early under a `LIMIT` without `DISTINCT`, `GROUP BY` or `ORDER BY`. The estimate multiplies table rows by the selectivity of each prefix conjunct: `frequent` and `distinct` for equality with a literal, `histogram` for ranges, the larger `distinct` for column equality, and `nulls` for `IS NOT NULL`. Seed counts are the distinct source keys among the prefix rows.

**Join elimination and join order.** Under `ValidDb` and `RefIntegrity`, `JoinElim.lean` removes any endpoint node table whose non-key columns are never read and rewrites key references onto the relationship table's foreign key columns, dropping the eliminated non-NULL PK–FK equality conjuncts. For self-looping relationships (such as `Person -[:KNOWS]-> Person`), `findFkEdges` considers both source and target key pairings so every intermediate vertex in a multi-hop chain is eliminated. `OuterToInner.lean` descends bottom-up into subqueries and flattens promoted `ON` conjunctions so filtered `OPTIONAL MATCH` joins expose their PK–FK equalities to `JoinElim` as well.

`JoinOrder.lean` reorders base tables by adjacent swaps, rewriting every column reference, including those in nested subqueries, to the table's new position. `preRows_swapsSelect` proves the rows before `ORDER BY`, `OFFSET` and `LIMIT` are a permutation of the original rows, with the same duplicate counts — covering ungrouped `SELECT`s as well as `GROUP BY` queries whose projections depend only on grouping keys and `COUNT` (`COUNT(*)`, `COUNT(e)`, `COUNT(DISTINCT e)`). Under global `COUNT` aggregates (`GROUP BY ()`), `joinOrderCount_sound` and `joinElimCount_sound` preserve `evalQuery` identically and run inside `optimizeWith`, alongside `joinOrderExists_sound`. At the top of a query (including directly inside a derived-table projection wrapper such as `MappedResults.publicRows` or lowered `graphAggregate`), `chooseTopPlan` (`joinElimTop` followed by `joinOrderTop`) first eliminates any leading unused vertex (`j < i`) and then orders the remaining base tables using `Statistics.joinChoice`. `compileChosen_verified` and `compileChosen_observable` prove this preserves the openCypher contract: without `ORDER BY` row order is unspecified, and with it ties may come in any order. `compileMappedResults` runs the same certified optimizer against `OutputContext.forPostgres` (`optimizeWithContext`) plus `chooseTopPlan`, so whole-node returns (`RETURN a`) receive the same vertex elimination and backward join ordering as scalar projections.

**Why join elimination and written order matter on PostgreSQL.** PostgreSQL searches for the best join order only among the first `join_collapse_limit` relations of an explicit join list (default 8); beyond that, PostgreSQL keeps joins in the written order. Naively, each node and relationship in a four-hop Cypher pattern becomes one relation (9 relations):

```cypher
MATCH (a:Person)-[:KNOWS]->(b:Person)-[:KNOWS]->(c:Person)
      -[:KNOWS]->(d:Person)-[:WORKS_AT]->(e:Company)
WHERE e.id = 42
RETURN a.id AS id, a.name AS name
```

With PK–FK join elimination (`JoinElim.lean`), `b`, `c`, `d`, and `e` are all eliminated — leaving 5 relations (already below `join_collapse_limit = 8`) — and with `--statistics`, `joinChoice` starts at `works_at` (`dst = 42`) and walks backward while preserving all three Cypher relationship-uniqueness constraints in `INNER JOIN ... ON` (`InnerJoin.lean`, shared by both `Render.lean` and `Portable.lean`):

```sql
FROM
  "works_at" AS "t0_0"
  INNER JOIN "knows" AS "t0_1" ON ("t0_1"."dst" = "t0_0"."src")
  INNER JOIN "knows" AS "t0_2" ON ("t0_2"."dst" = "t0_1"."src") AND (NOT ("t0_1"."id" = "t0_2"."id"))
  INNER JOIN "knows" AS "t0_3" ON ("t0_3"."dst" = "t0_2"."src") AND (NOT ("t0_2"."id" = "t0_3"."id")) AND (NOT ("t0_1"."id" = "t0_3"."id"))
  INNER JOIN "person" AS "t0_4" ON ("t0_4"."id" = "t0_3"."src")
WHERE ("t0_0"."dst" = CAST(42 AS BIGINT))
```

When only key columns or `count(*)` are returned (e.g., `RETURN a.id AS a, count(*) AS n` or `RETURN count(*) AS n`), `joinElimTop` / `joinElimCount` eliminates the leading `person` table as well, reducing the 9-way pattern to 4 edge tables (`works_at` + 3 × `knows`) ordered backward from `works_at`. When a non-key column of `e` is filtered (`WHERE e.name = 'C7'`), `companies` stays as a 6th (or 5th, when `a` reads only `a.id`) relation and `joinChoice` starts from `companies`: on 100,000 people and a million `FOLLOWS` edges, walking backward from the selective company ran in 0.14 s vs 4.4 s in forward pattern order (102,075 identical rows).

**Which result orders a client can observe.** `OrderContract.lean` proves what a client can rely on when two plans differ only in row order before sorting. Assume `Scalar.order` is a total preorder (`Scalar.OrderLaws`). Then sorting two permutations of the same rows gives rows with equal sort keys at every position (`orderRows_perm_ties`), and `OFFSET`/`LIMIT` keep that (`window_ties`). Without `LIMIT` and `OFFSET`, both sides return the same rows with the same duplicate counts. When equal sort keys force equal rows, for example because the keys include a unique column, both sides return the same list (`orderRows_perm_eq`). `compileChosen_observable` applies this to the compiled query. `Scalar.OrderLaws` is a hypothesis rather than a theorem for the production scalar type, because ordering mixes integers and IEEE floats, whose operations Lean treats as opaque.

PostgreSQL checks:

| Case | Without statistics | With statistics | Rows |
|---|---|---|---|
| 84k-node tree, roots to 110 leaves | forward, over 300 s | backward, 0.17 s | 111 |
| Hub with 100k followers, `a.id = 1` | forward, 16.3 s | backward, 0.011 s | 100, identical |
| 1.5k-node tree with a cycle | forward, 5.8 s | backward, 3.0 s | 476, identical |
| Trails from 30 roots, `LIMIT 1000000` | magic, 0.28 s | per row, 0.20 s | 92,600, identical as sets |
| Four-hop chain to one company (9 relations) | written order, 4.4 s | company first, 0.14 s | 102,075, identical as sets |

A `LIMIT` without `ORDER BY` leaves the returned rows to the database, so two plans can legitimately return different rows there. The model evaluator fixes one order, and both plans agree with it.

#### Inner join predicate placement

At SQL serialization, the compiler turns a cross join into `INNER JOIN ... ON` when a WHERE conjunct reads the new relation and an earlier relation and all referenced columns are in scope. Predicates that only filter one relation stay in WHERE. Existing `LEFT JOIN` conditions retain their null-extension semantics. The Lean theorem `planJoinPredicates_sound` proves equality of the filtered FROM rows, including their multiplicities and modeled order.

#### Schema-driven disjoint endpoint elimination

For a single mapped relationship whose source and target labels differ, the target node cannot start the next hop through that relationship. Graph node identities include their label, so the rewrite also applies when endpoint tables share key values or use different key arities. The compiler applies the same rule to incoming traversals.

For `(p:Person)-[:WORKS_AT*1..]->(c:Company)`, lowering emits a regular one-hop join. This also covers bounded ranges like `*1..4`. A range with no permitted one-hop result, such as `*2..` or `*2..4`, emits an empty relation with the target table's column types. When the target label excludes the source, depth zero contributes no rows either. The lowering proofs are `walksFrom_disjoint_ge2`, `row_var_disjoint_one`, and `row_var_disjoint_empty` in `CypherLean/Proof/VarHop.lean`.

#### Functional cross-label prefix followed by recursion

For an unbounded pattern over two table mappings, the compiler can split a
cross-label first hop from a recursive tail on the destination label. The first
mapping uses the source table and its primary key, so each source contributes at
most one first hop. That condition preserves depth order when evaluating the
tail. The SQL joins the first mapping once and recurses over the second table.
The rule accepts lower bounds zero and one when the target label excludes the
zero-hop source. `Proof/SplitTrail.lean` checks the decomposition against the graph
evaluator, including relationship history and the finite trail bound.

#### Native scalar list membership

SQL `IN` uses PostgreSQL `= ANY` on compatible native arrays of integers, decimals,
booleans, text, dates, or timestamps. Text membership uses the C collation.
The type checker assigns an element type to empty and NULL-only literal arrays
from the valid operand types. Mixed or dynamic JSONB membership fails the
SQL type check. `Proof/ArrayMembership.lean` proves the three-valued
membership rule for scalar domains with matching equality.

#### Set-at-a-time magic seeding

For eligible positive-depth recursive trails, `magicSets` collects distinct, non-null source keys in a seed query and runs one recursive CTE for those keys. The final join on the full origin key preserves the multiplicity of outer rows. The seed includes eligible source-side filters, and `magicSets_sound` proves the SQL IR rewrite preserves evaluator results.

When the source is an unfiltered scan of the recursive node table and a target-only predicate can seed the traversal, PostgreSQL lowering starts from the filtered target rows. The recursive step follows the relationship backwards, carrying the target row and visited edge IDs. The outer query joins the discovered origins and applies the original filters. The renderer's choice of traversal direction is covered by SQL execution checks outside the Lean IR proof.

#### Formally Verified LATERAL Join Decorrelation (`CypherLean/Optimize/Decorrelate.lean`, `CypherLean/Optimize/CountDecorrelate.lean`, `CypherLean/Optimize/PullupDecorrelate.lean`, `CypherLean/Optimize/UnionPullup.lean`)

Decorrelation is a common source of optimizer bugs under SQL bag semantics. The classic examples are the COUNT bug (a missing group reads `NULL` or loses the row instead of `0`), NULL padding on `LEFT JOIN`, per-row top-K on `LIMIT`, and broken multiplicities or row order. The compiler runs four nonrecursive decorrelation passes (`countDecorrelate`, `pullupDecorrelate`, `unionPullup`, and `decorrelateSql`), each proved exact (same rows, multiplicities, NULLs and order on every database). The pipeline keeps a decorrelated query only when it passes the proved output checker (`checkOutput`), so the static `ResultContract` is re-established by `checkOutput_sound`, not assumed.

**Rule 1: uncorrelated `LATERAL` → plain derived table (`decorrelateSql_sound`).** A `LATERAL` subquery at depth `k` that never reads level `k` (`q.noLevel k`) becomes `.derived (q.shiftDown k)`. The pass works bottom-up through nested `LATERAL`s, `LEFT JOIN`s, subqueries, `GROUP BY`, `DISTINCT`, `ORDER BY`, `LIMIT` and `UNION ALL`:

```lean
theorem decorrelateSql_sound (db : Tables α) (q : Query) :
    evalQuery db (decorrelateSql q) = evalQuery db q
```

```cypher
MATCH (p:Person) RETURN p.name AS n, COUNT { MATCH (e:Employee) } AS k
```
```sql
-- before:  … FROM "people" AS "t0_0" CROSS JOIN LATERAL (SELECT … FROM (SELECT COUNT(*) … FROM "employees" …)) AS "t0_1"
-- after:   … FROM "people" AS "t0_0" CROSS JOIN         (SELECT … FROM (SELECT COUNT(*) … FROM "employees" …)) AS "t0_1"
```

**Rule 2: correlated `COUNT` subquery → grouped `LEFT JOIN` (`countDecorrelate_sound`).** `COUNT { … }` lowers to a correlated scalar subquery, which the database evaluates once per outer row. `countDecorrelate` turns it into one grouped aggregate that is joined back to the outer rows and reads `0` for outer rows with no group:

```cypher
MATCH (p:Person)
RETURN p.name AS n, COUNT { MATCH (p)-[:KNOWS]->(:Employee) } AS k
```

Before (as lowered):
```sql
SELECT "t0_0"."display_name" AS "n", "t0_1"."__cypher_count_subquery_0" AS "k"
FROM "people" AS "t0_0"
CROSS JOIN LATERAL (
  SELECT "t1_0"."__cypher_count_subquery_value_1" AS "__cypher_count_subquery_0"
  FROM (SELECT COUNT(*) AS "__cypher_count_subquery_value_1"
        FROM "links" AS "t1_0" CROSS JOIN "employees" AS "t1_1"
        WHERE ("t0_0"."tenant" = "t1_0"."tenant") AND ("t0_0"."id" = "t1_0"."person_id")
          AND ("t1_0"."tenant" = "t1_1"."tenant") AND ("t1_0"."employee_id" = "t1_1"."id")) AS "t1_0"
) AS "t0_1"
```

After decorrelation, before inner join predicate placement:
```sql
SELECT "t0_0"."display_name" AS "n",
       CASE WHEN ("t0_1"."__cypher_count_subquery_0" IS NULL) THEN 0
            ELSE "t0_1"."__cypher_count_subquery_0" END AS "k"
FROM "people" AS "t0_0"
LEFT OUTER JOIN (
  SELECT "t0_0"."tenant" AS "__ck0", "t0_0"."person_id" AS "__ck1",
         COUNT(*) AS "__cypher_count_subquery_0"
  FROM "links" AS "t0_0" CROSS JOIN "employees" AS "t0_1"
  WHERE ("t0_0"."tenant" = "t0_1"."tenant") AND ("t0_0"."employee_id" = "t0_1"."id")
  GROUP BY "t0_0"."tenant", "t0_0"."person_id"
) AS "t0_1" ON (("t0_0"."tenant" = "t0_1"."__ck0") AND ("t0_0"."id" = "t0_1"."__ck1"))
```

```lean
theorem countDecorrelate_sound (db : Tables α) (q : Query) :
    evalQuery db (countDecorrelate q) = evalQuery db q
```

The proof covers the cases that make the naive rewrite wrong:
- **Outer rows with no match.** A plain join would drop these rows, and a `LEFT JOIN` without the `CASE` would read `NULL`. Here they read `0`.
- **NULLs.** A NULL correlation value, or a NULL inner key, matches no group.
- **Duplicates.** Duplicate outer rows are each kept once, and each outer row matches at most one group.
- **The outer query.** Outer `WHERE`, `GROUP BY`, aggregates, `DISTINCT`, `ORDER BY`, `LIMIT` and `UNION ALL` branches all preserve their results.

Two facts make it sound for every `Scalar`: SQL `=` on non-NULL values is the same equality `GROUP BY` uses, and the literal `0` is the count of an empty group (the `Scalar.ofLit_zero` law). The pass checks its side conditions and otherwise leaves the query unchanged:
- The `LATERAL` can appear at **any** `FROM` position (rewritten right-to-left, so multiple `COUNT { … }` subqueries in the same `RETURN` are all decorrelated), and recurses into nested `.derived` subqueries (such as `WITH … count(*)` and `sum(COUNT { … })`) as well as `UNION ALL` branches.
- Subsequent `FROM` entries do not read the rewritten `COUNT` column (`fromsNoColTop`), and outer projections/filters/grouping keys contain no subqueries (`flat`). For implicit global aggregates (`GROUP BY ()`), the rewrite applies whenever every reference to the `COUNT` column in `SELECT` appears inside an aggregate (`noBareCol`, e.g. `sum(COUNT { … })`), so empty-input behavior is preserved identically.
- Each inner `WHERE` conjunct either ignores the outer row or is `outer.c = inner.d`, and at least one such equality exists.

**Rule 3: correlated `LATERAL` filter pull-up (`pullupDecorrelate_sound`, `CypherLean/Optimize/PullupDecorrelate.lean`).** For `CROSS JOIN LATERAL (SELECT qItems FROM qFroms WHERE locals AND corrs)` at any nesting depth `lvl` with `distinct = false`, `groupBy = none`, `orderBy = []`, `offset = 0`, `limit = none`, and `qFroms`/`qItems` independent of level `lvl`, `pullupDecorrelate` projects each inner column referenced by `corrs` under a fresh alias (`__lk0`, …), replaces the `LATERAL` with an uncorrelated `.derived` table (`WHERE locals`), and lifts `corrs` into the enclosing `WHERE`. Because the pass runs bottom-up at every nesting level, nested `LATERAL` chains from bounded variable-length hops (`walkQ`) are unnested from the inside out:

```lean
theorem pullupDecorrelate_sound (db : Tables α) (q : Query) :
    evalQuery db (pullupDecorrelate q) = evalQuery db q
```

```cypher
MATCH (a:Person)-[:KNOWS*2..2]->(b:Person) RETURN a.name, b.name
```
```sql
-- after (zero LATERAL joins; both nested walkQ LATERALs unnested):
SELECT "t0_0"."name" AS "a.name", "t0_1"."t.name" AS "b.name"
FROM "people" AS "t0_0"
CROSS JOIN (
  SELECT "t0_2"."t.name" AS "t.name", "t0_2"."t.id" AS "t.id", "t0_0"."src" AS "__lk0"
  FROM "knows" AS "t0_0" CROSS JOIN "people" AS "t0_1"
  CROSS JOIN (
    SELECT "t0_1"."name" AS "t.name", "t0_1"."id" AS "t.id",
           "t0_0"."src" AS "__lk0", "t0_0"."eid" AS "__lk1"
    FROM "knows" AS "t0_0" CROSS JOIN "people" AS "t0_1"
    WHERE ("t0_0"."dst" = "t0_1"."id")
  ) AS "t0_2"
  WHERE ("t0_0"."dst" = "t0_1"."id") AND ("t0_1"."id" = "t0_2"."__lk0")
    AND (NOT (("t0_2"."__lk1" = "t0_0"."eid")))
) AS "t0_1"
WHERE ("t0_0"."id" = "t0_1"."__lk0")
```

**Rule 4: `UNION ALL` `LATERAL` decorrelation (`unionPullup_sound`, `CypherLean/Optimize/UnionPullup.lean`).** For `CROSS JOIN LATERAL (q₁ UNION ALL q₂ …)` where every leaf branch shares the same outer correlation keys `outer.k = inner.c` (and has `distinct = false`, `groupBy = none`, `orderBy = []`, `offset = 0`, `limit = none`, and uncorrelated `FROM`/`SELECT`), `unionPullup` appends each branch's inner key columns under shared aliases (`__uk0`, …), replaces the `LATERAL` with a single uncorrelated `UNION ALL` derived table, and lifts `outer.k = t.__uk0` into the enclosing `WHERE`. Combined with Rule 3's ancestor-level filter lifting, bounded variable-length hops like `MATCH (a:Person)-[:KNOWS*1..3]->(b:Person)` and `*3..3` compile with **zero `LATERAL` joins**:

```lean
theorem unionPullup_sound (db : Tables α) (q : Query) :
    evalQuery db (unionPullup q) = evalQuery db q
```

In contrast, a ranked computed relationship (`ORDER BY score DESC LIMIT 1` inside `LATERAL`) violates `limit = none` and keeps its per-row top-1 semantics.

#### Formally Verified Recursive Predicate Pushdown Across the Fixed-Point Boundary (`CypherLean/Optimize/RecPushdown.lean`)

When an unbounded variable-length traversal (`*1..`, `*0..`) lowers to `Sql.Item.recTrail` (`LATERAL (WITH RECURSIVE ...)`), outer `WHERE` predicates on the target node initially sit outside the fixed point. Whenever the relational mapping guarantees that a key column is preserved across every edge (`near[i] = far[i]`, such as a shared `tenant` partition key in a composite key `(tenant, id)`), `recPushdown` pushes `b.<key> = rhs` **across the `WITH RECURSIVE` boundary** into the base case and both mapped table scans (`_e` and `_t`) inside the recursive step, removing the redundant outer conjunct while leaving non-invariant predicates (like `b.id = 7`) safely outside:

```lean
theorem recPushdown_sound (db : Tables α) (q : Query) :
    evalQuery db (recPushdown q) = evalQuery db q
```

```cypher
MATCH (a:Person)-[:KNOWS*1..]->(b:Person)
WHERE b.tenant = 42 AND b.id = 7
RETURN a.name AS a, b.name AS b
```

Emitted PostgreSQL SQL (with `tenant = 42` pushed into the base case and recursive step, and `b.id = 7` kept in the outer `WHERE`):
```sql
SELECT "t0_0"."name" AS "a", "t0_1"."t.name" AS "b"
FROM "people" AS "t0_0"
CROSS JOIN LATERAL (
  WITH RECURSIVE "__rec" ("_depth", "_visited", "t.tenant", "t.id", "t.name") AS (
    SELECT 0 AS "_depth", ARRAY[]::TEXT[] AS "_visited",
           "t0_0"."tenant" AS "t.tenant", "t0_0"."id" AS "t.id", "t0_0"."name" AS "t.name"
    WHERE ("t0_0"."tenant") IS NOT NULL AND ("t0_0"."id") IS NOT NULL AND ("t0_0"."tenant") = (42)
    UNION ALL
    SELECT "_r"."_depth" + 1, "_r"."_visited" || (to_jsonb(ARRAY[("_e"."tenant")::TEXT, ("_e"."eid")::TEXT])::TEXT),
           "_t"."tenant" AS "t.tenant", "_t"."id" AS "t.id", "_t"."name" AS "t.name"
    FROM "__rec" AS "_r"
    INNER JOIN "knows" AS "_e" ON "_r"."t.tenant" = "_e"."tenant" AND "_r"."t.id" = "_e"."src_id"
    INNER JOIN "people" AS "_t" ON "_e"."tenant" = "_t"."tenant" AND "_e"."dst_id" = "_t"."id"
    WHERE NOT ((to_jsonb(ARRAY[("_e"."tenant")::TEXT, ("_e"."eid")::TEXT])::TEXT) = ANY("_r"."_visited"))
      AND "_e"."tenant" = (42) AND "_t"."tenant" = (42)
  )
  SELECT "t.tenant", "t.id", "t.name" FROM "__rec" WHERE "_depth" >= 1
) AS "t0_1"
WHERE ("t0_1"."t.id" = 7)
```

`recPushdown` is wired into `optimizeFor` (`CypherLean/Optimize/Pipeline.lean`), so `compileOptimized_verified` and `end_to_end` cover its output with exact bag/order equivalence and re-checked `ResultContract`.

### 3. OpenCypher 9 specification, elaboration, and composition (`CypherLean/Cypher/`, `CypherLean/Elaborate/`, `CypherLean/Proof/EndToEnd.lean`)

`CypherLean/Cypher/` defines an executable, structurally recursive semantics for read-only openCypher 9 (AST, 64-bit overflow-checked integers, exact IEEE-754 float bits, three-valued logic, `ORDER BY` total order, `DISTINCT`/grouping equivalence, temporal types, scalar/aggregate functions, and static checker).

`CypherLean/Elaborate/` elaborates `Cypher.Query → GraphIR.Plan` and proves `elabExpr_correct`, `elaboration_correct_match_where_return`, `elaboration_correct_match_hop_where_return` (single-hop directed relationship traversals `MATCH (a:L1)-[r:R]->(b:L2)` / `<-[r:R]-`, named or anonymous), `elaboration_correct_return`, and `elaboration_correct_unionAll`. `CypherLean/Proof/EndToEnd.lean` composes elaboration, lowering, and optimization:

```lean
theorem end_to_end
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (q : Cypher.Query) {plan : GraphIR.Plan} {sql' : Sql.Query}
    (helab : Elaborate.elaborate q = .ok plan)
    (hcomp : compileCypher m q = .ok sql')
    {rows : List Cypher.Row}
    (helabCorrect :
      Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows →
      ∃ grows, CypherLean.run (graphOf m db) plan = some grows ∧
        Forall2 (OutRowRel (graphOf m db)) rows grows)
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS)
```

Concrete instantiations (`end_to_end_match_where_return`, `end_to_end_match_hop_where_return`, `end_to_end_return`) prove `helabCorrect` under the hypotheses stated for each query form. Full clause-by-clause coverage of `elaboration_correct` and `elaboration_complete` is ongoing (see [ROADMAP.md](ROADMAP.md)).

### 4. Validated mapping ⇒ well-formed property graph (`CypherLean/Proof/WellFormed.lean`)

`validateMapping : Mapping → Except String Unit` is an executable mapping validator checking duplicate node labels, non-empty composite keys, and valid relationship endpoint labels. Combined with `ValidDb m db` and referential integrity (`RefIntegrity m db`, foreign keys of mapped relationship tables pointing to existing endpoint nodes — computed edges satisfy this automatically), `CypherLean/Proof/WellFormed.lean` proves that `graphOf m db` and its openCypher embedding `embedGraph (graphOf m db)` are well-formed property graphs:

```lean
theorem graphOf_uniqueNodeKeys {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup) :
    (graphOf m db).UniqueNodeKeys

theorem validatedMapping_embedGraph_wellFormed
    {m : Mapping} {db : Tables CypherScalar}
    (hval : validateMapping m = .ok ())
    (hv : ValidDb m db) (hri : RefIntegrity m db) :
    (embedGraph (graphOf m db)).WellFormed
```

Specifically: every node has a unique non-NULL `(label, key)`, every edge has non-NULL source/target keys and edge ID, every edge endpoint resolves to a unique in-bounds node index, and `embedGraph (graphOf m db)` has consecutive 0-based node/relationship IDs with no dangling endpoints.

## openCypher TCK Conformance

`tools/tck_spec.py` runs the pinned openCypher 9 TCK against the Lean executable specification via `cypher-lean --spec-server`. All 3,579 read-only scenarios pass, including 64 that evaluate `rand()`. The runner defaults to seed 0 for reproducibility and accepts `--seed N` to vary the random stream.

| Scope | Pass | Total | Rate |
|---|---:|---:|---:|
| **All read-only TCK scenarios** | **3,579** | **3,579** | **100.0%** |
| `clauses/*` | 963 | 963 | 100.0% |
| `expressions/*` | 2,586 | 2,586 | 100.0% |
| `useCases/*` | 30 | 30 | 100.0% |

<details>
<summary>Per-feature-group breakdown (32 groups)</summary>

| Feature Group | Pass | Total | Rate |
|---|---:|---:|---:|
| `clauses/call` | 52 | 52 | 100.0% |
| `clauses/match` | 380 | 380 | 100.0% |
| `clauses/match-where` | 34 | 34 | 100.0% |
| `clauses/return` | 59 | 59 | 100.0% |
| `clauses/return-orderby` | 35 | 35 | 100.0% |
| `clauses/return-skip-limit` | 31 | 31 | 100.0% |
| `clauses/union` | 12 | 12 | 100.0% |
| `clauses/unwind` | 12 | 12 | 100.0% |
| `clauses/with` | 28 | 28 | 100.0% |
| `clauses/with-orderBy` | 292 | 292 | 100.0% |
| `clauses/with-skip-limit` | 9 | 9 | 100.0% |
| `clauses/with-where` | 19 | 19 | 100.0% |
| `expressions/aggregation` | 35 | 35 | 100.0% |
| `expressions/boolean` | 150 | 150 | 100.0% |
| `expressions/comparison` | 72 | 72 | 100.0% |
| `expressions/conditional` | 13 | 13 | 100.0% |
| `expressions/existentialSubqueries` | 9 | 9 | 100.0% |
| `expressions/graph` | 55 | 55 | 100.0% |
| `expressions/list` | 181 | 181 | 100.0% |
| `expressions/literals` | 131 | 131 | 100.0% |
| `expressions/map` | 44 | 44 | 100.0% |
| `expressions/mathematical` | 6 | 6 | 100.0% |
| `expressions/null` | 44 | 44 | 100.0% |
| `expressions/path` | 7 | 7 | 100.0% |
| `expressions/pattern` | 49 | 49 | 100.0% |
| `expressions/precedence` | 121 | 121 | 100.0% |
| `expressions/quantifier` | 604 | 604 | 100.0% |
| `expressions/string` | 32 | 32 | 100.0% |
| `expressions/temporal` | 986 | 986 | 100.0% |
| `expressions/typeConversion` | 47 | 47 | 100.0% |
| `useCases/countingSubgraphMatches` | 11 | 11 | 100.0% |
| `useCases/triadicSelection` | 19 | 19 | 100.0% |

</details>

The read-only run skips 318 scenarios with updating queries. Use `--writes` to run those cases with graph-change and error assertions enabled.

### OrchidDB integration probe

From this checkout, set `PGHOST`, `PGPORT`, and `PGDATABASE` for a PostgreSQL instance and run the mapped corpus probe.

```bash
make build
cargo build --manifest-path ../orchiddb/Cargo.toml --example cypher_corpus_probe
python3 tools/orchiddb_tck.py --probe ../orchiddb/target/debug/examples/cypher_corpus_probe \
  --jobs 4 --out target/orchiddb-lean-opencypher.json
```

Lean evaluates fixture setup in memory. OrchidDB maps the fixture into typed temporary tables, passes the read query and mapping to Lean, and executes the emitted SQL on PostgreSQL. The suite includes fixture-backed read-only procedures. Lean reports parse and semantic errors, and PostgreSQL reports runtime errors. The harness checks the expected phase and the applicable Cypher error code. Use `--row-results-only` to reproduce the historical benchmark scope.

The pinned openCypher 9 run passed all 3,579 read-only cases, including 36 procedure cases and 655 error expectations.

All 81 scenarios that execute `MERGE` in the pinned openCypher 9 catalog pass through OrchidDB's managed and mapped PostgreSQL graph APIs. That includes 75 dedicated `MERGE` cases and six in the `CREATE`, `MATCH`, and `UNWIND` feature files. The harness reads the database before and after execution to check graph changes and runs follow-up reads through a fresh graph handle. Use `--postgres-mapped` to run against application tables registered with the mapped API.

All 318 updating scenarios pass in the Lean reference evaluator and through both PostgreSQL graph APIs, including `CREATE`, `SET`, `REMOVE`, `DELETE`, and `DETACH DELETE`.

```bash
python3 tools/tck_spec.py --merge --out target/merge-opencypher.json
cargo build --manifest-path ../orchiddb/Cargo.toml --example postgres_graph_probe
python3 tools/tck_spec.py --merge --postgres-graph-probe ../orchiddb/target/debug/examples/postgres_graph_probe \
  --out target/merge-postgres-public.json
python3 tools/tck_spec.py --merge --postgres-mapped \
  --postgres-graph-probe ../orchiddb/target/debug/examples/postgres_graph_probe \
  --out target/merge-postgres-mapped.json
python3 tools/tck_spec.py --writes --postgres-mapped \
  --postgres-graph-probe ../orchiddb/target/debug/examples/postgres_graph_probe \
  --out target/cypher-writes-postgres-mapped.json
```

Build the graph probe with `--features sqlite,duckdb` and use `--database sqlite`
or `--database duckdb` with `--graph-probe` for the embedded backends. Add
`--writes --mapped` for the application-table mutation corpus.

SQLite and DuckDB each pass the 3,579 read-only cases through the managed API
and the 318 updating cases through both the managed and mapped APIs. PostgreSQL
passes the same catalog through its mapped read and write paths.

Trino 484 passes all 3,579 read-only cases and 318 updating cases using the
managed Iceberg graph API. The mapped PostgreSQL catalog passes all 318
updating cases through Trino. Both mutation runs include all 81 `MERGE`
scenarios. Run the same probe from this checkout.

```bash
make build
docker compose -p orchid-lean-trino \
  -f ../orchiddb/tools/diagnostics/execution-integration/compose.yml up -d --wait
cargo build --manifest-path ../orchiddb/Cargo.toml --locked --features trino \
  --example postgres_graph_probe
export ORCHIDDB_TEST_TRINO_URL=http://localhost:18089
probe=../orchiddb/target/debug/examples/postgres_graph_probe
python3 tools/tck_spec.py --database trino --graph-probe "$probe" \
  --out target/cypher-reads-trino.json
python3 tools/tck_spec.py --database trino --graph-probe "$probe" --writes \
  --out target/cypher-writes-trino.json
PGHOST=127.0.0.1 PGPORT=15439 PGUSER=postgres PGDATABASE=orchid PGPASSWORD=orchid-fixture \
  python3 tools/tck_spec.py --database trino --graph-probe "$probe" --writes --mapped \
  --out target/cypher-writes-mapped-trino.json
```

The mapped probe uses PostgreSQL to provision fixture tables and independently
check their contents. All Cypher queries go through Trino.

Use `tools/native_function_tck.py` to check native SQL separately. It runs the
pinned read scenarios that need no graph schema, fixture, or registered procedure
through OrchidDB's Rust SQL compiler with optional constant folding disabled.
The report retains generated SQL, compile rejections, execution errors, and
result mismatches. SQLite's mapped type checks run through the graph probe and
its SQLite integration tests.

```bash
cargo build --manifest-path ../orchiddb/Cargo.toml --locked --features duckdb \
  --example cypher_corpus_probe
python3 tools/native_function_tck.py --probe ../orchiddb/target/debug/examples/cypher_corpus_probe \
  --database duckdb --out target/cypher-native-functions-duckdb.json
```

The PostgreSQL run uses `psycopg` and `GRAPH_PG_URL`. The Trino run uses
`ORCHIDDB_TEST_TRINO_URL`.

Lean also emits native SQL itself. `cypher-lean --emit sql --dialect postgres|duckdb|trino|spark|clickhouse|mysql|sqlite`
(`sqlite3` is an alias; compile requests accept `(dialect "sqlite")`) renders through
[`CypherLean/Sql/Portable.lean`](CypherLean/Sql/Portable.lean), which covers declared
engine profiles and rejects out-of-profile constructs with `unsupported in <engine>`.
PostgreSQL uses the same renderer when exact temporal transport is off and the
query is inside its profile, and its full renderer shares the date lowering.

SparkSQL targets Spark 3.5+ and has a native profile for typed arrays/structs,
scalar functions, and local temporal operations. Recursive CTE queries are
rejected; see [`SPARK_SQL.md`](SPARK_SQL.md) and run its Docker smoke suite with
`SPARK_DOCKER_IMAGE=apache/spark:3.5.8 python3 tools/spark_native_smoke.py`.
ClickHouse support is experimental, targets a tested 24.8 server profile, and
rejects semantics it cannot safely preserve; see [`CLICKHOUSE.md`](CLICKHOUSE.md).

SQLite uses JSON1-backed TEXT for lists, maps, and temporal tuples, plus
registered scalar helpers and the `CYPHER_ORD` collation. It supports recursive
key reachability for `EXISTS`, but not full recursive trail materialization. The
exact SQLite/helper contract is in [`SQLITE_NATIVE.md`](SQLITE_NATIVE.md); run its
live checks with `python3 tools/sqlite_native_test.py`.

MySQL 8.0.17+ is available via `--dialect mysql` (or `(dialect "mysql")`). It
uses a narrower scalar SQL profile and explicitly rejects lists rather than
emitting SQL arrays. See [the MySQL profile and limitations](MYSQL_NATIVE_SQL.md).

For PostgreSQL, DuckDB and Trino, temporal values are exact integers, built by
[`CypherLean/Sql/NativeTemporal.lean`](CypherLean/Sql/NativeTemporal.lean): a date is
a `DATE` built from its day count, a local time is a BIGINT of nanoseconds since
midnight, and a local datetime is a day count plus a nanosecond of the day. Calendar
arithmetic is integer SQL, constructors check their components and raise
`InvalidArgumentValue` instead of rolling over, and no engine type limits
precision. Query results return local times and local datetimes as Lean wire
values, such as `{"$localtime": "12:31:14.645876123"}`, in the engine's JSON type.

`tools/lean_native_tck.py` runs the same graph-independent cases as Lean-emitted
SQL with exact temporal transport off, so no Lean folding takes place. Renderer
rejections are counted as `compile-rejected`. `tools/lean_temporal_profile.py`
checks a declared temporal profile against the Lean evaluator, over stored typed
columns read through a mapped graph:
[`tests/fixtures/date-profile.json`](tests/fixtures/date-profile.json) for dates and
[`tests/fixtures/localtime-profile.json`](tests/fixtures/localtime-profile.json) for
local times and local datetimes, including every truncation unit and adjustment.

```bash
python3 tools/lean_native_tck.py --database duckdb --out target/lean-native-duckdb.json
python3 tools/lean_temporal_profile.py --database trino \
  --fixture tests/fixtures/localtime-profile.json --out target/lean-localtime-profile-trino.json
```

Native dates cover each engine's `DATE` range. Lean accepts years up to
±999,999,999, and those values raise an engine error. Calendar text passed to
`date()`, `localtime()`, or `localdatetime()` is parsed by Lean when it is a literal.
`date(toString(d))` lowers to `d`. Other computed text is left to evaluation.

The mapped PostgreSQL compiler can traverse relationships across physical tables and return named paths, including zero-hop paths. PostgreSQL tracks visited relationship identities and preserves segment direction and order for `nodes(p)` and `relationships(p)`. Node, relationship, and path identities are carried through lists, aggregates, `DISTINCT`, and `UNION`, then removed from the returned JSONB. `ORDER BY` can use projected aggregates and, with an ungrouped projection, bindings from the input scope. The compiler theorem covers `compileOptimized`, and the PostgreSQL corpus exercises the additional mapped result path. [Mapped result compiler](CypherLean/MappedResults.lean)

The probe requests exact temporal transport. Lean folds closed temporal expressions and carries their nanoseconds, offsets, and zone names into PostgreSQL. The probe uses the same JSONB representation for stored temporal properties. PostgreSQL compares and sorts exact instants and offsets, and evaluates duration arithmetic over the stored values. The result projection removes internal ordering keys. Clock calls stay in PostgreSQL. [Temporal result transport](CypherLean/TemporalResults.lean)

## Gremlin and SPARQL reference evaluators

`CypherLean/Gremlin/` and `CypherLean/Sparql/` are executable, read-only reference semantics for Gremlin (TinkerPop 3.7) and SPARQL 1.1 Query. Each has its own S-expression spec server (`gremlin-spec`, `sparql-spec`) and a conformance runner. They are not yet connected to Graph IR, SQL lowering, or the proofs.

`tools/fetch_conformance.py` checks out the pinned suites into `target/upstream/`. The revisions match the OrchidDB conformance catalog.

```bash
python3 tools/fetch_conformance.py
python3 -m venv .venv && .venv/bin/pip install -r tools/requirements-conformance.txt  # rdflib, for SPARQL only
make conformance-sparql    # W3C rdf-tests, writes target/sparql-w3c.json
make conformance-gremlin   # TinkerPop feature files, writes target/gremlin-tinkerpop.json
```

| Suite | Pass | Fail | Skip |
|---|---:|---:|---:|
| W3C SPARQL 1.0 + 1.1 (`rdf-tests` 369a90d) | 820 | 0 | 287 |
| TinkerPop Gherkin features (3.7.4) | 1,272 | 16 | 223 |

**SPARQL.** Lean parses and evaluates every query. The runner uses rdflib only to read manifests, data and expected results, and to check CONSTRUCT graphs for isomorphism. Results are compared as multisets with a single blank-node bijection, and in order where `ORDER BY` applies. Numeric literals of the same datatype compare by value because the expected files spell computed numbers inconsistently. `--strict-lexical` compares spellings exactly and reports 17 such differences. The skipped tests are update (157), entailment (70), protocol (47), `SERVICE` (10) and service description (3).

**Gremlin.** The runner uses only the standard library. It parses the feature files, loads the modern, crew, grateful and sink graphs from GraphSON, and decodes TinkerPop result notation. Java numeric types are kept distinct, so `d[1].i` does not equal `d[1].l`. Skipped scenarios are traversals that mutate the graph (180), Groovy lambdas (28) and tests TinkerPop marks unsupported (15). `addV`, `addE` and `property` run only in fixture initializers, as fixture `CREATE` does for Cypher. The remaining failures are `pageRank()` (9) and `peerPressure()` (3), which are not implemented, seeded `sample()` (3), which needs Java's exact weighted draw order, and one shortest-path traversal in `integrated/Paths.feature`.

## Live PostgreSQL Execution & Visual SQL Inspection (`--emit sql`)

### 1. Differential Verification Against Local PostgreSQL

Tested against local PostgreSQL over a multi-tenant composite-key relational schema (`people`, `employees`, `links` (`KNOWS`), cyclic `follows` (`FOLLOWS`: `Alice → Bob → Carol → Alice`)):
- **34 / 34** compiled to PostgreSQL SQL and executed cleanly (0 compile errors, 0 Postgres errors)
- **32 / 32** openCypher-9-spec queries matched Lean's `specRun` **row-for-row** (including 4 cyclic `WITH RECURSIVE` trail queries)
- **2 / 2** extension queries (`=~` regex and `isEmpty('')`) returned the exact expected rows in PostgreSQL

### 2. Full openCypher 9 TCK Corpus Through PostgreSQL

These historical measurements used the previous CLI. Running the 3,897-scenario openCypher 9 TCK corpus through `cypher-lean --emit sql` (strictly typed relational `CREATE TEMP TABLE` mappings per label/relationship — no schemaless graph layout) against local PostgreSQL:

| Category | Count | Notes |
|---|---:|---|
| **`pg_pass` (exact match vs TCK expected)** | **1,412** | **0** `unsupported function` and **0** `quantifier inputs` rejects |
| **`pg_err` (PostgreSQL execution error)** | **117** | 116 in `expressions/temporal`, **1** non-temporal |
| **`pg_diff` (result mismatch)** | **426** | 406 in `expressions/temporal` (PG 6-digit µs vs 9-digit ns & UTC), 20 non-temporal |
| `compile_reject` | 610 | Fail-closed rejections (unlabeled patterns, graph elements, list comprehensions, etc.) |
| `unmappable` | 259 | Unlabeled/multi-label (257) or heterogeneous-type (2) TCK graph setups |
| `skip` | 1,073 | 655 error-expecting, 318 updates, 64 `rand()`, 36 procedures |
| **Total TCK scenarios** | **3,897** | |

<details>
<summary>Generated PostgreSQL SQL Examples (Recursive Trails, OPTIONAL MATCH, Aggregates, Scalar Functions, PostgreSQL Extensions)</summary>

#### Unbounded Variable-Length Trail (`WITH RECURSIVE` on Cyclic Graph)
```cypher
MATCH (a:Person {tenant: 1, id: 1})-[:FOLLOWS*]->(b:Person)
RETURN b.id AS dst, b.name AS name
ORDER BY dst
```
```sql
SELECT "t0_1"."t.id" AS "dst", "t0_1"."t.display_name" AS "name"
FROM "people" AS "t0_0"
CROSS JOIN LATERAL (
  WITH RECURSIVE "__rec" ("_depth", "_visited", "t.display_name", "t.id", "t.tenant") AS (
    SELECT 0 AS "_depth", ARRAY[]::TEXT[] AS "_visited",
           "t0_0"."display_name" AS "t.display_name",
           "t0_0"."id" AS "t.id",
           "t0_0"."tenant" AS "t.tenant"
    WHERE ("t0_0"."tenant") IS NOT NULL AND ("t0_0"."id") IS NOT NULL
    UNION ALL
    SELECT "_r"."_depth" + 1,
           "_r"."_visited" || (to_jsonb(ARRAY[("_e"."edge_id")::TEXT])::TEXT),
           "_t"."display_name" AS "t.display_name",
           "_t"."id" AS "t.id",
           "_t"."tenant" AS "t.tenant"
    FROM "__rec" AS "_r"
    INNER JOIN "follows" AS "_e"
      ON "_r"."t.tenant" = "_e"."tenant" AND "_r"."t.id" = "_e"."src_id"
    INNER JOIN "people" AS "_t"
      ON "_e"."tenant" = "_t"."tenant" AND "_e"."dst_id" = "_t"."id"
    WHERE NOT ((to_jsonb(ARRAY[("_e"."edge_id")::TEXT])::TEXT) = ANY("_r"."_visited"))
  )
  SELECT "t.display_name", "t.id", "t.tenant"
  FROM "__rec"
  WHERE "_depth" >= 1
) AS "t0_1"
WHERE "t0_0"."tenant" = 1 AND "t0_0"."id" = 1
ORDER BY 1 ASC NULLS LAST
```
Result: `[{"dst": 1, "name": "Alice"}, {"dst": 2, "name": "Bob"}, {"dst": 3, "name": "Carol"}]`

#### `OPTIONAL MATCH` & Predicate Placement
```cypher
MATCH (p:Person)
OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee)
WHERE e.name = 'Mary'
RETURN p.tenant AS t, p.name AS person, e.name AS employee
ORDER BY t, person, employee
```
```sql
SELECT "t0_0"."tenant" AS "t", "t0_0"."display_name" AS "person", "t0_2"."display_name" AS "employee"
FROM "people" AS "t0_0"
LEFT OUTER JOIN ("links" AS "t0_1" CROSS JOIN "employees" AS "t0_2")
  ON ("t0_0"."tenant" = "t0_1"."tenant"
      AND ("t0_0"."id" = "t0_1"."person_id"
      AND ("t0_1"."tenant" = "t0_2"."tenant"
      AND ("t0_1"."employee_id" = "t0_2"."id"
      AND "t0_2"."display_name" = 'Mary'))))
ORDER BY 1 ASC NULLS LAST, 2 ASC NULLS LAST, 3 ASC NULLS LAST
```

#### PostgreSQL Mapping Extensions (UDFs, Relationship UDFs, Table Functions, Dependent Window Tables)
- **Catalog & user-defined scalar functions (`mapping.functions`)**:
  ```cypher
  MATCH (p:Person) WHERE p.tenant = 1
  RETURN initcap(p.name) AS cap, my_bonus(p.id) AS bonus, md5(p.name) AS h
  ORDER BY p.id
  ```
  ```sql
  SELECT "t0_0"."cap" AS "cap", "t0_0"."bonus" AS "bonus", "t0_0"."h" AS "h"
  FROM (
    SELECT "initcap"("t0_0"."display_name") AS "cap",
           "pg_temp"."my_bonus"("t0_0"."id") AS "bonus",
           "md5"("t0_0"."display_name") AS "h",
           "t0_0"."id" AS "__cypher_sort_0"
    FROM "people" AS "t0_0"
    WHERE "t0_0"."tenant" = 1
    ORDER BY 4 ASC NULLS LAST
  ) AS "t0_0"
  ```
- **UDFs for computed/ranked relationships (`PExpr.fn`)**:
  ```sql
  CROSS JOIN LATERAL (
    SELECT "t1_0"."display_name" AS "t.display_name", "t1_0"."id" AS "t.id", "t1_0"."tenant" AS "t.tenant",
           "pg_temp"."pair_score"("t0_0"."id", "t1_0"."id") AS "e.score",
           "pg_temp"."pair_score"("t0_0"."id", "t1_0"."id") AS "k0"
    FROM "people" AS "t1_0"
    WHERE ("t0_0"."id" <> "t1_0"."id" AND "t0_0"."tenant" = "t1_0"."tenant")
    ORDER BY 5 DESC NULLS LAST
    LIMIT 1
  ) AS "t0_1"
  ```
- **Table functions (`mapping.tableFunctions`)**:
  ```sql
  SELECT "t0_0"."id" AS "id", "t0_0"."query" AS "q", "t0_0"."mode" AS "m", "t0_0"."score" AS "sc"
  FROM "pg_temp"."search_docs"('graph', "mode" := 'standard') AS "t0_0"
  WHERE "t0_0"."query" = 'graph' AND "t0_0"."score" > 5
  ```
- **Dependent window tables (`mapping.dependentTables`)**:
  ```sql
  SELECT "t0_0"."tenant" AS "t", "t0_0"."display_name" AS "name",
         "t0_0"."rn" AS "rn", "t0_0"."prev_name" AS "prev", "t0_0"."running_id" AS "run"
  FROM (
    SELECT "tenant", "id", "display_name",
           ROW_NUMBER() OVER (PARTITION BY "tenant" ORDER BY "id" ASC) AS "rn",
           LAG("display_name", 1) OVER (PARTITION BY "tenant" ORDER BY "id" ASC) AS "prev_name",
           SUM("id") OVER (PARTITION BY "tenant" ORDER BY "id" ASC) AS "running_id"
    FROM "people"
  ) AS "t0_0"
  WHERE "t0_0"."rn" <= 2
  ORDER BY 1 ASC NULLS LAST, 3 ASC NULLS LAST
  ```
- **Compile-time safety rejections**: missing required table-function arguments, contradictory table-function bindings, and UDF argument type mismatches are rejected statically before SQL emission.

</details>

## Partial Materialization (Apache Flink SQL + PostgreSQL / Iceberg / Kafka)

`CypherLean/Materialize/` splits `Sql.Select` plans—or multi-query workloads (`List Sql.Select`)—into a **single optimized Apache Flink SQL DAG** (`CREATE TEMPORARY VIEW`s + `BEGIN STATEMENT SET; ... END;`) paired with residual queries on a target serving engine (`MaterializeTarget`):

| Target (`MaterializeTarget`) | Flink Sink Connector | Residual Query Engine |
|---|---|---|
| `.postgres` | JDBC (`'connector' = 'jdbc'`) with `PRIMARY KEY (...) NOT ENFORCED` | PostgreSQL (`Sql.renderPostgres`) |
| `.icebergDuckdb` | Apache Iceberg v2 (`'connector' = 'iceberg'`, `'format-version' = '2'`, `'write.upsert.enabled' = 'true'`) | DuckDB (`iceberg_scan` views + `Sql.renderPortable .duckdb`) |
| `.icebergTrino` | Apache Iceberg v2 (`'connector' = 'iceberg'`, `'format-version' = '2'`, `'write.upsert.enabled' = 'true'`) | Trino Iceberg catalog (`Sql.renderPortable .trino`) |
| `.kafkaKsql` | Kafka (`'connector' = 'kafka'`) for append-only streams; Upsert-Kafka (`'connector' = 'upsert-kafka'`) for updating sinks | ksqlDB (`CREATE STREAM` / `CREATE TABLE` + `EMIT CHANGES` queries) |

Key capabilities and verified theorems (zero `sorry` in `CypherLean/Materialize/{Proof,DagProof,Analyze}.lean`):
- **Event-time & changelog tracking (`FlinkPlan.inferMeta`)**: tracks `ROWTIME` / `window_time` and `ChangelogMode` (`appendOnly`, `upsert`, `retract`) across `scan`, `filter`, `project`, `dedup`, `temporalJoin`, `temporalJoinView`, `intervalJoin`, `streamJoin`, `tumbleAgg`, `windowAgg` (`TUMBLE`, `HOP`, `CUMULATE`), `upsertAgg`, and `topN`.
- **Event-time temporal joins & deduplicated versioned views**: joins against `versionedTable`s or `SELECT DISTINCT ... FROM <appendStream>` subqueries compile to `ROW_NUMBER() ... = 1` versioned views + `FOR SYSTEM_TIME AS OF`.
- **Stream-to-stream join control**: avoids unbounded stream-to-stream joins by default (pushing them to the serving engine), or compiles them in Flink as bounded-state `intervalJoin` (preserving `ROWTIME` & `appendOnly`) or regular `streamJoin` (synthesizing composite sink PKs) when enabled.
- **Multi-query DAG optimization (`compileMultiQuery`)**: performs hash-consing CSE into shared `CREATE TEMPORARY VIEW`s, column-union sink coalescing, disjunctive filter merging (`P1 OR P2` in Flink + per-query residual `WHERE`), and tumbling-window aggregate merging (`evalDagAt_toPlan_eq`, `evalFlink_filter_or_left`/`right`).
- **Plan tradeoff analyzer (`compileWithTradeoffs`)**: chooses between stateful Flink deduplication (`flinkDedupTemporal`) and stateless Flink pass-through into a PK-keyed upsert table (`postgresUpsertSink`), with `postgresUpsert_eq_flinkDedup_of_ordered` proving equivalence for in-order streams.
- **Over-time (watermark-closed) equivalence**: models delayed tumbling-window emission (`tumble_not_emitted_before_windowEnd`) and proves eventual equivalence once watermarks pass window ends (`tumble_eq_quiescent_after_watermark`, `tumble_count_rollup_eq`, `tumble_int_sum_rollup_eq`).
- **PostgreSQL SQL Workload Optimizer (`postgres-cdc` → Flink → PostgreSQL)**: [FlinkWorkload.lean](FlinkWorkload.lean) (`flink-workload`) + [tools/pg_workload_opt.py](tools/pg_workload_opt.py) parses PostgreSQL SQL workloads using `pglast` (`libpg_query`), runs the certified `Sql.optimizeFor` pipeline (`outerToInner`, `constProp`, `joinElim`, `decorrelateAll`, `optimizeSql`), compiles them to a single Flink `postgres-cdc` (`pgoutput`) DAG writing back to PostgreSQL JDBC sinks with auto-indexes, and includes a live PostgreSQL benchmark ([tools/pg_cdc_bench.py](tools/pg_cdc_bench.py)).

#### Live PostgreSQL 14.17 Benchmark (`1,000,000 orders × 50,000 customers`)

6 PostgreSQL queries compiled via `pglast` → `Sql.optimizeFor` → `compileMultiQuery` into **6 Flink DAG nodes and 2 coalesced sinks** (`mat_pg_0`: 150k rows, `mat_pg_1`: 150k rows), timed with server-side `EXPLAIN (ANALYZE, FORMAT JSON)` (median of 5 runs after warm-up):

| Query | Baseline (ms) | Materialized (ms) | Speedup | Exact Match? |
|---|---:|---:|---:|:---:|
| Q1: High-value orders (`> 850`) + customer | 34.13 | 10.20 | **3.35×** | YES |
| Q2: VIP orders (`>= 950`) + customer (subsumed by Q1) | 0.35 | 0.03 | **12.10×** | YES |
| Q3: Top-20 customers by order count | 108.84 | 44.68 | **2.44×** | YES |
| Q4: Top-20 customers by total spend | 152.82 | 40.96 | **3.73×** | YES |
| Q5: Per-customer + tier count & spend (key-subsumed) | 222.42 | 58.93 | **3.77×** | YES |
| Q6: Filtered `LEFT JOIN` (`outerToInner` + coalesced) | 22.39 | 9.86 | **2.27×** | YES |
| **Total Workload** | **540.95** | **164.65** | **3.29×** | **ALL OK** |

Reproduce locally (requires PostgreSQL and `pglast` in `.venv`):

```bash
lake build flink-workload
.venv/bin/python tools/pg_cdc_bench.py --orders 1000000 --customers 50000
```

#### Live PostgreSQL 14.17 Customer 360 (C360) 12-Join Snowflake Benchmark (`1,000,000 orders × 13 tables`)

A 13-table Customer 360 snowflake schema (`orders` + 12 versioned dimension tables: `customers`, `segments`, `regions`, `countries`, `products`, `categories`, `brands`, `suppliers`, `stores`, `channels`, `promotions`, `payment_methods`) with **8 queries of 12 joins each** (**96 joins total**). Compiled via `pglast` → `Sql.optimizeFor` → `compileMultiQuery` into **73 Flink DAG nodes, 6 coalesced sinks, and 13 `postgres-cdc` sources**, timed with server-side `EXPLAIN (ANALYZE, FORMAT JSON)` (median of 5 runs after warm-up):

| Query (each has 12 joins) | Baseline (ms) | Materialized (ms) | Speedup | Exact Match? |
|---|---:|---:|---:|:---:|
| Q1: High-value full C360 feed (`> 900`) | 33.44 | 14.39 | **2.32×** | YES |
| Q2: VIP C360 feed (`>= 970`, range-subsumed by Q1) | 0.93 | 0.02 | **44.19×** | YES |
| Q3: Revenue by segment (60s tumble rollup) | 384.92 | 0.08 | **4,637.60×** | YES |
| Q4: Revenue by segment + channel (group-key subsumed) | 428.55 | 0.10 | **4,511.07×** | YES |
| Q5: Revenue by category + brand | 411.44 | 0.63 | **649.98×** | YES |
| Q6: Revenue by country + payment method | 403.76 | 0.19 | **2,081.25×** | YES |
| Q7: Promo effectiveness by channel + promo | 424.79 | 0.28 | **1,533.54×** | YES |
| Q8: Filtered `LEFT JOIN` C360 (`outerToInner` rewrite) | 33.93 | 8.89 | **3.82×** | YES |
| **Total 8-Query Workload (96 joins eliminated)** | **2,121.77** | **24.59** | **86.30×** | **ALL OK** |

Reproduce locally:

```bash
.venv/bin/python tools/c360_bench.py --orders 1000000 --customers 50000
```

#### Full PostgreSQL Workload Analyzer (`DDL` + `INSERT`/`UPSERT`/`UPDATE`/`DELETE` + Hundreds of `SELECT`s)

[tools/pg_full_workload.py](tools/pg_full_workload.py) consumes an entire PostgreSQL workload (`.sql` files, directories, or live `information_schema` introspection) containing `CREATE TABLE`, `ALTER TABLE`, `INSERT`, `INSERT ... ON CONFLICT DO UPDATE`, `UPDATE`, `DELETE`, `TRUNCATE`, and hundreds of `SELECT` queries (`WITH` CTEs, `HAVING`, `UNION ALL`, correlated `EXISTS` / `IN (SELECT ...)`, `$1`/`$2` bind parameters, `IN`, `BETWEEN`, `CASE WHEN`, `COALESCE`, `LIKE`/`ILIKE`, `LOWER`/`UPPER`/`LENGTH`/`CONCAT`/`DATE_TRUNC`/`EXTRACT`/`NOW()`, `LEFT`/`RIGHT`/`USING` joins, `SELECT *`):

- **Automatic DML & Join-Role Inference**:
  - Plain `INSERT`-only fact tables with timestamps → `appendStream` + `WATERMARK` (bounded `TUMBLE` windows & `FOR SYSTEM_TIME AS OF` temporal joins).
  - Tables receiving `UPDATE`, `DELETE`, `TRUNCATE`, or `ON CONFLICT DO UPDATE` → mutable `versionedTable` (retract-capable `streamJoin`, `upsertAgg`, and composite PK-keyed PostgreSQL upsert sinks).
  - Dimension tables looked up by `PRIMARY KEY` → `versionedTable` lookup tables.
- **Scalable Compilation & Cost-Based Budget**: deduplicates identical query shapes, supports `--max-shapes N` / `--min-frequency K` to materialize only the highest-impact sinks, keeps `$1` bind params & volatile `NOW()` in residual PostgreSQL `WHERE` (with automatic B-tree indexing), and gracefully passes through remaining exotic queries (e.g., `OVER (...)` window functions, `COUNT(DISTINCT)`).
- **Deployable Artifacts & Live Materialization**: writes `flink_pipeline.sql`, `pg_sinks.sql`, `pg_rewritten.sql`, and `workload_report.json` (`--out-dir`), and optionally materializes the new tables directly into PostgreSQL (`--apply-pg`).

```bash
# Analyze a full SQL workload and write Flink + PostgreSQL artifacts (optionally --apply-pg)
.venv/bin/python tools/pg_full_workload.py workload.sql --out-dir build/flink_workload --max-shapes 50 --apply-pg

# Run the PostgreSQL SQL coverage suite ($1/$2 params, HAVING, UNION ALL, EXISTS, IN-subquery, CTEs, ILIKE, NOW(), --max-shapes)
.venv/bin/python tools/pg_sql_coverage_test.py

# Run the 255-query full-DML live PostgreSQL verification & benchmark (73 ms compile, 12.32x total / 21.0x materialized speedup, 100% exact before & after INSERT/UPSERT/UPDATE/DELETE)
.venv/bin/python tools/pg_full_workload_bench.py --orders 200000 --clicks 400000 --customers 20000
```

See [PARTIAL_MATERIALIZATION.md](PARTIAL_MATERIALIZATION.md) for architecture details, Flink SQL nuances, and the full list of proved theorems.

## Building

Use the pinned Lean `v4.19.0` toolchain via `elan`. Lake builds optimized
executables at `.lake/build/bin/cypher-lean` and `.lake/build/bin/cypher-lower`.

```bash
make release
make proofs
make test
```

The CLI takes an S-expression mapping file and reads Cypher from standard input.
Use `--emit ast|graph|explain|ir|sql` to select the output. AST, Graph IR, and
SQL IR are S-expressions. `--emit sql` still emits PostgreSQL text.

```bash
./.lake/build/bin/cypher-lean examples/mapping.sexp --emit sql < examples/optional.cypher
printf 'RETURN $n AS n\n' | ./.lake/build/bin/cypher-lean examples/mapping.sexp --params '(map (n 7))' --emit sql
```

Maps use `(map (key value) ...)` and lists use `(list value ...)`.
Strings use double quotes and backslash escapes. Numbers, `true`, `false`,
and `null` are bare atoms. Quote map keys containing spaces or punctuation.
For example, `(map (name "Ada") (scores (list 12 19)))` is a map with a string
and a list. Convert existing JSON with `python3 tools/sexp.py < old.json > mapping.sexp`.

The no-argument `cypher-lower` executable accepts a map containing `plan`
and `mapping` and emits `(map (query ...))`. The spec server reads one
S-expression per line and replies in the same format.

To run the openCypher specification against a TCK catalog, use Python 3
with `lark` and `json5`.

```bash
python3 tools/tck_spec.py --catalog /path/to/catalog.json
```

## Trust boundary

The SQL IR lowering and optimization theorems start from Graph IR. The
Cypher elaboration theorems apply to the core fragment described above.
The Lean text parser, runtime elaboration extensions, and SQL text
renderer are checked by tests. Agreement with PostgreSQL also depends on
its implementation of the modeled SQL operations and on the database
satisfying the mapping constraints.
