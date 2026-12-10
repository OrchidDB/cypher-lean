# Optimizations

Every pass is proved to keep rows, duplicate counts and order on valid databases.
The exception is top-level join reordering, which keeps the rows but may return them in any order the openCypher contract allows.
The entry point is `optimizeFor` / `optimizeWith` in `CypherLean/Optimize/Pipeline.lean`.

## Graph IR and lowering

| Name | File | What it does |
|---|---|---|
| History elision | `HistoryElide.lean`, `Passes.lean` | Drops the visited-edge history from expansions whose relationship types are pairwise disjoint, as long as nothing reads the history. |
| Split trail | `Lower.lean` (`splitTrail`), `Proof/SplitTrail.lean` | Lowers a two-type unbounded trail as a functional cross-label first hop followed by a recursion over one label only. |

## Trail shaping (pipeline step 0)

| Name | File | What it does |
|---|---|---|
| Recursive trail reduction | `RecTrailReduce.lean`, `SchemaShapes.lean` | Over relationships declared `unchained`, turns `WITH RECURSIVE` into a one-hop join, a depth 0 ∪ depth 1 union, or an empty table, depending on `minDepth`. |
| Acyclic history drop | `SchemaShapes.lean` | On acyclic relationships, the renderer leaves the visited-edge history out of the recursive CTE. |
| Reachability EXISTS | `ReachExists.lean` | Turns `EXISTS { (a)-[:R*]->(b) }` into deduplicated key reachability instead of enumerating every trail. |
| Reach direction | `ReachDirection.lean` | Runs that reachability backwards from `b` when the plan choice prefers it. The choice never changes results. |

## Decorrelation (pipeline step 1, `decorrelateAll`, applied in this order)

| Name | File | What it does |
|---|---|---|
| COUNT decorrelation | `CountDecorrelate.lean` | Turns a correlated `COUNT(*)` subquery into a `LEFT JOIN` on a grouped derived table. |
| Filter pull-up | `PullupDecorrelate.lean` | Lifts correlated filters out of a `LATERAL` subquery into the outer `WHERE`, exposing the key columns, so the subquery is no longer correlated. |
| UNION pull-up | `UnionPullup.lean` | Does the same filter pull-up through every branch of a `UNION ALL`. |
| Recursive predicate pushdown | `RecPushdown.lean` | Pushes outer equalities on hop-invariant key columns (such as `tenant`) into the base case and every step of the recursion. |
| LATERAL → derived | `Decorrelate.lean` | Turns any remaining uncorrelated `LATERAL` into a plain derived table. |
| Magic sets | `MagicSets.lean` | Seeds a recursive trail with the distinct origin keys and runs it once, set-at-a-time, instead of once per outer row. The plan choice decides whether to apply it. |
| Outer → inner join | `OuterToInner.lean` | Turns a `LEFT JOIN` into an inner join when a `WHERE` conjunct rejects NULLs on its columns. |
| EXISTS semijoin | `ExistsSemijoin.lean` | Strips `ORDER BY`/`DISTINCT` inside `EXISTS` and stops at the first witness (`LIMIT 1`). |

After decorrelation, `checkOutput` re-checks the output contract.

## Join removal (pipeline step 2)

| Name | File | What it does |
|---|---|---|
| PK–FK join elimination | `JoinElim.lean` | Drops a join from a relationship to its endpoint node table when only key columns are read. Referential integrity makes the join 1:1. |
| OPTIONAL elimination | `OptionalElim.lean`, `Passes.lean` | Drops a trailing `LEFT JOIN` whose columns are never read when unique keys guarantee it matches at most one row. |

## Simplification and ordering (pipeline steps 4–5)

| Name | File | What it does |
|---|---|---|
| Filter simplifier | `Rewrite.lean` | A derivation-producing rewriter that drops `WHERE TRUE`, splits, merges and swaps conjuncts, removes identity derived tables, and rewrites inside `UNION ALL` branches. |
| Join order (EXISTS) | `JoinOrder.lean` | Reorders base tables inside `EXISTS` as the plan choice asks, keeping results exactly the same. |
| Join order (top level) | `JoinOrder.lean`, `OrderContract.lean` | Reorders the outermost `FROM`. It returns the same rows; only the order of unsorted rows and `ORDER BY` ties can change. |

## Rendering

| Name | File | What it does |
|---|---|---|
| Inner join placement | `InnerJoin.lean` | Moves `WHERE` conjuncts that span two sides into `INNER JOIN … ON`. |

## Cost model (unproved, and does not need a proof)

| Name | File | What it does |
|---|---|---|
| Plan choice from stats | `Cost.lean` | Estimates selectivity, magic-set seed counts and reachability start degree to fill in `PlanChoice` (magic sets, reach direction, join order). It can only change speed, never results. |

---

## Candidate optimizations (ranked by impact)

Ranked by real-world PostgreSQL speedup (excluding passes already in progress such as leading-node PK–FK elimination and join reordering under global `COUNT`).

| Rank | Optimization | Typical speedup | Proof effort | Unlocks other passes? |
|---:|---|---|---|---|
| 1 | Deduplicated reachability for `DISTINCT`, `COUNT(DISTINCT)`, filtered `EXISTS`, `*0..` | 100× – ∞ (exp → poly) | Medium (reuses `ReachExists.lean`) | — |
| 2 | Target-seeded / reverse magic recursion + `keyFilters` on `reach` | 10× – 1000× | Medium (reuses `MagicSets.lean` + `Observes`) | Uses `Cost.lean` |
| 3 | Stop `EXISTS` `LIMIT 1` from blocking PostgreSQL semi/anti-join pull-up | 5× – 100× | Trivial | Enables PG Hash Semi/Anti-Join |
| 4 | Pattern comprehension (`collect`) & general scalar aggregate decorrelation | 10× – 100× | Medium (reuses `CountDecorrelate.lean`) | — |
| 5 | Late materialization out of `WITH RECURSIVE` (`recTrail` / `magicRecTrail` / `reach`) | 2× – 5× | Medium (reuses `JoinElim.lean`) | Enables `JoinElim` on targets |
| 6 | Derived-table flattening & predicate pushdown (`WITH`, `GROUP BY`, `UNION ALL`, `walkQ`) | 2× – 50× | Medium–High | `JoinElim`, `JoinOrder`, `InnerJoin` |
| 7 | Column pruning + PK `GROUP BY` minimization & eager aggregation | 2× – 20× | Medium–High | Unlocks `JoinElim` after `WITH` |
| 8 | PK–FK join elimination inside `LEFT JOIN` + PK self-join elimination | 1.5× – 5× | Low–Medium | Shrinks `OPTIONAL MATCH` joins |
| 9 | Equivalence-class constant propagation & contradiction elimination | 1.5× – 10× | Low | Feeds `MagicSets`, `Cost`, table fns |
| 10 | Redundant `DISTINCT` elimination & Top-K pushdown into `UNION ALL` | 2× – 10× | Low (`DISTINCT`) / Medium (Top-K) | — |

### 1. Deduplicated reachability beyond key-only `EXISTS`

`ReachExists.lean` currently applies only inside `EXISTS` when `minDepth = 1` and `WHERE` reads only target keys. `RETURN DISTINCT b`, `COUNT(DISTINCT b)`, `MIN`/`MAX` over `*1..`, `*0..`, and `EXISTS { MATCH (a)-[:R*1..]->(b) WHERE b.status = 'active' }` still lower to `WITH RECURSIVE ... UNION ALL` with `_visited` (exponential trail enumeration in cycles).

```cypher
MATCH (a:Person)-[:KNOWS*1..]->(b:Person)
WHERE a.id = 1
RETURN DISTINCT b.id AS id, b.name AS name
```

Before (enumerates all edge-distinct trails, then deduplicates):
```sql
SELECT DISTINCT "t0_1"."t.id" AS "id", "t0_1"."t.name" AS "name"
FROM "people" AS "t0_0"
INNER JOIN (
  WITH RECURSIVE "__rec" ("_depth", "_visited", "__mk0", "t.id", "t.name") AS (
    SELECT 0, ARRAY[]::TEXT[], "_m"."__mk0", "_t"."id", "_t"."name"
    FROM (SELECT DISTINCT "id" AS "__mk0" FROM "people" WHERE "id" = 1) AS "_m"
    INNER JOIN "people" AS "_t" ON "_m"."__mk0" = "_t"."id"
    UNION ALL
    SELECT "_r"."_depth" + 1, "_r"."_visited" || to_jsonb(ARRAY["_e"."eid"::TEXT])::TEXT,
           "_r"."__mk0", "_t"."id", "_t"."name"
    FROM "__rec" AS "_r"
    INNER JOIN "knows" AS "_e" ON "_r"."t.id" = "_e"."src_id"
    INNER JOIN "people" AS "_t" ON "_e"."dst_id" = "_t"."id"
    WHERE NOT (to_jsonb(ARRAY["_e"."eid"::TEXT])::TEXT = ANY("_r"."_visited"))
  )
  SELECT "__mk0", "t.id", "t.name" FROM "__rec" WHERE "_depth" >= 1
) AS "t0_1" ON "t0_0"."id" = "t0_1"."__mk0"
WHERE "t0_0"."id" = 1
```

After (polynomial `UNION` reachability + single outer node lookup):
```sql
SELECT DISTINCT "t0_2"."id" AS "id", "t0_2"."name" AS "name"
FROM "people" AS "t0_0"
INNER JOIN (
  WITH RECURSIVE "__reach" ("__mk0", "t.id") AS (
    SELECT "_e"."src_id", "_e"."dst_id"
    FROM (SELECT DISTINCT "id" AS "__mk0" FROM "people" WHERE "id" = 1) AS "_m"
    INNER JOIN "knows" AS "_e" ON "_m"."__mk0" = "_e"."src_id"
    UNION
    SELECT "_r"."__mk0", "_e"."dst_id"
    FROM "__reach" AS "_r"
    INNER JOIN "knows" AS "_e" ON "_r"."t.id" = "_e"."src_id"
  )
  SELECT "__mk0", "t.id" FROM "__reach"
) AS "t0_1" ON "t0_0"."id" = "t0_1"."__mk0"
INNER JOIN "people" AS "t0_2" ON "t0_1"."t.id" = "t0_2"."id"
WHERE "t0_0"."id" = 1
```

**Proof:** Reuses `exists_trail_iff_reachable` (`ReachExists.lean`); exact for `EXISTS` / `COUNT(DISTINCT)` and sound under `Observes` for `SELECT DISTINCT`.

---

### 2. Target-seeded (reverse) magic recursion for unbounded trails

`MagicSets.lean` only seeds from the source (`a`), and `ReachDirection.lean` only reverses `EXISTS` reachability. When a filter is selective on the target `b`, `magicSets` seeds with every row of `a` and traverses the whole graph before filtering in the outer `WHERE`. (Separately, adding `keyFilters` to `Item.reach` lets `RecPushdown` push invariant partition keys like `tenant = 42` into reachability `EXISTS` as well.)

```cypher
MATCH (a:Person)-[:KNOWS*1..]->(b:Person)
WHERE b.email = 'alice@example.com'
RETURN a.name AS a, b.name AS b
```

Before (seeds all people, filters `b.email` outside the CTE):
```sql
SELECT "t0_0"."name" AS "a", "t0_1"."t.name" AS "b"
FROM "people" AS "t0_0"
INNER JOIN (
  WITH RECURSIVE "__rec" ... AS (
    SELECT 0, ..., "_m"."__mk0", "_t".*
    FROM (SELECT DISTINCT "id" AS "__mk0" FROM "people") AS "_m"
    INNER JOIN "people" AS "_t" ON "_m"."__mk0" = "_t"."id"
    UNION ALL
    ... INNER JOIN "knows" AS "_e" ON "_r"."t.id" = "_e"."src_id" ...
  )
  SELECT ... FROM "__rec" WHERE "_depth" >= 1
) AS "t0_1" ON "t0_0"."id" = "t0_1"."__mk0"
WHERE "t0_1"."t.email" = 'alice@example.com'
```

After (seeds from the selective target, walks `dst_id -> src_id`):
```sql
SELECT "t0_0"."name" AS "a", "t0_1"."b_name" AS "b"
FROM (
  WITH RECURSIVE "__rec" ("_depth", "_visited", "src_id", "b_id", "b_name") AS (
    SELECT 0, ARRAY[]::TEXT[], "id", "id", "name"
    FROM "people"
    WHERE "email" = 'alice@example.com'
    UNION ALL
    SELECT "_r"."_depth" + 1, "_r"."_visited" || to_jsonb(ARRAY["_e"."eid"::TEXT])::TEXT,
           "_e"."src_id", "_r"."b_id", "_r"."b_name"
    FROM "__rec" AS "_r"
    INNER JOIN "knows" AS "_e" ON "_r"."src_id" = "_e"."dst_id"
    WHERE NOT (to_jsonb(ARRAY["_e"."eid"::TEXT])::TEXT = ANY("_r"."_visited"))
  )
  SELECT "src_id", "b_name" FROM "__rec" WHERE "_depth" >= 1
) AS "t0_1"
INNER JOIN "people" AS "t0_0" ON "t0_0"."id" = "t0_1"."src_id"
```

**Proof:** Reversing an edge-distinct trail is a bijection on simple trails (exact multiset preservation under `Observes` + `RefIntegrity`), chosen by `PlanChoice` via `Cost.lean`.

---

### 3. Stop `EXISTS` `LIMIT 1` from blocking PostgreSQL semi/anti-join pull-up

`ExistsSemijoin.lean` appends `LIMIT 1` to every ungrouped `EXISTS (...)` subquery. In PostgreSQL, `pull_up_sublinks` refuses to decorrelate `EXISTS` / `NOT EXISTS` into a Hash Semi-Join or Hash Anti-Join when the subquery contains `LIMIT`, forcing a correlated per-row `SubPlan`.

```cypher
MATCH (p:Person)
WHERE NOT EXISTS { MATCH (p)-[:KNOWS]->(:Employee) }
RETURN p.name
```

Before (`LIMIT 1` blocks Hash Anti-Join in PostgreSQL):
```sql
SELECT "t0_0"."display_name"
FROM "people" AS "t0_0"
WHERE NOT EXISTS (
  SELECT 1 AS "one"
  FROM "links" AS "t1_0"
  WHERE "t0_0"."id" = "t1_0"."person_id"
  LIMIT 1
)
```

After (strip `ORDER BY`/`DISTINCT` without adding `LIMIT 1`, or gate `LIMIT 1` behind `PlanChoice` for tiny outers / recursive subqueries):
```sql
SELECT "t0_0"."display_name"
FROM "people" AS "t0_0"
WHERE NOT EXISTS (
  SELECT 1 AS "one"
  FROM "links" AS "t1_0"
  WHERE "t0_0"."id" = "t1_0"."person_id"
)
```

**Proof:** Already covered by `evalSelect_isEmpty_limitOne` in `ExistsSemijoin.lean`.

---

### 4. Decorrelate pattern comprehensions and general scalar aggregates

`CountDecorrelate.lean` only handles `LATERAL` `COUNT(*)` subqueries. Pattern comprehensions (`Lower.lean`, lowered as correlated `.sub (SELECT collectList(...))`) and correlated `COUNT(x)`, `COUNT(DISTINCT x)`, `SUM`, `AVG`, `MIN`, `MAX` still execute once per outer row.

```cypher
MATCH (p:Person)
RETURN p.name AS person,
       [(p)-[:KNOWS]->(e:Employee) | e.name] AS friends
```

Before (correlated scalar subquery per `Person`):
```sql
SELECT "t0_0"."display_name" AS "person",
  (SELECT COALESCE(ARRAY_AGG("t1_1"."display_name"), '{}')
   FROM "links" AS "t1_0"
   INNER JOIN "employees" AS "t1_1" ON "t1_0"."employee_id" = "t1_1"."id"
   WHERE "t0_0"."id" = "t1_0"."person_id") AS "friends"
FROM "people" AS "t0_0"
```

After (single grouped `LEFT JOIN` + empty-group identity):
```sql
SELECT "t0_0"."display_name" AS "person",
       COALESCE("t0_1"."friends", '{}') AS "friends"
FROM "people" AS "t0_0"
LEFT OUTER JOIN (
  SELECT "t1_0"."person_id" AS "__ck0",
         COALESCE(ARRAY_AGG("t1_1"."display_name"), '{}') AS "friends"
  FROM "links" AS "t1_0"
  INNER JOIN "employees" AS "t1_1" ON "t1_0"."employee_id" = "t1_1"."id"
  GROUP BY "t1_0"."person_id"
) AS "t0_1" ON "t0_0"."id" = "t0_1"."__ck0"
```

**Proof:** Parameterize `CountDecorrelate.lean` by each aggregate's empty-group value (`COUNT`/`SUM` → `0`, `COLLECT` → `[]`, `MIN`/`MAX`/`AVG` → `NULL`).

---

### 5. Late materialization out of `WITH RECURSIVE` loops

In `Render.lean`, `recTrail`, `magicRecTrail`, and `reach` all join `INNER JOIN targetTable AS "_t"` on **every hop** inside `WITH RECURSIVE`, and `recTrail`/`magicRecTrail` copy every mapped property column (`nodeCols nm`) into the working table on every hop. In `reach`, `"_t"` is joined solely to project `"_t"."id"`, which equals `"_e"."dst_id"`.

```cypher
MATCH (a:Person)-[:KNOWS*1..]->(b:Person)
WHERE a.id = 1
RETURN b.name AS name
```

Before (`people` joined and wide columns copied at every intermediate hop):
```sql
WITH RECURSIVE "__rec" ("_depth", "_visited", "t.id", "t.name", "t.bio", ...) AS (
  ...
  UNION ALL
  SELECT "_r"."_depth" + 1, ..., "_t"."id", "_t"."name", "_t"."bio", ...
  FROM "__rec" AS "_r"
  INNER JOIN "knows" AS "_e" ON "_r"."t.id" = "_e"."src_id"
  INNER JOIN "people" AS "_t" ON "_e"."dst_id" = "_t"."id"
  WHERE ...
)
SELECT "t.id", "t.name", "t.bio", ... FROM "__rec" WHERE "_depth" >= 1
```

After (edge-only recursion on keys; join `people` once outside for `_depth >= minDepth`, or not at all if only `b.id` is read):
```sql
SELECT "_t"."name" AS "name"
FROM (
  WITH RECURSIVE "__rec" ("_depth", "_visited", "k0") AS (
    SELECT 0, ARRAY[]::TEXT[], "t0_0"."id"
    UNION ALL
    SELECT "_r"."_depth" + 1, ..., "_e"."dst_id"
    FROM "__rec" AS "_r"
    INNER JOIN "knows" AS "_e" ON "_r"."k0" = "_e"."src_id"
    WHERE ...
  )
  SELECT "k0" FROM "__rec" WHERE "_depth" >= 1
) AS "_rec"
INNER JOIN "people" AS "_t" ON "_rec"."k0" = "_t"."id"
```

**Proof:** Exact preservation under `ValidDb` + `RefIntegrity` (reusing the 1:1 FK-to-PK lemma from `JoinElim.lean`).

---

### 6. Derived-table flattening & predicate pushdown (`WITH`, `GROUP BY`, `UNION ALL`, `walkQ`)

- **Flatten plain derived tables:** `PullupDecorrelate` / `UnionPullup` produce nested derived tables for bounded walks (`*2..2`, `*1..3`), and plain `WITH` clauses add derived wrappers. Merging plain derived tables (no `DISTINCT`, `GROUP BY`, `ORDER BY`, `OFFSET`/`LIMIT`) into the enclosing `SELECT` lets `JoinElim`, `JoinOrder`, and `InnerJoin` optimize across the boundary.
- **Predicate pushdown:** `WITH` aggregations (`Lower.lean`) place downstream `WHERE` predicates outside the `GROUP BY` subquery, aggregating every group before filtering. Pushing predicates that depend only on `GROUP BY` keys (or `UNION ALL` / `DISTINCT` projected columns) below the barrier filters before joining and aggregating.

```cypher
MATCH (p:Person)-[:WORKS_AT]->(c:Company)
WITH c, count(p) AS headcount
WHERE c.country = 'US' AND headcount > 10
RETURN c.name AS company, headcount
```

Before (aggregates all companies, filters `c.country = 'US'` afterwards):
```sql
SELECT "t0_0"."c.name" AS "company", "t0_0"."headcount" AS "headcount"
FROM (
  SELECT "t1_2"."id" AS "c.id", "t1_2"."name" AS "c.name", "t1_2"."country" AS "c.country",
         COUNT("t1_0"."id") AS "headcount"
  FROM "people" AS "t1_0"
  INNER JOIN "jobs" AS "t1_1" ON "t1_0"."id" = "t1_1"."person_id"
  INNER JOIN "companies" AS "t1_2" ON "t1_1"."company_id" = "t1_2"."id"
  GROUP BY "t1_2"."id", "t1_2"."name", "t1_2"."country"
) AS "t0_0"
WHERE "t0_0"."c.country" = 'US' AND "t0_0"."headcount" > 10
```

After (`c.country = 'US'` pushed below `GROUP BY`; `headcount > 10` stays outside):
```sql
SELECT "t0_0"."c.name" AS "company", "t0_0"."headcount" AS "headcount"
FROM (
  SELECT "t1_2"."id" AS "c.id", "t1_2"."name" AS "c.name",
         COUNT("t1_1"."person_id") AS "headcount"
  FROM "companies" AS "t1_2"
  INNER JOIN "jobs" AS "t1_1" ON "t1_1"."company_id" = "t1_2"."id"
  WHERE "t1_2"."country" = 'US'
  GROUP BY "t1_2"."id", "t1_2"."name"
) AS "t0_0"
WHERE "t0_0"."headcount" > 10
```

**Proof:** Exact `evalQuery` preservation; predicates depending only on non-empty `GROUP BY` keys commute with grouping because every row in a group shares the same key tuple.

---

### 7. Column pruning, PK `GROUP BY` minimization, and eager aggregation

`groupItem` and `stageSlot` in `Lower.lean` project and `GROUP BY` **every** mapped column of a node (`nodeCols nm`). This forces PostgreSQL to hash/sort wide unread columns and blocks `JoinElim` when only the key is read downstream. Even when non-key properties are read, **eager aggregation** can group on the narrow edge FK first and join the node table once per group.

```cypher
MATCH (p:Person)-[:KNOWS]->(e:Employee)
RETURN p.name AS name, count(e) AS degree
```

Before (joins all edge rows with wide `people` rows, groups by every `Person` column):
```sql
SELECT "t0_0"."p.name" AS "name", "t0_0"."degree" AS "degree"
FROM (
  SELECT "t1_0"."id" AS "p.id", "t1_0"."name" AS "p.name", "t1_0"."bio" AS "p.bio", ...,
         COUNT("t1_1"."employee_id") AS "degree"
  FROM "people" AS "t1_0"
  INNER JOIN "links" AS "t1_1" ON "t1_0"."id" = "t1_1"."person_id"
  GROUP BY "t1_0"."id", "t1_0"."name", "t1_0"."bio", ...
) AS "t0_0"
```

After (aggregate on narrow FK first, join `people` once per distinct person):
```sql
SELECT "t0_1"."name" AS "name", "t0_0"."degree" AS "degree"
FROM (
  SELECT "t1_0"."person_id" AS "__pk0", COUNT("t1_0"."employee_id") AS "degree"
  FROM "links" AS "t1_0"
  GROUP BY "t1_0"."person_id"
) AS "t0_0"
INNER JOIN "people" AS "t0_1" ON "t0_0"."__pk0" = "t0_1"."id"
```

**Proof:** Live-column dependency tracking (retaining PKs across `DISTINCT` so distinct nodes are never merged) plus `ValidDb` (`UniqueNodeKeys`) + `RefIntegrity` for eager aggregation.

---

### 8. PK–FK join elimination inside `LEFT JOIN` and PK self-join elimination

`JoinElim.lean` skips `.leftJoin` entries, so `OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee)` always joins `employees` even when only `e.id` or `count(e)` is read. Similarly, two scans of the same node table equated on their PK (e.g. cycle closures) can be merged into one scan.

```cypher
MATCH (p:Person)
OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee)
RETURN p.name AS person, count(e) AS friend_count
```

Before (`employees` joined inside `LEFT OUTER JOIN` only to count `e.id`):
```sql
SELECT "t0_0"."display_name" AS "person", COUNT("t0_2"."id") AS "friend_count"
FROM "people" AS "t0_0"
LEFT OUTER JOIN ("links" AS "t0_1" CROSS JOIN "employees" AS "t0_2")
  ON "t0_0"."id" = "t0_1"."person_id" AND "t0_1"."employee_id" = "t0_2"."id"
GROUP BY "t0_0"."id", "t0_0"."display_name"
```

After (`employees` dropped; `t0_1.employee_id` is NULL iff the optional match missed):
```sql
SELECT "t0_0"."display_name" AS "person", COUNT("t0_1"."employee_id") AS "friend_count"
FROM "people" AS "t0_0"
LEFT OUTER JOIN "links" AS "t0_1"
  ON "t0_0"."id" = "t0_1"."person_id"
GROUP BY "t0_0"."id", "t0_0"."display_name"
```

**Proof:** Exact `evalQuery` preservation under `ValidDb` + `RefIntegrity`.

---

### 9. Equivalence-class constant propagation & contradiction elimination

`Rewrite.lean` currently drops `WHERE TRUE` and splits/merges/swaps `AND`s, but does not propagate equalities across joins (`a.id = e.src_id AND a.id = 7` ⇒ `e.src_id = 7`), eliminate redundant `IS NOT NULL` on PKs, or short-circuit contradictory filters (`a.id = 1 AND a.id = 2`, conflicting single-column subtypes).

```cypher
MATCH (a:Person)-[:KNOWS]->(b:Person)
WHERE a.id = 7 AND b.id = a.id
RETURN b.name
```

Before:
```sql
SELECT "t0_2"."name"
FROM "people" AS "t0_0"
INNER JOIN "knows" AS "t0_1" ON "t0_0"."id" = "t0_1"."src_id"
INNER JOIN "people" AS "t0_2" ON "t0_1"."dst_id" = "t0_2"."id"
WHERE "t0_0"."id" = 7 AND "t0_2"."id" = "t0_0"."id"
```

After (exposes constants directly on every table for indexes, `MagicSets`, and `Cost`):
```sql
SELECT "t0_2"."name"
FROM "people" AS "t0_0"
INNER JOIN "knows" AS "t0_1" ON "t0_0"."id" = "t0_1"."src_id"
INNER JOIN "people" AS "t0_2" ON "t0_1"."dst_id" = "t0_2"."id"
WHERE "t0_0"."id" = 7 AND "t0_1"."src_id" = 7 AND "t0_1"."dst_id" = 7 AND "t0_2"."id" = 7
```

**Proof:** Exact `RewritesTo` derivation via `filterEquiv` using transitivity of `cmpCell .eq` on non-NULL values.

---

### 10. Redundant `DISTINCT` elimination & Top-K pushdown into `UNION ALL`

- **Redundant `DISTINCT`:** Under `ValidDb`, a query whose `SELECT` includes a unique key with no 1:N joins (or after `GROUP BY`) already produces unique rows; dropping `DISTINCT` avoids a sort/hash-aggregate.
- **Top-K pushdown into `UNION ALL`:** Bounded variable-length hops (`*1..3`) with `ORDER BY ... LIMIT k` materialize all branches before sorting. Pushing `ORDER BY ... LIMIT (offset + limit)` into each branch lets PostgreSQL use per-branch top-N index scans.

```cypher
MATCH (a:Person)-[:KNOWS*1..3]->(b:Person)
WHERE a.id = 1
RETURN b.id AS id, b.score AS score
ORDER BY score DESC, id ASC
LIMIT 10
```

After (each branch yields at most 10 rows before merging):
```sql
SELECT "t0_0"."id", "t0_0"."score"
FROM (
  (SELECT ... FROM "knows" ... ORDER BY 2 DESC, 1 ASC LIMIT 10)
  UNION ALL
  (SELECT ... FROM "knows" JOIN "knows" ... ORDER BY 2 DESC, 1 ASC LIMIT 10)
  UNION ALL
  (SELECT ... FROM "knows" JOIN "knows" JOIN "knows" ... ORDER BY 2 DESC, 1 ASC LIMIT 10)
) AS "t0_0"
ORDER BY 2 DESC, 1 ASC
LIMIT 10
```

**Proof:** `DISTINCT` elimination follows from `ValidDb` (`UniqueNodeKeys`); Top-K pushdown uses `Scalar.OrderLaws` (exact with a unique tie-breaker, or under `Observes`).

---

### 11. Incremental View Maintenance (Feldera / Generalized DBSP) & Streaming Engine Transformations (Arroyo / Flink / ksqlDB)

Beyond batch relational and columnar optimizations, `cypher-lean` formalizes and generalizes the **DBSP** (Database Stream Processor — Budiu et al., VLDB 2023) algorithmic foundation underlying **Feldera**, alongside the streaming planner transformations of **Arroyo**, **Apache Flink**, and **Confluent ksqlDB**.

#### A. Generalized DBSP Kernel (`CypherLean/Materialize/DbspDelta.lean` & `DbspGeneralized.lean`, zero `sorry`)

Rather than restricting incremental view maintenance to integer $\mathbb{Z}$-sets ($\alpha \to \mathbb{Z}$), `DbspGeneralized.lean` lifts the entire DBSP calculus to **arbitrary abelian groups `AbGroup G`** and **`K`-relations `KRel R α := α → R` over any commutative ring `CommRing R`** — unifying integer $\mathbb{Z}$-sets, provenance rings, weighted graph adjacency matrices, multi-tenant delta streams, and product groups `G × H` for mutually recursive circuits.

| Transformation / Algebraic Law | Lean 4 Theorem (0 `sorry`) | Algorithmic Payoff |
|---|---|---|
| **Fundamental Theorem of DBSP** ($I \circ D = \mathrm{id}$, $D \circ I = \mathrm{id}$) | `gIntegrate_diff`, `gDiff_integrate` | Exact lossless conversion between snapshot streams and delta streams over any `AbGroup G`. |
| **Arbitrary-Operator Chain Rule** ($(Q_2 \circ Q_1)^\Delta = Q_2^\Delta \circ Q_1^\Delta$) | `gIncr_comp` | Compositional incrementalization of arbitrary (including non-linear and stateful) query pipelines. |
| **Stateless Linear Incrementalization** ($(\uparrow f)^\Delta = \uparrow f$) | `gIncr_linear`, `zIncrementalize_zFilter`, `zIncrementalize_zProject`, `zIncrementalize_zGroupCount`, `zIncrementalize_zGroupSum` | Filters, projections, unions, `COUNT`, `SUM`, and `CREATE LINEAR AGGREGATE` maintain **zero state**. |
| **Bilinear & Ring-Generalized Join Delta** ($\Delta(A \bowtie_R B) = z^{-1}A \bowtie \Delta B + \Delta A \bowtie z^{-1}B + \Delta A \bowtie \Delta B$) | `gIncr_bilinear`, `kJoinStream_delta`, `zEquiJoin_delta` | Exact 3-term incremental join over any `CommRing R` (standard $\mathbb{Z}$-sets, provenance-annotated joins, weighted graph joins). |
| **Non-Linear `DISTINCT` Incrementalization** ($\mathrm{distinct}^\Delta(ds)[t] = H(z^{-1}(I(ds))[t], ds[t])$) | `zDistinct_delta`, `zDistinct_incr`, `zDistinct_idempotent` | Exact incremental `SELECT DISTINCT` via Feldera's threshold operator `H(prev, Δ)` without full-table re-scans. |
| **`append_only` Zero-Retraction Specialization** | `zDistinct_appendOnly`, `zStreamIntegrate_nonneg_of_appendOnly` | On `append_only` tables (`∀ t x, 0 ≤ ds t x`), `distinct^Δ` never emits `-1` retractions and simplifies to a one-sided membership check. |
| **`LATENESS` / Watermark Trace GC Soundness** | `zBoundedTimeJoin_gc_sound` | Evicting join trace rows with `ts₁ < watermark - lateness - windowBound` yields **bit-identical** outputs (`IntegrateTraceRetainKeys/Values`). |
| **Bounded Rolling Window O(1) Maintenance** | `zRollingWindow_diff` | `RANGE BETWEEN L PRECEDING AND CURRENT ROW` updates in O(1) via `D(W_L(ds))[t] = ds[t] - ds[t - (L + 1)]`. |
| **Recursive View Fixed-Point DBSP (`DECLARE RECURSIVE VIEW`)** | `zFixN_idempotent_at_fixpoint`, `zFixN_monotone`, `zFixN_delta_zero_noop` | Proves fixed-point stabilization, monotone convergence (unifying Feldera recursive views with Cypher graph reachability), and zero-delta skipping. |
| **Temporal `ASOF JOIN` Trace Compaction** | `asofJoin_gc_sound` | Proves evicting right-side entries older than the latest match at watermark `w` preserves exact `ASOF JOIN` results for all future probes `t₁ ≥ w`. |

#### B. Arroyo & Streaming Engine Transformations

`cypher-lean` symmetrically parses, elaborates into the unified `GraphIR.Plan`, optimizes, and renders across **Arroyo**, **Feldera**, **Flink SQL**, **Spark Structured Streaming**, and **ksqlDB**:

- **Arroyo (`ArroyoSystems/arroyo`)**: `CREATE TABLE ... WITH (connector = ..., event_time_field = ..., watermark_field = ...)`, `WATERMARK FOR col [AS expr]`, `METADATA FROM '...' [PRIMARY KEY]`, scalar `tumble(...)` / `hop(...)` / `session(...)` windowing, Debezium updating tables/aggregates, and lookup-table enrichment joins — lowered to `GraphIR.Node.streamWindowAgg` / `streamTemporalJoin` and rendered natively via `renderUnifiedArroyo`.
- **Feldera (`feldera/feldera`)**: `CREATE TABLE ... (col TYPE LATENESS expr, ...) WITH ('materialized' = 'true', 'append_only' = 'true', 'expected_size' = '...')`, `CREATE [LOCAL | MATERIALIZED] VIEW`, `DECLARE RECURSIVE VIEW`, `LATENESS view.col expr`, `TABLE(TUMBLE/HOP/SESSION(...))`, `ASOF JOIN ... MATCH_CONDITION ...`, and `renderDbspDeltaSql` — rendered natively via `renderUnifiedFeldera`.


