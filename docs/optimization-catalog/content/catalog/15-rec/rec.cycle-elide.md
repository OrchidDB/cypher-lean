---
id: "rec.cycle-elide"
title: "Eliding cycle checks and path history"
---

Recursive traversals often carry a history (an array of visited node or edge ids, or SQL's `CYCLE` clause) and test each new step against it. This costs on every row: the array grows with depth, the membership test is linear in it, and rows are wider, which also makes set-semantics deduplication more expensive. The check serves two distinct purposes, and each can be dropped under different conditions:

- *Termination* on cyclic data under bag semantics. Unnecessary if the recursion is bounded by depth, uses `UNION` set semantics over a finite domain, or the data is provably acyclic.
- *Semantics*: Cypher's relationship uniqueness (trail) or a user's "simple path" requirement. Unnecessary if no walk the recursion can take could repeat a relationship (or node) anyway, or if the consumer cannot observe the difference (see `rec.reach`).

#### Example

```sql
-- employees(id PK, manager_id REFERENCES employees, CHECK (manager_id < id))
-- before: Cypher (m {id:1})<-[:REPORTS_TO*]-(e) lowered with an edge-history check
WITH RECURSIVE r(id, path) AS (
  SELECT id, ARRAY[id] FROM employees WHERE manager_id = 1
  UNION ALL
  SELECT e.id, r.path || e.id FROM r JOIN employees e ON e.manager_id = r.id
  WHERE e.id <> ALL(r.path)
) SELECT id FROM r;
-- after: ids strictly increase along every step, so no cycle exists
WITH RECURSIVE r(id) AS (
  SELECT id FROM employees WHERE manager_id = 1
  UNION ALL
  SELECT e.id FROM r JOIN employees e ON e.manager_id = r.id
) SELECT id FROM r;
```

#### When it is valid

- Acyclicity must be *proved*, not assumed: a strictly monotone key along the step (a check constraint, an ordering column the step requires to increase), a declared tree/DAG constraint, or a functional dependency that makes the step map each row to a fresh value. "It is a hierarchy in practice" is not a proof.
- In a directed acyclic traversal every walk is a simple path, so trail and walk semantics coincide and the semantic check can go too.
- With a depth bound only, the termination role is covered but the semantic role is not: on cyclic data, walks within the bound may repeat edges and must still be filtered.

#### Pitfalls

- Undirected traversal over a directed acyclic graph is cyclic: `-[:REPORTS_TO*]-` can go down and back up the same relationship. The proof must be for the traversal direction actually used.
- Node-uniqueness (simple path) and relationship-uniqueness (trail) are different checks; dropping one when the other is required changes results on graphs with parallel edges or revisits through different edges.
