---
id: "rec.ordered-queue"
title: "Priority-ordered recursive CTE working queue"
---

Standard recursive CTE evaluation drains the working table in FIFO (BFS) or LIFO (DFS) order and sorts the entire result only after recursion terminates. When the outer query applies `ORDER BY` + `LIMIT` on a monotonic column (such as path cost or depth), replacing the working table with a **priority-ordered B-tree queue** pops the globally smallest frontier row first and terminates as soon as `LIMIT` rows are emitted.

#### Example

```sql
-- Shortest-cost reachability with LIMIT
WITH RECURSIVE paths(node, cost) AS (
  SELECT 1, 0
  UNION ALL
  SELECT e.dst, p.cost + e.weight
  FROM paths p JOIN edges e ON p.node = e.src
)
SELECT node, cost FROM paths ORDER BY cost LIMIT 5;

-- Plan:
--   RecursiveCteQueue::Ordered(key = cost)
--   Pop min-cost frontier -> emit -> stop after 5 output rows
```

#### When it is valid

- Every recursive step must be monotonic with respect to the `ORDER BY` key (e.g., non-negative edge weights so children never have a smaller key than their parent).
- The outer query must not contain blocking operators (such as global aggregation or a conflicting `ORDER BY`) before `LIMIT`.
- Ties must respect the query's tie-breaking order or be allowed to appear in arbitrary order.
