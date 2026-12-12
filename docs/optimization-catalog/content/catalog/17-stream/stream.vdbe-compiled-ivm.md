---
id: "stream.vdbe-compiled-ivm"
title: "Bytecode-compiled DBSP Z-set incremental view maintenance"
---

Rather than recomputing materialized views from scratch or shipping change streams to an external streaming cluster, the engine compiles a **DBSP (Z-set delta) operator DAG** directly into embedded database bytecode (VDBE) that executes synchronously inside the writing transaction. Base-table inserts, updates, and deletes propagate as weighted `(+1 / -1)` deltas through filters, joins, outer-joins (decomposed into inner + anti-join), and aggregates (using auxiliary value-multiset B-trees for retractable `MIN`/`MAX`), keeping the materialized view B-tree consistent at commit time.

#### Example

```sql
-- Materialized view maintained via embedded DBSP delta bytecode
CREATE MATERIALIZED VIEW dept_totals AS
SELECT dept_id, COUNT(*) AS cnt, SUM(salary) AS total, MAX(salary) AS top_sal
FROM employees
GROUP BY dept_id;

-- On UPDATE employees SET salary = 120 WHERE id = 7 (was 100):
--   Delta: (-1, dept, 100), (+1, dept, 120)
--   VDBE updates dept_totals B-tree & MAX multiset in O(log N)
```

#### When it is valid

- View operators must be expressible in Z-set algebra (linear operators like select/project/union, bilinear joins, and incrementalizable aggregates with retractable state).
- Delta maintenance must execute atomically within the same transaction as the base-table mutation so readers never observe stale views.
- Non-deterministic functions (`RANDOM()`, `CURRENT_TIMESTAMP`) and unsupported constructs must be rejected at view-creation time.
