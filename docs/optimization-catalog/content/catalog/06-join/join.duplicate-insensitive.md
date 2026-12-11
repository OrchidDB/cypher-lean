---
id: "join.duplicate-insensitive"
title: "Duplicate-insensitive join marking"
---

When a join's output feeds an operator that ignores duplicate rows—such as `SELECT DISTINCT`, a `GROUP BY` with only duplicate-insensitive aggregates (`MIN`, `MAX`, `DISTINCT` aggregates, or no aggregates at all), or an `EXISTS`/`IN` semi-join—any repeated matches produced by the join will only be discarded downstream. Annotating the join (and its probe/build sides) as *duplicate-insensitive* allows the execution engine to stop probing after the first match per outer key, deduplicate the build table on the join key, or convert an inner join into a semi-join when no columns from the inner side are needed.

Skipping redundant matches shrinks intermediate row counts, reduces hash-table memory on the build side, and avoids feeding huge duplicate multiplicities into an upstream `DISTINCT` or `GROUP BY` operator.

#### Example

```sql
-- schema: customers(id PK, country), orders(id PK, customer_id, status)
SELECT DISTINCT c.country
FROM customers c
JOIN orders o ON c.id = o.customer_id
WHERE o.status = 'paid';
```

```text
-- before                                       -- after
Distinct(c.country)                             Distinct(c.country)
  HashJoin(c.id = o.customer_id)                  HashJoin[dup-insensitive](c.id = o.customer_id)
    Scan(customers c)                               Scan(customers c)
    Filter(status = 'paid', Scan(orders o))         Filter(status = 'paid', Scan(orders o))
                                                    -- build/probe stops after first match per customer_id
```

#### When it is valid

- Every consumer above the join must be provably duplicate-insensitive with respect to the join's output rows: e.g., `DISTINCT`, `UNION`/`INTERSECT`/`EXCEPT` (set semantics, not `ALL`), `GROUP BY` whose aggregates are all idempotent (`MIN`, `MAX`, `ANY_VALUE`, `COUNT(DISTINCT ...)`, or an empty aggregate list), or the inner side of an `EXISTS`/`IN` semi-join.
- Any operator that depends on row multiplicity—such as `COUNT(*)`, `SUM`, `AVG`, `LIMIT`/`OFFSET` without `DISTINCT`, or window functions—breaks duplicate-insensitivity and blocks the marking.
- If columns from the inner side *are* projected into the `DISTINCT` / `GROUP BY` key, the join can only deduplicate on the full set of projected inner columns (not just the join key); when no inner columns are referenced above the join, it can drop all inner duplicates on the join key alone (equivalent to a semi-join).
- Outer joins must still preserve unmatched outer rows when marked duplicate-insensitive.
