---
id: "phys.build-side"
title: "Hash join build-side selection"
---

A hash join materializes one input (the **build** side) into a hash table and streams the other
(the **probe** side) through it. Building on the smaller input — measured in bytes after
projection, not rows — keeps the table in memory, avoids spilling to disk, and makes the probe
pipeline non-blocking. Swapping the inputs of a join is therefore one of the most impactful
cheap decisions a planner makes, and it is applied recursively in left-deep or right-deep join
trees so that a long probe pipeline passes through several in-memory hash tables.

#### Example

```sql
-- logical: orders (100M rows) JOIN customers (1M rows)
SELECT o.id, c.name
FROM orders o LEFT JOIN customers c ON c.id = o.cust_id;
```

```text
-- before: builds on the large side
HashLeftJoin (o.cust_id = c.id)
  -> SeqScan customers          -- probe
  -> Hash <- SeqScan orders      -- build 100M rows
-- after: swapped, join type flipped
HashRightJoin (c.id = o.cust_id)  -- orders preserved
  -> SeqScan orders              -- probe
  -> Hash <- SeqScan customers   -- build 1M rows
```

#### When it is valid

- Inner joins are commutative: swap freely.
- Outer joins: swapping must flip the join type (LEFT ↔ RIGHT). If the preserved side ends up as
  the build side, the executor must track a "matched" flag per build row and emit unmatched build
  rows after the probe finishes.
- Semi and anti joins: building on the outer (row-returning) side requires "right semi/anti"
  variants that mark and emit build rows.
- Null-aware anti join (`NOT IN`) needs to know whether the subquery side contains any NULL; this
  constrains which side can be built and how NULL probe keys are handled.

#### Pitfalls

- Duplicate-heavy or skewed build keys produce long hash chains; the smaller side is not always the
  better build side.
- The probe side's order is (usually) preserved, the build side's is not. A swap can destroy an
  order the parent relied on, forcing a sort.
- Bytes matter: a narrow 10M-row input may build better than a wide 1M-row input.
