---
id: "phys.join-algo"
title: "Join algorithm selection"
---

Every logical join must be mapped to a physical algorithm: **nested-loop** (works for any
predicate, cost proportional to |R|·|S|), **index nested-loop** (probe an index on the inner side
once per outer row), **hash join** (build a hash table on one input, probe with the other; linear
cost, needs memory), or **sort-merge join** (merge two inputs sorted on the join key; cheap when
inputs already arrive sorted, and it produces sorted output that later operators can reuse).

The choice dominates runtime. Index nested-loop wins when the outer side is small and the inner
side has a selective index; hash join wins for large unsorted equi-joins; merge join wins when
order is already available or is needed above anyway (see interesting orders); plain nested-loop
is the fallback for non-equi predicates and tiny inputs.

#### Example

```sql
-- before (logical)
SELECT c.name, o.total
FROM customers c JOIN orders o ON o.cust_id = c.id
WHERE c.country = 'NZ';
```

```text
-- after: few NZ customers, index on orders(cust_id)
NestedLoop
  -> IndexScan customers (country = 'NZ')       -- ~50 rows
  -> IndexScan orders_cust_id_idx (cust_id = c.id)
-- alternative when the filter is not selective
HashJoin (o.cust_id = c.id)
  -> SeqScan orders                              -- probe
  -> Hash <- SeqScan customers (country='NZ')    -- build
```

#### When it is valid

- Hash and merge join require at least one equality conjunct; other conjuncts become a residual
  filter evaluated on matched pairs.
- Hashing must agree with the join's equality: same type after coercion, same collation
  (case-insensitive equality needs a case-folded hash), and consistent handling of values that
  compare equal but differ in representation (`-0.0`/`0.0`, numeric scale).
- Merge join needs both inputs sorted by the same comparator that defines equality.
- Plain `=` never matches NULLs; `IS NOT DISTINCT FROM` joins need algorithms that treat NULL as a
  key value.
- Outer, semi and anti joins need algorithm variants that track matched rows; not every
  algorithm supports every join type on every side.

#### Pitfalls

Nested-loop chosen on an underestimated outer cardinality is the classic catastrophic plan. Hash
joins that spill (hybrid/grace hashing) no longer preserve probe-side order.
