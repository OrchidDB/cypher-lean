---
id: "col.adaptive-cracking"
title: "Adaptive indexing, cracking, and column imprints"
---

In exploratory analytical workloads, administrators rarely know in advance which columns will be filtered, and upfront index creation slows ingestion and wastes space. Adaptive indexing techniques—most notably database cracking (Idreos, Kersten & Manegold, CIDR 2007) and lightweight secondary structures like column imprints—build and refine index structures incrementally as a side effect of executing queries.

With database cracking, each range predicate `col BETWEEN a AND b` partitions an auxiliary cracker column in place around the query bounds (similar to quicksort pivoting) and records the pivot offsets in a cracker index tree. Subsequent queries narrow their search to smaller and smaller slices, converging toward a fully sorted index only on hot key ranges. Column imprints similarly build compact cache-line-aligned bit-vector histograms on demand during scans, allowing later predicates to skip non-matching cache lines with minimal memory overhead.

#### Example

```sql
-- Query 1: WHERE price BETWEEN 100 AND 200
-- Query 2: WHERE price BETWEEN 150 AND 180
```

```text
-- before: each query performs a full linear scan of the price column

-- after (database cracking):
-- Query 1 partitions cracker_copy(price) into [<100] | [100..200] | [>200]
-- Query 2 looks up [100..200] in cracker index, scans & cracks only that slice
--         into [100..149] | [150..180] | [181..200]
```

#### When it is valid

- The auxiliary cracked copy or imprint must stay synchronized with table inserts, updates, and deletes (typically via delta buffers merged on query or per-segment immutable imprints).
- Reordering a cracker column changes physical row positions relative to other columns; tuple reconstruction must either carry row IDs alongside cracked values or crack aligned column groups.
- Imprint bit-vector bins must conservatively cover all values in each cache line so that no matching row is skipped (zero false negatives).

#### Pitfalls

- Sequential or skewed range queries can produce unbalanced cracker partitions unless stochastic cracking adds occasional random pivots to guarantee worst-case convergence.
- Concurrent readers modifying the same cracker array require fine-grained synchronization or copy-on-write partitioning to avoid contention.
