---
id: "access.bitmap"
title: "Bitmap AND/OR and index merge"
---

When a predicate touches several columns that each have their own single-column index, no single index can answer it. Bitmap access scans each relevant index, turns the matching row locators into a bitmap (or sorted row-id list), combines the bitmaps with AND / OR, and then fetches the surviving rows in physical order. "Index merge" is the same idea with sorted row-id lists instead of bitmaps.

It pays off in two ways: conjunctions of individually unselective predicates can be jointly selective without a composite index, and disjunctions (`a = 1 OR b = 2`) can use indexes at all instead of falling back to a full scan. Fetching in physical order also turns random heap I/O into near-sequential I/O.

#### Example

```sql
-- schema: orders(id, customer_id, status, region), indexes on each of the three columns
SELECT * FROM orders WHERE (customer_id = 42 OR region = 'EU') AND status = 'open';
```

```text
BitmapHeapScan(orders)  recheck: (customer_id = 42 OR region = 'EU') AND status = 'open'
  BitmapAnd
    BitmapOr
      BitmapIndexScan(ix_customer, customer_id = 42)
      BitmapIndexScan(ix_region,   region = 'EU')
    BitmapIndexScan(ix_status, status = 'open')
```

#### When it is valid

- Always result-preserving as long as the original predicate is rechecked whenever the bitmap is *lossy* (degraded to page granularity under memory pressure) or an index is lossy.
- Each OR branch must be index-answerable; a single non-indexable disjunct forces a full scan of that table.
- Row order is physical, not index order: the plan cannot supply `ORDER BY` from any participating index.

#### Pitfalls

- Costing the AND requires a joint-selectivity estimate; assuming independence between correlated columns (`city`, `zip`) underestimates the result and can choose bitmaps over a plain scan.
- Bitmaps cannot stop early, so `LIMIT` queries often prefer an ordered single-index scan.
- Columnar and analytical engines use the same bitmap algebra internally over bitmap indexes or selection vectors; the logical rule is identical.
