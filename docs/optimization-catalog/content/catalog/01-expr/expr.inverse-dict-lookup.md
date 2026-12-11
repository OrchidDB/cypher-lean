---
id: "expr.inverse-dict-lookup"
title: "Inverse dictionary lookup pushdown"
---

In analytical schemas that enrich fact tables via external key-value dictionaries, filters are frequently written on the looked-up attribute—such as `dictGet('products', 'category', product_id) = 'books'`—rather than on the raw foreign key `product_id`. Evaluating the dictionary lookup for every scanned fact row prevents primary-key index pruning, skips granule/partition elimination, and incurs millions of repeated dictionary probes.

Inverse dictionary lookup pushdown inverts the predicate: it scans the much smaller dictionary to collect all keys whose attribute matches the filter, and rewrites the predicate into `product_id IN (SELECT key FROM dictionary('products') WHERE category = 'books')`. The resulting `IN` set on the raw key column can then prune partitions, drive primary-key or secondary-index range scans, and filter fact rows with a compact hash-set membership check.

#### Example

```sql
-- before
SELECT count(), sum(amount)
FROM sales
WHERE dictGet('products', 'category', product_id) = 'books';

-- after
SELECT count(), sum(amount)
FROM sales
WHERE product_id IN (
    SELECT product_id
    FROM dictionary('products')
    WHERE category = 'books'
);
```

#### When it is valid

- The dictionary must be enumerable (supporting a scan of its stored key-attribute pairs) and small enough that inverting the lookup is cheaper than probing per fact row.
- Default-value semantics must be preserved: if a fact row's `product_id` is absent from the dictionary, `dictGet` returns the attribute's default value. If that default value satisfies the predicate (e.g., `category <> 'books'` or `category = ''`), the rewrite must either be skipped or also include keys missing from the dictionary (`NOT IN` all dictionary keys).
- The predicate must depend only on the dictionary attribute and constants (equality, range, `IN`, `LIKE`, etc.) and be deterministic.
- If the inverted key set is very large (approaching the size of the dictionary or fact domain), materializing the `IN` set can consume excessive memory and lose selectivity, so a cardinality or ratio cap is usually enforced.
