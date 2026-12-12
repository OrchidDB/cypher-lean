---
id: "col.lookup-reverse-pullup"
title: "Lookup filter reversal & injective lookup pull-up"
---

Dictionary-based dimension lookups (such as `LOOKUP(code, 'country_names')`) map compact base column values to human-readable strings at query time. Evaluating a filter or `GROUP BY` directly on the post-lookup expression forces the engine to decode every row's base value through the lookup table and prevents using bitmap or inverted indexes on the base column.

Two complementary rewrites eliminate this overhead. First, **lookup filter reversal** inverts a predicate like `LOOKUP(col, dict) = 'France'` by searching the lookup map in reverse for all base keys that map to `'France'`, rewriting the filter into an indexed `col IN (...)` predicate. Second, **injective lookup pull-up** pulls a one-to-one lookup above `GROUP BY`, so the aggregation groups on the compact raw base column (or its dictionary codes) and applies the lookup only once per distinct output group.

#### Example

```sql
-- before: per-row lookup inside filter and GROUP BY
SELECT LOOKUP(country_id, 'countries') AS name, SUM(revenue)
FROM orders
WHERE LOOKUP(country_id, 'countries') IN ('France', 'Germany')
GROUP BY LOOKUP(country_id, 'countries');

-- after: reverse filter to indexed base column; pull injective lookup above GROUP BY
SELECT LOOKUP(country_id, 'countries') AS name, SUM(revenue)
FROM orders
WHERE country_id IN (33, 49)
GROUP BY country_id;
```

#### When it is valid

- **Filter reversal** is valid when the lookup map is finite, loaded in memory, and enumerable in reverse, and the predicate matches exact values (`=`, `IN`, `!=`, `IS NULL`). If the reverse mapping yields too many keys (exceeding a threshold), the rewrite should be skipped to avoid huge `IN`-lists.
- **Null and missing-key semantics** must be preserved: if unmapped keys return `NULL` (or retain the original key), filters matching `NULL` or negated predicates (`!=`) must account for unmapped base values.
- **Injective pull-up** is valid only when the lookup is guaranteed injective (one-to-one) across all possible input keys, including unmapped keys. If two distinct base keys map to the same lookup value, pulling the lookup above `GROUP BY` would split what should be a single group into two.
