---
id: "expr.func-to-subcolumn"
title: "Function-to-subcolumn rewrite"
---

Columnar storage engines often decompose complex and nullable types into separate physical subcolumns: a null-bitmap stream (`col.null`), an array offsets/sizes stream (`arr.size0`), individual struct/tuple fields (`t.k`), or separate map key and value streams (`m.keys`, `m.values`). This rewrite recognizes functions that inspect only structural metadata or a single component—such as `col IS NULL`, `length(arr)`, `tupleElement(t, 'k')`, or `mapKeys(m)`—and rewrites them into direct reads of the corresponding physical subcolumn.

By targeting only the needed subcolumn, the scan avoids reading, decompressing, and deserializing the rest of the parent column (for example, skipping all array elements when only the array length is needed, or skipping payload data when checking `IS NULL`). It also shrinks memory bandwidth and lets predicate pushdown operate on compact metadata streams.

#### Example

```sql
-- schema: events(id, payload Nullable(String), tags Array(String), attrs Map(String, String))
-- before
SELECT id
FROM events
WHERE payload IS NOT NULL
  AND length(tags) > 0
  AND has(mapKeys(attrs), 'region');

-- after (physical subcolumn references)
SELECT id
FROM events
WHERE NOT payload.null
  AND tags.size0 > 0
  AND has(attrs.keys, 'region');
```

#### When it is valid

- The storage format must physically materialize the targeted subcolumn as an independently readable stream (e.g., separate `.null`, `.size0`, `.keys`, or nested struct columns).
- The function's semantics must depend solely on that subcolumn (for instance, `col IS NULL` on a `Nullable(T)` column depends only on the null bitmap, whereas `col = ''` still requires the value stream).
- For nested types (e.g., arrays of arrays or nullable tuples), the rewrite must respect outer nullability and offset chains so structural nulls and empty containers are not confused.
- If another expression in the query already reads the full parent column, reading a separate subcolumn may offer less I/O savings and should avoid duplicating reads of the same stream.
