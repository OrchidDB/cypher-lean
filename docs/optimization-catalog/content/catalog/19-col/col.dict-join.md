---
id: "col.dict-join"
title: "Dictionary-encoded join & map-op evaluation"
---

Dictionary encoding replaces repeated values in a column—especially variable-length strings—with compact integer codes referencing a small dictionary of distinct values. Decompressing those codes back to full values before evaluating scalar functions or joins discards the compactness that dictionary encoding provides.

Dictionary-encoded execution pushes both scalar map operations and joins directly onto the integer codes. For any unary or scalar-vector expression (`UPPER(col)`, `col * 1.1`, `col LIKE 'us-%'`), the engine evaluates the function once per dictionary entry rather than once per row, producing a new dictionary while leaving the row-code vector untouched (or turning a filter into a compact bitset of matching codes). For equi-joins, two columns sharing a dictionary join directly on their integer codes; when dictionaries differ, the engine joins the two small dictionaries first to build a code-to-code translation map (or bitset) and executes the main join on compact integers without ever materializing full strings.

#### Example

```sql
SELECT o.order_id, UPPER(c.country)
FROM orders o
JOIN customers c ON o.country = c.country;
```

```text
-- before: decode o.country and c.country to strings -> hash-join strings -> UPPER() per row

-- after (dictionary-encoded execution):
--   1. join small dictionaries dict(o.country) ⋈ dict(c.country) -> code mapping table
--   2. join integer code vectors directly using the code mapping
--   3. apply UPPER() once per entry in dict(c.country) instead of once per output row
```

#### When it is valid

- Scalar map pushdown requires a deterministic function of the single dictionary-encoded column; non-deterministic functions (e.g. `RANDOM()`) must still evaluate per row.
- If the dictionary contains unreferenced entries (for example after deletes or upstream filters), pushing a fallible function (like `CAST(col AS INT)` or division) onto the full dictionary must not raise errors on unused entries.
- Code-level equi-joins require identical equality semantics (collation, trailing-space handling, and `NULL` representation) across both sides; distinct codes in the same dictionary must not compare equal under the query's collation.
