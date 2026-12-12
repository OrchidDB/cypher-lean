---
id: "col.filter-decompose-expr"
title: "Index-exposing expression filter decomposition"
---

Filters wrapped in scalar expressions such as `COALESCE(a, b) = 'x'` or `CONCAT(a, '-', b) = 'us-west'` appear opaque to storage-level bitmap and inverted indexes. Left unrewritten, the engine must scan every row, materialize the expression result, and compare it against the constant.

Expression filter decomposition algebraically expands supported expressions over base columns into boolean combinations of direct column-level predicates. Because each resulting leaf predicate references a raw indexed column directly, the storage layer can evaluate them via bitmap intersections, unions, and inverted-index lookups instead of a full scan.

#### Example

```sql
-- before: opaque expression filters prevent bitmap/inverted index use
SELECT COUNT(*) FROM events
WHERE COALESCE(region, fallback_region) = 'us-east'
  AND CONCAT(env, '-', tier) = 'prod-web';

-- after: decomposed into indexable base-column predicates
SELECT COUNT(*) FROM events
WHERE (region = 'us-east' OR (region IS NULL AND fallback_region = 'us-east'))
  AND (env = 'prod' AND tier = 'web'); -- when '-' cannot appear in env, or with prefix/length guard
```

#### When it is valid

- **`COALESCE(c1, c2, ...) = k`** (for non-null constant `k`) is equivalent to `(c1 = k) OR (c1 IS NULL AND c2 = k) OR ...`. When `k` is `NULL`, `COALESCE(...) IS NULL` decomposes to `c1 IS NULL AND c2 IS NULL AND ...`.
- **`CONCAT(c1, sep, c2) = k`** can be decomposed into an exact disjunction over all valid split positions of `k` at `sep` (or a single conjunction `c1 = p AND c2 = s` if `sep` occurs once in `k` and neither operand is `NULL`), or relaxed into a sound indexable prefix/suffix pre-filter followed by a residual check when splits are ambiguous.
- All operand types, implicit casts, and collations must match the indexed column's semantics; if `CONCAT` treats `NULL` as empty string vs. propagating `NULL`, the decomposition must follow the SQL dialect's exact `NULL` rules.
- Expressions must be deterministic and side-effect free, and the expanded disjunction must stay below a size threshold to avoid blowup on long `COALESCE` chains or ambiguous delimiter splits.
