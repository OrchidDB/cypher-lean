---
id: "col.dict-filter"
title: "Dictionary-encoded predicate evaluation"
---

Dictionary encoding maps each distinct value in a column block or segment to a compact integer code. Instead of decoding every row back to its full value (often a variable-length string) and then evaluating a filter, dictionary-encoded predicate evaluation tests the predicate once against the dictionary entries to find the matching code set, then scans the code array using cheap integer comparisons or a small bitmask lookup.

Work disappears on two fronts: string decoding and variable-length comparisons drop from `O(rows)` to `O(distinct values)`, and if no dictionary entry matches the predicate, the entire data page or row group is skipped without touching the code array at all. Equality, `IN`, `LIKE`, regex, and range predicates all benefit whenever the dictionary is small relative to the row count.

#### Example

```sql
-- events(country STRING [dict-encoded], amount DOUBLE)
SELECT count(*) FROM events WHERE country IN ('DE', 'FR') OR country LIKE 'US-%';
```

```text
-- before: decode code -> string for every row, evaluate IN / LIKE per row
Scan(events.country) -> DecodeString(1,000,000 rows) -> Filter(country IN ... OR LIKE ...)

-- after: evaluate predicate on 250 dictionary entries, then test 1-byte codes
DictEval(dict[250], country IN ('DE','FR') OR LIKE 'US-%') -> matching_codes = {4, 17, 81..95}
  -> BitmaskLookup(code_array[1,000,000], matching_codes)  -- skip page if matching_codes is empty
```

#### When it is valid

- The column page, stripe, or segment is dictionary-encoded and the dictionary is complete for that unit (no fallback plain-encoded values mixed in without a separate path).
- The predicate is deterministic and depends only on the single dictionary-encoded column (plus constants), using the same collation, padding, and case semantics as plain evaluation.
- `NULL` values are handled separately via the null/validity bitmap; `IS NULL` and `IS NOT NULL` do not inspect dictionary entries.
- For range predicates (`<`, `BETWEEN`), comparing codes directly (`code >= c_lo AND code <= c_hi`) is valid only if the dictionary itself is stored in the query's sort/collation order; otherwise the predicate must produce a code bitmask or set.

#### Pitfalls

- If the dictionary is large (high cardinality, approaching the row count), evaluating a complex predicate over all dictionary entries can cost more than evaluating it only on rows that survive an earlier, more selective filter.
- Multi-column predicates (`a = b`) cannot be evaluated by comparing raw codes unless both columns share the exact same dictionary.
