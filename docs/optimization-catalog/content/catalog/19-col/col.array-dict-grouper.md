---
id: "col.array-dict-grouper"
title: "Direct array-indexed dictionary grouper"
---

In a `GROUP BY` over a single low-cardinality dictionary-encoded column (such as `country`, `status`, or `device_type`), a general hash-based aggregator decodes dictionary IDs back to strings (or hashes the integer IDs), probes a hash table, handles collisions, and compares keys—paying substantial CPU overhead per row for a key space that is already densely numbered `[0, D)`.

A direct array-indexed dictionary grouper allocates a flat array of aggregate states of length $D$ (the segment's dictionary cardinality) plus a compact used-flag bitset. For each row, the engine indexes directly into `states[dict_id]` in $O(1)$ with zero hashing, zero key comparison, and zero collision resolution, marking `used[dict_id] = 1`. At the end of the segment, it iterates only over set bits in `used` to emit the populated groups and their decoded dictionary keys.

#### Example

```sql
SELECT country_code, SUM(revenue)
FROM orders
GROUP BY country_code;
```

```text
-- before: hash-table aggregation per row
for row in segment:
  key = dict[row.country_id]          // decode string
  slot = hash_table.find_or_insert(key)
  slot.sum += row.revenue

-- after: O(1) direct array indexing by dictionary ID
for row in segment:
  id = row.country_id                 // dense int in [0, D)
  states[id] += row.revenue
  used_bitset.set(id)
```

#### When it is valid

- The `GROUP BY` key is a single dictionary-encoded column (or a small tuple of dictionary-encoded columns whose product of cardinalities $\prod D_i$ fits within a small array budget) with dense non-negative integer IDs `[0, D)`.
- `NULL` values, if present, are assigned a dedicated sentinel slot (e.g. `states[D]`) so `NULL` forms its own group per SQL `GROUP BY` semantics.
- The dictionary cardinality $D$ is below a memory threshold (e.g. tens of thousands) so allocating the flat state array is cheaper and more cache-friendly than a sparse hash table; above the threshold, or when merging across segments with different local dictionaries, the engine falls back to a hash grouper.
