---
id: "col.vkey-join"
title: "Shared string-heap offset join (vkeyjoin)"
---

Columnar engines commonly store variable-length strings as a fixed-width array of integer byte offsets pointing into a separate variable-width string heap (vheap). When a heap deduplicates strings—eliminating duplicate copies via hash-based insertion—two string columns that share the exact same deduplicated heap (for example, after a projection, self-join, or shared column lineage) map every distinct string to a unique integer offset.

A shared string-heap offset join (`vkeyjoin`) exploits this 1-to-1 bijection by joining the two columns directly on their compact fixed-width integer offsets instead of dereferencing pointers into the string heap and running `strcmp` or string hashing. This eliminates random memory reads into the variable-width heap, reduces hash-table key width to 4 or 8 bytes, and turns a string join into an integer join.

#### Example

```sql
-- Self-join or join between two projections sharing the same deduplicated string heap
SELECT a.event_id, b.event_id
FROM events a
JOIN events b ON a.session_token = b.session_token
WHERE a.step = 1 AND b.step = 2;
```

```text
-- before: dereference a.session_token[i] and b.session_token[j] in vheap -> hash/compare bytes

-- after (vkeyjoin):
--   same_vheap(a.session_token, b.session_token) AND vheap.is_unique == true
--   -> integer hash-join directly on offset_a == offset_b (zero string-heap reads)
```

#### When it is valid

- Both join columns must reference the exact same underlying variable-width heap instance (`vheap_left == vheap_right`).
- The shared heap must enforce strict uniqueness (bijective deduplication): no two distinct offsets may store equal strings. If deduplication was disabled or overflowed its hash table, equal strings could reside at different offsets and offset comparison would miss matches.
- The join predicate must use binary equality matching the heap's deduplication semantics; case-insensitive or locale-aware collations where distinct byte sequences compare equal cannot use raw offset equality.
- `NULL` sentinels must be excluded from matching under standard SQL equality semantics.
