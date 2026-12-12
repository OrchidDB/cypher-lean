---
id: "col.strimps"
title: "String Imprints (digram bitmask prefilter)"
---

Substring predicates such as `LIKE '%pattern%'` or `ILIKE '%pattern%'` defeat standard B-tree and min/max zone-map indexes because the leading wildcard prevents prefix range pruning. Evaluating these predicates naively requires dereferencing every variable-length string from the string heap and running a substring matcher over every row.

String Imprints (strimps) attach a lightweight 64-bit bitmask to each string row in a column. During index construction, the engine selects the 63 most informative character pairs (digrams) from a sample of the column—avoiding overly common pairs—and stores a 64-bit header plus one `uint64` bitmask per row indicating which of those 63 digrams appear in that row's string. At query time, the literal characters of the `LIKE` pattern are hashed into a 64-bit query bitmask `qmask`, and a tight vectorized scan checks `(row_mask & qmask) == qmask`. Rows failing the bitwise test are guaranteed not to match and are skipped without ever touching the string heap; only surviving candidates undergo full `LIKE` verification.

#### Example

```sql
SELECT event_id
FROM logs
WHERE message LIKE '%deadlock%';
```

```text
-- before: dereference every string in message heap -> run substring search on all rows

-- after (strimps prefilter):
--   qmask = digram_bits("deadlock")   -- bits for {"de","ea","ad","dl","lo","oc","ck"} in header
--   scan 64-bit strimp array: keep rows where (strimp[i] & qmask) == qmask
--   verify LIKE '%deadlock%' only on surviving candidate row IDs
```

#### When it is valid

- Every digram encoded in `qmask` must be a mandatory contiguous 2-character substring of any matching string (wildcards `%` and `_`, as well as escaped characters, split the pattern into literal segments before extracting digrams).
- For case-insensitive predicates (`ILIKE`), either the strimp index itself must be built over case-folded digrams or `qmask` must only include digrams unaffected by case folding; otherwise matching rows could be falsely rejected.
- Strimp filtering is a conservative prefilter (zero false negatives, possible false positives) and must always be followed by exact pattern evaluation on the surviving candidates.
- `NULL` rows must be excluded consistently (typically via a reserved bit or null mask).
