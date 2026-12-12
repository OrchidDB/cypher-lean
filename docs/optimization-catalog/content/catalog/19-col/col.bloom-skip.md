---
id: "col.bloom-skip"
title: "Bloom filter block and granule skipping"
---

Min/max zone maps fail on high-cardinality, unsorted columns such as user IDs, UUIDs, or trace IDs because every block spans nearly the full value range. A Bloom filter (or cache-friendly split-block Bloom filter) stored per block, granule, or row group records a compact probabilistic set of the distinct values (or tokenized n-grams/words for a token-Bloom filter) present in that block. Before reading the column data, the scan hashes the query's lookup constants and probes the block's Bloom filter; if any bit is zero, the value is guaranteed absent and the entire block is skipped.

This eliminates disk reads, decompression, and scanning for high-cardinality point lookups, `IN` lists, and join runtime filters without the storage and write-amplification cost of a full secondary index. Token-Bloom filters extend the same skipping to substring, `LIKE`, and full-text token containment predicates.

#### Example

```sql
-- traces(trace_id STRING [split-block Bloom per row group], span_ms INT, service STRING)
SELECT service, span_ms FROM traces WHERE trace_id = '9f86d081884c';
```

```text
row group  bloom.test('9f86d081884c')  action
rg1        false                       -> skip (guaranteed absent)
rg2        false                       -> skip (guaranteed absent)
rg3        true                        -> read & verify trace_id = '9f86d081884c'
rg4        true (false positive)       -> read & verify (0 rows survive)
```

#### When it is valid

- The predicate is an equality (`col = c`), `IN (c1, ..., ck)`, array/map containment, or (for token-Bloom filters) a substring/token match whose tokens are extracted by the exact same tokenizer used when building the filter.
- The hash function, value normalization, collation, and type representation at query time must match the writer exactly (e.g., `1` as `INT32` vs `INT64`, trailing spaces, case folding, `-0.0` vs `+0.0`).
- Because Bloom filters can return false positives (never false negatives), any block that passes the Bloom probe must still evaluate the exact predicate on the actual column values.
- For `IN (c1, ..., ck)`, a block can be skipped only if *every* constant `ci` tests negative.

#### Pitfalls

- `NULL` is typically not inserted into Bloom filters; `IS NULL` and negated predicates (`<>`, `NOT IN`) cannot skip blocks using a Bloom filter.
- If a block's distinct-value count exceeds what the Bloom filter was sized for, the false-positive rate approaches 100% and probing wastes CPU without skipping blocks.
- Large `IN` lists raise the effective false-positive rate per block (`1 - (1 - p)^k`), so engines cap `IN`-list Bloom probing beyond a threshold.
