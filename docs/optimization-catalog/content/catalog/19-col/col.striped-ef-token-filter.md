---
id: "col.striped-ef-token-filter"
title: "Striped Elias-Fano partitioned cell token & prefix filters"
---

Log and semi-structured columnar stores often attach per-block bloom filters to skip blocks that do not contain a queried token, prefix, or numeric value. However, probing a single token across hundreds of blocks normally requires jumping to a separate bloom-filter slice for every block, causing poor cache locality and scattered disk reads; furthermore, standard bloom filters waste space when a block has very few distinct tokens.

A striped Elias-Fano partitioned cell filter hashes each block's distinct tokens (and optional prefixes or numeric keys) into a fixed number of cells (hash partitions) and encodes the sorted hash values in each cell using compact Elias-Fano coding. Crucially, the cells are **transposed (striped) across a group of $B$ consecutive blocks** (e.g., 128 blocks): cell $c$ for all $B$ blocks is stored contiguously on disk. To test whether a query token appears in any of the $B$ blocks, the engine computes its single cell index $c$, reads one contiguous stripe for cell $c$, and checks all $B$ blocks in a single sequential pass.

#### Example

```sql
-- logs(ts TIMESTAMP, message STRING [striped token filter])
SELECT ts, message FROM logs
WHERE message CONTAINS_TOKEN 'OutOfMemoryError';
```

```text
-- before: per-block bloom filters -> 128 scattered reads across 128 blocks
For block in 0..127: Read(block.bloom_filter) -> TestHash('OutOfMemoryError')

-- after: transposed cell stripes across 128 blocks -> 1 contiguous read for cell c
c = CellHash('OutOfMemoryError')
ReadContiguousStripe(cell=c, blocks=0..127)
  -> Decode Elias-Fano cell c per block -> surviving_blocks = {14, 89}
  -> Scan only blocks {14, 89}
```

#### When it is valid

- Like a bloom filter, the Elias-Fano hash filter is a **one-sided-error membership index**: it has zero false negatives (every token present in a block is guaranteed to be encoded in its cell), while rare hash collisions produce false positives that are eliminated by exact verification on surviving blocks.
- Query tokenization, case folding, and prefix extraction must match the exact tokenizer used when populating the filter at block write time.
- Blocks are immutable once written (or rebuilt on compaction/merge), so the transposed cell stripes remain synchronized with block boundaries.
