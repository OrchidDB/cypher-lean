---
id: "_col"
title: "Columnar & search storage optimizations"
---

Columnar and search-oriented storage engines organize data by column, immutable segment, and compressed block rather than row-oriented heap pages. This layout unlocks optimizations that blur the line between storage format and query execution: predicates and aggregations run directly on dictionary codes, run-length runs, or bit-packed integers without decompressing to flat rows, while auxiliary structures—Bloom filters, Roaring bitmaps, inverted posting lists, BKD trees, FSTs, and sparse page indexes—discard non-matching blocks, granules, or entire shards before a single payload page is read.

The optimizations in this category fall into three cooperating layers. *Encoded and lazy execution* pushes filters, grouping, and decoding down to compressed column representations and orders multi-column predicates by I/O cost and selectivity. *Secondary skipping and search indexes* narrow scans using compact per-segment or per-granule structures tailored to equality, range, prefix, full-text, or vector predicates. *Segment-level pruning and pre-aggregation* use coarse metadata, physical sort orders, rollups, and colocation to skip whole segments or answer aggregates without scanning base rows at all.
