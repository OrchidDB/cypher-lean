---
id: "col.fts-mvcc-segments"
title: "MVCC-aware immutable FTS segments with tombstone isolation"
---

Traditional full-text search indexes serialize writers or lose transactional snapshot isolation because posting lists are updated out-of-band. Storing immutable inverted-index segments alongside per-transaction MVCC visibility metadata and non-conflicting document-identity tombstones allows concurrent writers (`BEGIN CONCURRENT`) to append and delete indexed documents without write-write conflicts on shared index structures, while readers share an LRU segment byte cache and searcher pool across snapshots.

#### Example

```sql
-- Two concurrent transactions updating different documents in the same FTS index
-- Tx1: INSERT INTO notes(id, body) VALUES (101, 'agent memory');
-- Tx2: DELETE FROM notes WHERE id = 42;
-- Both commit without conflict:
--   Immutable FTS segments + MVCC visibility / doc-id tombstones
--   Readers consult shared SegmentByteCache filtered by snapshot visibility
```

#### When it is valid

- Each document must carry a stable identity and transaction creation/deletion timestamps so concurrent tombstones on distinct documents commute.
- Readers must filter posting-list hits against their MVCC snapshot before returning or scoring results (and account for deleted docs in BM25/Top-K counts where exactness is required).
- Background segment compaction must retain tombstones until no active snapshot can observe the deleted versions.
