---
id: "access.icp"
title: "Index condition / storage predicate pushdown"
---

Push the parts of a predicate that cannot bound an index range, but that reference only columns stored in the index (or in the storage layer), down into the index/storage scan, so rows are rejected before the expensive step that follows: the heap/base-row fetch, decompression, deserialization or the network hop from storage to compute. Without it, the scan returns every row in the key range and a separate Filter discards most of them after paying for the fetch.

The same idea at the storage-engine boundary is *predicate pushdown into the reader*: Parquet/ORC readers, key-value storage nodes and remote scanners evaluate simple comparisons themselves.

#### Example

```sql
-- schema: people(id PK, zip, last_name, ...wide...), index ix(zip, last_name)
SELECT * FROM people WHERE zip = '10001' AND last_name LIKE '%son';
```

```text
-- before                                   -- after
Filter(last_name LIKE '%son')               IndexScan(ix, zip = '10001',
  IndexScan(ix, zip = '10001')                        index_cond: last_name LIKE '%son')
    -> heap fetch for every zip match         -> heap fetch only for survivors
```

`last_name LIKE '%son'` cannot narrow the range, but it can be checked on the index entry.

#### When it is valid

- The pushed predicate references only columns available at that level (index key/included columns, or columns the storage reader decodes).
- It must be deterministic and side-effect free, and must not raise errors on rows the original plan would never have evaluated it on. Since the original filter also ran on all rows in range, this usually holds; it fails if pushing reorders evaluation ahead of a guarding predicate (`x <> 0 AND y / x > 1`).
- Under MVCC, filtering an index entry that points to an invisible version is fine as long as visibility is still checked for survivors.

#### Pitfalls

- Storage layers often support only a subset of operators and types; the rest stays as a residual filter above the scan. Keep the full predicate as a recheck if the pushed version is approximate.
- Collation and type-coercion differences between storage and compute can produce different comparison results; only push predicates whose semantics are identical at both layers.
