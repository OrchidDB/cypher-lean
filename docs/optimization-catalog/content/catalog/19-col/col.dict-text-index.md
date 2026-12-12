---
id: "col.dict-text-index"
title: "Dictionary-level full-text index"
---

On dictionary-encoded string columns with repeated values (such as log templates, error messages, or product titles), building a conventional document-level full-text index indexes the same text string once per row, inflating index size, ingestion time, and posting-list scan cost. A dictionary-level full-text index instead builds the inverted text index over the column's unique dictionary entries, assigning each distinct string its `dictId` as the indexed document identifier.

At query time, a full-text predicate is evaluated against the compact dictionary index to produce a small set of matching `dictId`s. Those `dictId`s are then resolved to table `docId`s using the column's existing inverted index, sorted range index, or a dictionary-code scan—reusing columnar storage structures and shrinking full-text index work proportionally to the value-repetition ratio.

#### Example

```sql
SELECT event_id, message
FROM logs
WHERE text_match(message, 'connection AND timeout');
```

```text
-- before: document-level text index (10M rows indexed)
TextIndexScan(message, 'connection AND timeout') -> docIds

-- after: dictionary-level text index (50K unique strings indexed)
DictTextIndexScan(message.dict, 'connection AND timeout') -> dictIds
  -> InvertedIndexLookup(message, dictIds) -> docIds
```

#### When it is valid

- The target column is dictionary-encoded within each segment, and dictionary entries are immutable for the lifetime of the segment.
- Matching semantics depend only on the column's string value (boolean match or per-value scoring); if corpus-wide document frequencies (IDF) are used for ranking, dictionary-level frequencies must be weighted by each `dictId`'s row count or ranking must be disabled.
- Multi-valued (array) columns require mapping each matching `dictId` back to all `docId`s containing that `dictId` and deduplicating `docId`s.
