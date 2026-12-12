---
id: "col.synthetic-source"
title: "Synthetic document reconstruction from columnar doc values"
---

Search and log-analytics stores traditionally keep both columnar structures (doc values and inverted indexes for filtering, sorting, and aggregation) and a compressed row-oriented document blob (`_source`) so queries can return the original JSON document. Storing `_source` duplicates most of the data on disk and forces row-blob decompression even when a query only fetches a handful of fields for the top `k` hits.

Synthetic source elides the stored row blob entirely and reconstructs requested fields on demand from columnar doc values (and stored fields for non-doc-value text). This cuts storage footprint substantially—often by 40–60%—and eliminates row-blob I/O and JSON parsing for projection-narrow queries, while still presenting a standard document-shaped result to callers.

#### Example

```sql
-- fetch 3 fields for top-20 log events; segment has no stored _source blob
SELECT ts, host, status_code
FROM app_logs
WHERE service = 'checkout'
ORDER BY ts DESC
LIMIT 20;
```

```text
-- before (stored _source blob)
FetchStoredSource(doc_ids[0..19]) -> decompress 64KB row blocks -> parse JSON -> project 3 fields

-- after (synthetic source from doc values)
ReadDocValues(doc_ids[0..19], columns=[ts, host, status_code]) -> assemble projected fields
```

#### When it is valid

- Every field requested in the output must be reconstructible from its columnar doc values, stored field, or deterministic mapping—with exact preservation of value fidelity (numeric precision, string casing, and null vs empty distinctions).
- When original JSON key ordering, formatting whitespace, duplicate keys, or unindexed/ignored fields are semantically required by the caller, synthetic reconstruction is not lossless and cannot replace stored `_source`.
- Multi-valued arrays reconstructed from sorted doc-value sets lose original element order and duplicate entries unless positional or raw-order metadata is retained.

#### Pitfalls

- Reconstructing wide documents with dozens of fields for many hits can become slower than decompressing a single contiguous row block because it performs random lookups across many separate column files.
- Fields that are analyzed (tokenized/lowercased) into an inverted index without doc values cannot be reconstructed verbatim without storing their raw value separately.
