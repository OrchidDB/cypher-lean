---
id: "col.subcolumn-prune"
title: "Semi-structured typed subcolumn extraction and pruning"
---

Semi-structured columns (JSON, JSONB, Variant, or nested structs) are expensive when stored as opaque text or binary blobs: every query that reads a single nested path must decompress and parse the entire document. Modern columnar engines shred frequent or schema-inferred JSON paths at write time into dedicated, strongly typed physical subcolumns (with a residual overflow column for rare or dynamically typed fields).

At query time, the optimizer rewrites JSON path extractions (such as `payload->>'user_id'` or `CAST(payload->'amount' AS DOUBLE)`) into direct reads of the corresponding typed subcolumns. All other paths in the semi-structured object are pruned away—never read from disk, decompressed, or parsed—and the typed subcolumns unlock standard columnar optimizations like zone maps, dictionary encoding, and vectorized predicate evaluation.

#### Example

```sql
-- payload is a JSON/Variant column; path '$.status' (VARCHAR) and '$.latency_ms' (INT)
-- are shredded into typed subcolumns in columnar storage

-- before
SELECT AVG(CAST(json_extract(payload, '$.latency_ms') AS DOUBLE))
FROM api_logs
WHERE json_extract_string(payload, '$.status') = '200';

-- after (physical scan)
-- read only subcolumns payload.__sub.status and payload.__sub.latency_ms
-- skip JSON parsing and all other keys in payload
```

#### When it is valid

- The path expression must be a static, known path (not a runtime-computed dynamic path) whose extraction semantics match the shredded subcolumn's representation.
- Type heterogeneity must be handled faithfully: if a path holds mixed types across rows (e.g., integer in some rows, string or array in others), the engine must either consult a per-path type tag / overflow column or cast according to the query's JSON coercion rules.
- Missing keys vs explicit JSON `null` must remain distinguishable when the query tests existence (`json_exists`) rather than value extraction.

#### Pitfalls

- Unbounded dynamic keys (such as UUIDs used as JSON object keys) can cause subcolumn explosion if shredded indiscriminately; engines typically cap the number of shredded subcolumns per segment and route the tail to a fallback blob.
- Schema evolution across segments (a path shredded in newer segments but stored only in the blob in older ones) requires per-segment binding during scan execution.
