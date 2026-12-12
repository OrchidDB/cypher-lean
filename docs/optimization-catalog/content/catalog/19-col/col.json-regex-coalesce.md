---
id: "col.json-regex-coalesce"
title: "Coalesced single-pass JSON trie & regex extraction"
---

Analytical queries over semi-structured logs or event payloads frequently extract several fields from the same JSON string column or pull multiple capture groups from the same text column using the same regular expression. Evaluating each extraction expression independently forces the engine to re-lex and re-parse the identical JSON document—or re-run the same regex engine—once per output column.

Coalesced extraction merges sibling expressions that share a source column into a single fused operator. Sibling JSON path extractions (`$.user.id`, `$.user.region`, `$.http.status`) are compiled into one prefix trie so a single streaming pass over each JSON document populates all target output vectors simultaneously. Likewise, sibling regex extractions sharing a source column and pattern are fused into one regex match per row that projects all requested capture groups at once.

#### Example

```sql
-- before: 3 independent JSON parses and 2 independent regex runs per row
SELECT
  json_extract(payload, '$.user.id')     AS user_id,
  json_extract(payload, '$.user.region') AS region,
  json_extract(payload, '$.http.status') AS status,
  regexp_extract(msg, 'host=(\S+) ms=(\d+)', 1) AS host,
  regexp_extract(msg, 'host=(\S+) ms=(\d+)', 2) AS latency_ms
FROM events;
```

```text
-- after:
--   JSONTrieScan(payload, {$.user.id, $.user.region, $.http.status}) -> (user_id, region, status)
--   RegexMultiCapture(msg, 'host=(\S+) ms=(\d+)', groups=[1, 2])     -> (host, latency_ms)
```

#### When it is valid

- All coalesced JSON extractions reference the exact same source expression (typically a base column) and share identical error-handling and null semantics (e.g. malformed JSON returning `NULL` vs. raising an error).
- Coalesced regex extractions share the same source expression, identical pattern, and identical matching flags (case sensitivity, dot-all, multiline, Unicode mode).
- If one sibling extraction is conditionally guarded (for example inside a `CASE` branch that avoids malformed inputs), coalescing must not eagerly raise errors on rows where that branch would not have executed.
