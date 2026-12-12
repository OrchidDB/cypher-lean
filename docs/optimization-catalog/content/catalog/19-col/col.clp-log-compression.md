---
id: "col.clp-log-compression"
title: "CLP log template decomposition & predicate rewrite"
---

Semi-structured application logs (`"INFO Task 4821 on host worker-07 finished in 14.2ms"`) repeat the same static message templates millions of times while varying only a few embedded tokens. Storing raw log strings in a standard columnar string column yields poor compression and forces substring or regex searches to decompress and scan every full log line.

Compressed Log Processor (CLP) decomposition parses each log line at ingestion into a static *logtype* template (e.g. `"INFO Task \x11 on host \x12 finished in \x13ms"`) plus extracted variable subcolumns—typically dictionary-encoded string variables and typed numeric (integer/float) variable arrays. Because the template dictionary is tiny, the optimizer rewrites log search predicates (`LIKE`, regex, token search) and log-decoding expressions directly onto the decomposed subcolumns: it first matches the static literal fragments against the small logtype dictionary to find candidate template IDs, then filters the compact variable dictionary or numeric subcolumns, avoiding full log-line reconstruction for non-matching rows.

#### Example

```sql
SELECT event_ts, message
FROM app_logs
WHERE message LIKE '%on host worker-07 finished in%';
```

```text
-- Decomposed storage:
--   logtype_dict_id : dictionary-encoded template ("INFO Task <int> on host <str> finished in <float>ms")
--   dict_vars       : dictionary-encoded non-numeric variable tokens ("worker-07", ...)
--   enc_vars        : typed numeric variables (4821, 14.2, ...)

-- before: decompress every raw message string -> run substring match per row

-- after (CLP rewrite):
--   1. match static literals against small logtype_dict -> matching template IDs
--   2. match variable token "worker-07" in dict_vars dictionary -> matching var IDs
--   3. filter rows by (logtype_dict_id IN ... AND dict_vars CONTAINS ...), reconstruct message only for hits
```

#### When it is valid

- The CLP parser's tokenization and placeholder rules must be invertible so reconstructing `message` from `(logtype, dict_vars, enc_vars)` reproduces the exact original string byte-for-byte.
- Query predicate decomposition must respect the same delimiter and variable-classification rules used at ingestion; if a search literal could span a boundary between static text and a variable token in multiple ways, all matching template/variable combinations must be included (or fall back to exact verification on candidate rows).
- Case-insensitive predicates or complex regular expressions that cannot be cleanly split into static template fragments and variable tokens must either over-approximate the template filter and verify on reconstructed candidate strings, or fall back to full decoding.
