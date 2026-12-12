---
id: "col.fsst-term-dict-filter"
title: "FSST-compressed term-dictionary suffix/infix filtering"
---

Wildcard and regular-expression predicates with leading wildcards (such as `LIKE '%error'` or `LIKE '%timeout%'`) cannot use sorted term-dictionary prefix seeks, forcing the engine to decompress and inspect every key in the term dictionary. When term-dictionary blocks are compressed with Fast Static Symbol Table (FSST) encoding (Boncz, Neumann & Leis, VLDB 2020), the engine can filter suffix and infix patterns directly over compressed data without decompressing non-matching keys.

Because FSST maps 1-to-8-byte substrings to 1-byte codes using a compact per-block or per-segment symbol table, the query's literal substring can be tested against the symbol table and compressed blocks. Blocks whose symbol table cannot form the required bytes are skipped immediately, and individual compressed keys can be matched directly against encoded symbol sequences, deferring decompression strictly to candidate hits.

#### Example

```sql
SELECT event_id
FROM logs
WHERE service_name LIKE '%-auth-v2';
```

```text
-- before: decompress every term-dictionary block and match uncompressed strings
for block in TermDict(service_name):
  decompress_all_keys(block) -> match("*-auth-v2")

-- after: FSST-compressed block & key filtering
for block in TermDict(service_name):
  if !fsst_symbol_table_can_produce(block.symtab, "-auth-v2"):
    skip block
  scan compressed codes in block -> decompress & verify only matching terms
```

#### When it is valid

- The term dictionary is compressed with FSST (or an equivalent static-dictionary scheme exposing its symbol table per block/segment).
- Compressed-domain rejection is conservative (zero false negatives): because a literal substring may straddle FSST symbol boundaries in multiple ways, the matcher must account for all valid boundary splits across symbols or decompress any block where a split match is possible.
- Case sensitivity, collation, and Unicode normalization of the predicate match the exact byte representation stored in the term dictionary.
