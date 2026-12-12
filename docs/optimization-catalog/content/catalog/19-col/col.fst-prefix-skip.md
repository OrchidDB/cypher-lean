---
id: "col.fst-prefix-skip"
title: "FST, trie, and N-gram prefix/wildcard acceleration"
---

Prefix (`LIKE 'foo%'`), wildcard (`LIKE '%bar%'`), and regular-expression predicates typically defeat hash indexes and force a full string scan. Search and columnar engines accelerate them with two complementary structures: a Finite State Transducer (FST) or compact trie over the sorted term dictionary, and an N-gram (e.g., trigram) inverted index. An FST maps term prefixes directly to term-dictionary blocks so prefix queries jump straight to the matching term range, and regex/wildcard automata intersect with the FST graph to visit only matching branches. For leading wildcards (`'%error%'`), an N-gram index decomposes the pattern into its constituent `n`-character grams (`'err'`, `'rro'`, `'ror'`) and intersects their posting lists (or granule bitmaps) to produce a small candidate set.

Most of the dictionary and nearly all non-matching data blocks disappear from the scan. Regexes and substring searches run in time proportional to the matching terms or candidate granules rather than the total number of rows.

#### Example

```sql
-- logs(id BIGINT, path STRING [FST term dict + trigram index])
SELECT id FROM logs WHERE path LIKE '%/v2/checkout%';
```

```text
-- before: scan and run substring match on path for every row
Scan(logs.path) -> Filter(path LIKE '%/v2/checkout%')

-- after: extract trigrams, intersect trigram postings, recheck exact pattern on candidates
TrigramIntersect('/v2', 'v2/', '2/c', '/ch', 'che', 'hec', 'eck', 'cko', 'kou', 'out')
  -> candidate_row_ids (0.04% of rows)
  -> LazyFetch(path, candidate_row_ids) -> Recheck(path LIKE '%/v2/checkout%')
```

#### When it is valid

- For FST/trie prefix and automaton intersection: the FST must cover the complete term dictionary for the segment, and the automaton's character set, collation, and case sensitivity must match the indexed terms.
- For N-gram skipping: every literal substring of length `>= n` extracted from the `LIKE` or regex pattern must be a necessary condition for a match; disjunctions (`a|b`) require unioning the branch conditions rather than intersecting them.
- Because N-gram matches are only a necessary condition (grams can appear in the wrong order or non-adjacently), the engine must always recheck the exact `LIKE` or regex predicate on surviving rows.
- Patterns shorter than `n` characters (e.g., `LIKE '%ab%'` on a trigram index) cannot extract any `n`-gram and must fall back to a scan or FST traversal.

#### Pitfalls

- Very common N-grams (like `'ing'` or `'com'`) have huge posting lists; intersecting only the rarest N-grams (or capping the number of grams probed) avoids wasting time on dense lists.
- Unicode normalization and case-insensitive `ILIKE` require either indexing normalized/lowercased N-grams or expanding character classes in the FST automaton.
