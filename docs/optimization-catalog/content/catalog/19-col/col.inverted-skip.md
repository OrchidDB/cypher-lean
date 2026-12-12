---
id: "col.inverted-skip"
title: "Inverted posting-list index filtering"
---

An inverted index maps each indexed term or token to a sorted posting list of matching document/row IDs, compressed in blocks with skip pointers (skip lists or impact/block-max metadata). When evaluating equality, `IN`, array-contains, or full-text match predicates, the engine seeks directly to each term's posting list and intersects or unions the sorted row-ID streams using skip-ahead (`advance(target_doc_id)`), jumping over whole compressed posting blocks that precede the current candidate row ID.

Instead of scanning every row of a text or keyword column and tokenizing or comparing strings at query time, the engine touches only the posting lists of the queried terms—and during conjunctions (`termA AND termB`), the rarer term drives the intersection so the common term skips most of its own posting list.

#### Example

```sql
-- articles(id BIGINT, body TEXT [inverted index], tags ARRAY<STRING> [inverted index])
SELECT id FROM articles
WHERE MATCH(body, 'columnar compression') AND 'storage' = ANY(tags);
```

```text
-- before: scan body and tags for every row, tokenize and check membership
Scan(articles.body, articles.tags) -> Filter(match('columnar') AND match('compression') AND 'storage' IN tags)

-- after: leapfrog / skip-pointer intersection of sorted posting lists
IntersectPostings(
  PostingList(body:'columnar'),       -- 1,200 docs (drives advance)
  PostingList(body:'compression'),    -- 8,500 docs (skips blocks via skip-pointers)
  PostingList(tags:'storage')         -- 42,000 docs (skips blocks via skip-pointers)
) -> matching_row_ids (e.g. 95 docs)
```

#### When it is valid

- The query predicate uses the exact same analyzer, tokenizer, normalizer, and case-folding rules that built the inverted index (or exact-term indexing for untokenized keyword/equality predicates).
- For phrase or proximity queries (`"columnar compression"`), the posting lists must also store term positions; otherwise the inverted index acts as a candidate filter and a post-filter verifies exact phrase order.
- Deleted rows must be filtered out via a live-docs bitmap during or immediately after posting-list iteration.
- Negated predicates (`NOT match(...)`) must be intersected with the set of live non-null rows rather than returning absent documents blindly.

#### Pitfalls

- When a predicate is very unselective (e.g., a stopword matching 40% of rows) and not paired with a selective conjunct, decoding posting lists and random-fetching payload columns can be slower than a sequential columnar scan.
- High-cardinality numeric range queries perform poorly on plain inverted indexes (requiring a huge union of term posting lists); BKD or range indexes are preferred for ranges.
