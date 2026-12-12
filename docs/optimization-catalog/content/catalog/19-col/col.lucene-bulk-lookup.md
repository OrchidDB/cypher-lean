---
id: "col.lucene-bulk-lookup"
title: "Direct Terms-Dictionary Bulk Keyword Lookup Join"
---

When enriching a batch of streaming or tabular rows against an indexed reference table via a single-column equality lookup (`LEFT JOIN ref ON batch.key = ref.key`), executing a full query plan per batch or per key incurs query parsing, rewrite, scorer setup, and posting-list overhead for every lookup.

Direct terms-dictionary bulk lookup bypasses the general query execution pipeline. For each input batch, the engine deduplicates and sorts the probe keys in lexical order, then seeks forward through each segment's sorted terms dictionary in a single monotonic pass. Matched term postings yield the target document/row IDs, from which the requested payload columns are fetched in bulk.

#### Example

```sql
-- enrich events with user tier from an indexed users table
SELECT e.event_id, u.tier
FROM events e
LEFT JOIN users u ON e.user_id = u.user_id;
```

```text
-- before: build and execute a full query/filter plan per lookup batch
Batch(e.user_id) -> BuildInQuery -> Rewrite -> ScoreSegments -> Fetch(u.tier)

-- after: sort unique keys and seek segment terms dictionary monotonically in bulk
Batch(e.user_id)
  -> Deduplicate & LexSort(keys)
  -> For each segment: TermsDict.seekExact(sorted_keys) -> Postings -> BulkFetch(u.tier)
```

#### When it is valid

- The join condition is a single-column exact equality on an indexed keyword/exact-term column whose terms dictionary is sorted in a compatible byte/lexical order (no full-text analysis, case folding mismatch, or type coercion discrepancy).
- Deleted or invisible documents in each segment are filtered out using the segment's live-docs bitset before fetching payload fields.
- Join multiplicity semantics are preserved: if multiple live rows match a single key in the terms dictionary, all matching rows are emitted (or rejected/deduplicated according to the join's semantics), and unmatched keys emit `NULL` for a `LEFT JOIN`.
