---
id: "col.prewhere-stage"
title: "Staged multi-column filter ordering (PREWHERE)"
---

When a `WHERE` clause contains a conjunction of predicates over multiple columns (`p1(c1) AND p2(c2) AND p3(c3)`), reading all three filter columns up front wastes I/O if one column is small and highly selective while another is a wide string or JSON column. Staged filter ordering (often called `PREWHERE`) splits the conjunction into sequential stages ordered by read cost and estimated selectivity: it reads the cheapest, most selective filter column first, builds a row mask, and uses that mask to skip non-matching granules or pages when reading the next filter column—repeating until all predicates are evaluated before reading pure payload columns.

This generalizes single-step late materialization across the filter predicates themselves. Expensive filter columns (wide strings, regexes, high-cardinality arrays) are never read from disk for granules already eliminated by a cheap, selective column such as a status code or integer ID.

#### Example

```sql
-- events(status SMALLINT, country STRING, payload STRING, amount DOUBLE)
SELECT sum(amount)
FROM events
WHERE status = 500 AND payload LIKE '%timeout%';
```

```text
-- before: read both filter columns for all granules, then evaluate both predicates
Read(status, payload) -> Filter(status = 500 AND payload LIKE '%timeout%') -> Read(amount) -> Sum

-- after: stage cheap/selective column first; skip granules of payload with no status=500 rows
Stage 1: Read(status)  -> Filter(status = 500)            -> granule_mask (2% of granules survive)
Stage 2: Read(payload, mask=granule_mask) -> Filter(payload LIKE '%timeout%') -> row_mask
Stage 3: Read(amount,  mask=row_mask)     -> Sum(amount)
```

#### When it is valid

- The top-level filter is a conjunction (`AND`) of deterministic predicates whose columns can be read independently by granule or page.
- Reordering conjuncts must preserve error semantics: a predicate that can throw a runtime error (e.g., `CAST(s AS INT) > 0` or `1 / x > 0`) must not be moved ahead of a guard predicate that filters out invalid rows (e.g., `x <> 0`).
- Columns referenced in multiple stages are either cached in memory across stages or merged into the same stage to avoid reading the same column twice.
- Disjunctions (`OR`) cannot be split into independent granule-skipping stages unless factored into a common conjunct first.

#### Pitfalls

- If the first-stage predicate is actually unselective (keeps at least one row in almost every granule), staging adds mask-management overhead and may reduce sequential I/O prefetching compared to reading columns together.
- Inaccurate selectivity estimates can put a cheap-but-unselective column first or a wide-but-selective column last; runtime feedback per granule or stripe helps adapt the order.
