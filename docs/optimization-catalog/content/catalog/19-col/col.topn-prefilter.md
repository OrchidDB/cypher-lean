---
id: "col.topn-prefilter"
title: "Approximate Top-N Pre-Filter Before Aggregation"
---

When a query groups by multiple keys and orders the result by the grouping keys with `LIMIT N` (for example, `GROUP BY a, b ORDER BY a, b LIMIT 100`), a standard hash aggregation materializes every distinct `(a, b)` group across the entire input before sorting and discarding almost all of them. This wastes hash-table memory and CPU on groups whose keys are already worse than the $N$-th best distinct key seen so far.

Inserting a lightweight Top-N key pre-filter ahead of the aggregation tracks the current $N$-th best distinct grouping key (via a small bounded heap or set) and immediately drops any incoming row whose key tuple compares worse than that bound. Because only rows whose keys can still enter the top $N$ reach the hash aggregator, hash-table size, aggregate updates, and downstream memory pressure drop sharply.

#### Example

```sql
-- events(region STRING, service STRING, latency DOUBLE)
SELECT region, service, AVG(latency)
FROM events
GROUP BY region, service
ORDER BY region ASC, service ASC
LIMIT 10;
```

```text
-- before: aggregate all 500k (region, service) pairs, then sort and take 10
Scan(events) -> HashAgg(region, service: AVG(latency)) -> TopN(10, region ASC, service ASC)

-- after: pre-filter rows whose (region, service) exceeds the 10th distinct key seen
Scan(events)
  -> TopNKeyPreFilter(keys=(region, service), order=ASC, limit=10)
  -> HashAgg(region, service: AVG(latency))
  -> TopN(10, region ASC, service ASC)
```

#### When it is valid

- The `ORDER BY` expression depends solely on the grouping keys (or a prefix of them), not on aggregate output values (such as `SUM(...)` or `COUNT(*)`).
- There is no `HAVING` clause that could disqualify one of the top-$N$ groups after aggregation (if a `HAVING` filter could eliminate a group, the $(N+1)$-th key might be needed, making early dropping unsound).
- The pre-filter counts *distinct* keys (not raw rows) when establishing the $N$-th threshold, and uses the exact same sort order, collation, and `NULLS FIRST` / `NULLS LAST` semantics as the final `ORDER BY`.
- In parallel/distributed plans, the pre-filter is sound on each worker independently because any key worse than $N$ distinct keys on one worker is also worse than at least $N$ distinct keys globally.
