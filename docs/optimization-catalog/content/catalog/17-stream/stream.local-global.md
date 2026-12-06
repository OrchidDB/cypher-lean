---
id: "stream.local-global"
title: "Local-global two-phase aggregation"
---

A keyed streaming aggregate shuffles every record to the task that owns its group key. With skewed keys, one task receives most of the traffic and limits the whole job. Local-global aggregation splits the aggregate into a **local** phase, run before the shuffle in each upstream task on a mini-batch, that pre-aggregates records into partial accumulators per key, and a **global** phase after the shuffle that merges partial accumulators. The shuffle then carries at most one record per key per mini-batch per upstream task, like a combiner in MapReduce.

#### Example
```sql
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '1 s';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';  -- AUTO / ONE_PHASE also
SELECT country, COUNT(*), SUM(amount) FROM orders GROUP BY country;
```
```text
before: Source -> Exchange(hash country) -> GroupAggregate
after:  Source -> LocalGroupAggregate(buffer) -> Exchange(hash country) -> GlobalGroupAggregate
```

**State:** the local phase is stateless across batches (only the in-memory buffer); global state is the same as before. **Changelog:** the local phase emits partial accumulators, not rows; the global output kind is unchanged. **Latency:** bounded by the mini-batch interval, which is why it requires mini-batch.

#### When it is valid
- Every aggregate function must have a merge operation (partial accumulator ⊕ partial accumulator). COUNT, SUM, MIN, MAX, AVG (as sum+count) qualify; a user-defined aggregate without `merge` does not.
- For retract inputs, the local phase must also accumulate retractions correctly (e.g. COUNT decrementing); MIN/MAX over retract input need full value sets and lose most of the benefit.
- DISTINCT aggregates cannot be merged locally by key alone; see `stream.split-distinct`.

#### Pitfalls
Local pre-aggregation helps only when a batch contains repeated keys; for near-unique keys it adds overhead. It does nothing for skew in the *number* of distinct values per key, which is the COUNT DISTINCT case.
