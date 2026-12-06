---
id: "stream.split-distinct"
title: "Split-distinct for skewed COUNT DISTINCT"
---

`COUNT(DISTINCT user_id) GROUP BY day` must keep the set of seen `user_id` values per group. If there are few groups (one per day), all records and all that state land on one task, and local-global aggregation cannot help because distinct sets are not mergeable by count. Split-distinct rewrites the aggregate into two levels: a **partial** aggregate grouped by the original key plus a bucket `MOD(HASH_CODE(user_id), N)`, computing the distinct count within each bucket, and a **final** aggregate that sums the bucket counts. Because each distinct value falls into exactly one bucket, the sum of per-bucket distinct counts is the overall distinct count, and the distinct-value state is spread across N tasks.

#### Example
```sql
SET 'table.optimizer.distinct-agg.split.enabled' = 'true';
SET 'table.optimizer.distinct-agg.split.bucket-num' = '1024';
-- before
SELECT day, COUNT(DISTINCT user_id) FROM clicks GROUP BY day;
-- after (generated)
SELECT day, SUM(cnt) FROM (
  SELECT day, COUNT(DISTINCT user_id) AS cnt FROM clicks
  GROUP BY day, MOD(HASH_CODE(user_id), 1024)) GROUP BY day;
```

**State:** distinct-value state is the same in total but partitioned across buckets; the final aggregate holds only N partial counts per group. **Changelog:** the partial aggregate now emits updates (-U/+U) into the final SUM, so the final aggregate consumes a retract stream even if the source is insert-only. **Latency:** an extra shuffle and update hop; usually combined with mini-batch and local-global to absorb the extra messages.

#### When it is valid
- Bucketing must be by a deterministic function of the distinct argument only.
- Non-distinct aggregates in the same query are split as well: SUM/COUNT are re-aggregated with SUM, MIN/MAX with MIN/MAX; aggregates with no merge-compatible re-aggregation block the rewrite.
- Multiple DISTINCT aggregates over different columns need an expand/union of bucket keys; the rewrite is correspondingly more complex.

#### Pitfalls
The rewrite pays off only for skewed, low-cardinality group keys; for many groups it doubles operators and messages for nothing.
