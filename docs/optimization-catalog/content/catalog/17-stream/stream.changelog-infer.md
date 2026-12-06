---
id: "stream.changelog-infer"
title: "Changelog-mode inference"
---

Every edge of a streaming plan carries a changelog mode: **insert-only** (+I), **upsert** (+I/+U/-D keyed by a unique key, no update-before), or **retract** (+I/-U/+U/-D). Changelog inference is a two-pass plan analysis. A bottom-up pass computes which kinds each operator *can produce* (a source on an upsert topic produces upserts; a non-windowed GROUP BY over an insert-only input produces updates; a window aggregate produces inserts only). A top-down pass computes which kinds each consumer *requires*: whether it needs update-before messages, or can work from upserts alone because it is keyed on the same key.

The payoff is that operators are physically configured to emit the cheapest mode their consumers accept. Dropping -U messages roughly halves update traffic and lets the upstream aggregate skip reading the previous value for retraction, and operators that know their input is insert-only pick simpler, smaller-state implementations (e.g. append-only Top-N, or MAX without keeping all values to support retraction).

#### Example
```sql
-- before: assume worst case, every edge is a retract stream
-- GroupAgg(user) emits -U/+U  ->  GroupAgg(cnt) consumes retractions  ->  sink
-- after: inference result
SELECT cnt, COUNT(*) AS users FROM (
  SELECT user_id, COUNT(*) AS cnt FROM clicks GROUP BY user_id   -- emits +I/-U/+U (needed: outer agg must subtract old cnt)
) GROUP BY cnt;                                                   -- emits +I/+U only: sink has PK (cnt), no -U needed
```

#### When it is valid
- Upsert mode (no -U) is only allowed when the consumer is keyed by a unique key of the stream, so a +U can overwrite the previous row by key.
- An operator that changes the grouping (the outer GROUP BY cnt above) must receive -U, since the old value lives under a different key.
- Non-deterministic expressions over an update stream (e.g. `NOW()`, a lookup to a changing table) can make the -U not match the earlier +I; inference must account for this, or force materialization.

#### Pitfalls
Sinks that cannot accept updates (append-only files, Kafka without upsert) fail at planning time once inference shows an update stream reaches them. Getting the "required" pass wrong silently corrupts results downstream, which is why rules for keys (`stream.upsert-key`) are tied closely to this analysis.
