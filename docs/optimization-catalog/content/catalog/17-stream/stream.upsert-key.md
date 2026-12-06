---
id: "stream.upsert-key"
title: "Upsert-key derivation"
---

The upsert key of a changelog stream is a set of columns such that every update and delete is addressed to exactly one previous row. The optimizer derives it bottom-up the way unique keys are derived in batch (`cost.metadata`): a source primary key, the GROUP BY columns of an aggregate, the partition key plus row number of a Top-N, a join's key carried through when the join key covers a side's key. With upsert keys known, two expensive normalizing operators can often be removed.

**ChangelogNormalize** sits after an upsert source to turn the key-only upsert stream into a full retract stream; it stores the last row per key, which is a full copy of the table in state. If downstream only needs upserts on the same key, it can go away (or be kept but asked to produce less). **Sink upsert materializer** is placed before an upsert sink when the input's upsert key differs from the sink's primary key, because updates could otherwise arrive out of order across keys; it keeps a list of rows per sink key. When the derived upsert key equals (or is contained in) the sink PK, it is unnecessary.

#### Example
```sql
CREATE TABLE user_totals (user_id BIGINT, total DECIMAL(10,2),
  PRIMARY KEY (user_id) NOT ENFORCED) WITH ('connector' = 'upsert-kafka', ...);
-- before: upsert key unknown -> SinkUpsertMaterializer(user_id) in front of the sink
-- after: GROUP BY user_id gives upsert key {user_id} = sink PK -> write directly
INSERT INTO user_totals
SELECT user_id, SUM(amount) FROM orders GROUP BY user_id;
```
The materializer is controlled by `table.exec.sink.upsert-materialize` (`AUTO` decides by key comparison, `FORCE`, `NONE`).

#### When it is valid
- The derived upsert key must be equal to or a subset of the sink primary key; a superset or an unrelated key means two upstream keys can map to one sink row and interleave.
- Key derivation must not pass through non-deterministic projections or lookup joins whose results can change between +I and -D for the same row.
- Changing parallelism or partitioning between the key-producing operator and the sink must preserve per-key order (hash partitioning on the key does).

#### Pitfalls
`NONE` set by hand on a mismatched key produces silently wrong sink contents under concurrent updates. Joins of two upsert streams on a non-key column lose the upsert key and usually need retract mode.
