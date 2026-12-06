---
id: "stream.temporal-join"
title: "Temporal and lookup joins"
---

Enriching a fact stream with a changing dimension (currency rates, product catalog) as a regular join is both expensive and usually wrong: the join keeps both sides in state forever, and when a dimension row changes it retracts and re-emits every past fact that joined it. A **temporal join** `FOR SYSTEM_TIME AS OF` joins each fact with the version of the dimension row valid at the fact's time and never revisits it. The output is **insert-only** for an insert-only probe side, and state is limited to the dimension's version history not yet passed by the watermark (event-time variant) or to nothing at all (lookup variant).

The **event-time temporal join** requires a versioned table: a primary key plus an event-time attribute, typically a changelog (upsert) source. The operator buffers probe rows until the watermark reaches their timestamp, then joins against the version valid at that time and drops older versions. The **processing-time lookup join** queries an external store (JDBC, HBase, a key-value cache) for the current value when the probe row arrives; no dimension state is held in the job.

#### Example
```sql
-- before: regular join, unbounded state, retracts history when rates change
SELECT o.id, o.amount * r.rate FROM orders o JOIN rates r ON o.cur = r.cur;
-- after: event-time temporal join against versioned rates (PK cur, watermark on r.ts)
SELECT o.id, o.amount * r.rate FROM orders o
JOIN rates FOR SYSTEM_TIME AS OF o.order_ts AS r ON o.cur = r.cur;
-- or lookup join against an external table (o.proc_time AS PROCTIME())
SELECT o.id, c.tier FROM orders o
JOIN customers FOR SYSTEM_TIME AS OF o.proc_time AS c ON o.cust_id = c.id;
```

#### When it is valid
- This is a change of semantics, not an equivalence: it is correct only when "as of fact time" is what the query means. The optimizer cannot convert a regular join on its own.
- The join condition must include an equality on the dimension's primary key (event-time) or on lookup-able key columns (lookup join).
- Event-time: both sides need watermarks; output latency is bounded by the slower watermark. Processing-time lookups are non-deterministic on replay.

#### Pitfalls
A lookup join that is later followed by an update stream can produce mismatched retractions, because the same key may look up a different value when its -U is processed; planners may need to materialize lookup results. See `stream.async-lookup` for throughput.
