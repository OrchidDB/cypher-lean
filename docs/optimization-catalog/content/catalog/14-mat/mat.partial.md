---
id: "mat.partial"
title: "Partial materialization across engines"
---

Split one query into two parts that run on different engines: a *continuous* part, maintained incrementally by a streaming engine (e.g. Flink) that consumes table changelogs and writes a pre-joined and/or pre-aggregated table into a sink (a database table or key-value store), and a *residual* batch query that runs on demand over that sink plus, if needed, base tables. The continuous part takes the expensive, stable, parameter-independent work — big joins, aggregations over large histories — so each request does a small lookup and finishing work instead of recomputing from scratch.

The optimizer decides the cut: which operators move into the stream (they must be incrementally maintainable with bounded state) and which stay in the residual (parameter-dependent filters, `ORDER BY ... LIMIT`, non-monotonic or rarely used parts). It is view selection plus view matching, with the view maintained by a different engine.

#### Example

```sql
-- original request (parameter :region)
SELECT c.id, c.name, SUM(o.total) AS spend FROM customers c JOIN orders o ON o.customer_id = c.id
WHERE c.region = :region GROUP BY c.id, c.name ORDER BY spend DESC LIMIT 10;
-- continuous part (Flink SQL): upsert sink keyed by customer id
INSERT INTO customer_spend /* PRIMARY KEY (customer_id) NOT ENFORCED */
SELECT c.id, c.name, c.region, SUM(o.total) AS spend
FROM customers c JOIN orders o ON o.customer_id = c.id GROUP BY c.id, c.name, c.region;
-- residual batch query over the sink
SELECT customer_id, name, spend FROM customer_spend
WHERE region = :region ORDER BY spend DESC LIMIT 10;
```

The streaming job keeps join state for both inputs and one aggregate row per customer, emitting an update changelog that the upsert sink applies by key. The parameterized filter moves to the residual because the stream cannot know `:region`; grouping on `region` makes the filter applicable after aggregation.

#### When it is valid

- Same containment rules as view matching: the residual's filters must reference columns the sink exposes, and aggregates must be re-aggregatable if the residual groups coarser than the sink.
- The sink must apply the changelog correctly: an upsert key that is a real unique key of the streamed result, so updates and retractions replace the right rows.
- Consistency: the residual sees the sink as of some point in the stream, not a transactionally consistent snapshot with the base tables. The rewrite is valid only if the query tolerates that lag, or if every input of the residual comes from the same consistent stream point.
- Operators moved into the stream must be deterministic; non-deterministic functions (`now()`) mean something different when evaluated per change.

#### Pitfalls

- Unbounded streaming state (a join without a time bound, `COUNT(DISTINCT)` over all history) grows forever; prefer cuts where state is bounded by key cardinality or use TTL, which changes semantics.
- Moving a parameter-independent filter into the stream shrinks state; moving a parameter-dependent one is impossible, so group by the column instead.
- Residual queries may still need a join back to a base table; that join reintroduces the consistency question above.
