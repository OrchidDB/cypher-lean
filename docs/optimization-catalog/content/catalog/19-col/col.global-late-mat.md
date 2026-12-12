---
id: "col.global-late-mat"
title: "Distributed global late materialization"
---

In distributed analytical queries with `ORDER BY ... LIMIT K`, `LIMIT`, or highly selective joins that project wide payload columns (such as JSON documents, long text blobs, or dozens of attributes), materializing and shuffling those payload columns across network exchanges wastes bandwidth, serialization CPU, and sort-buffer memory on rows that are discarded immediately afterward.

Distributed global late materialization (GLM) strips non-key payload columns from the distributed scan and network exchange, carrying only compact `(source_id, row_id)` locators alongside the filter, join, or sort keys. Once the global `Top-N`, `Limit`, or join reduces the stream to a small number of surviving rows, an injected `FETCH`/`LOOKUP` operator issues targeted remote point lookups to the originating storage nodes to retrieve the wide payload columns only for the final rows.

#### Example

```sql
SELECT order_id, total_amount, raw_json_payload
FROM orders
ORDER BY total_amount DESC
LIMIT 50;
```

```text
-- before: shuffle wide raw_json_payload across all nodes before TopN
GlobalTopN(50) -> Exchange(Gather) -> LocalTopN(50)
  -> Scan(orders: order_id, total_amount, raw_json_payload)

-- after: shuffle only compact locators, then fetch payload for top 50 rows
Fetch(orders: raw_json_payload by (source_id, row_id))
  -> GlobalTopN(50) -> Exchange(Gather) -> LocalTopN(50)
    -> Scan(orders: source_id, row_id, order_id, total_amount)
```

#### When it is valid

- Storage nodes expose stable `(source_id, row_id)` locators that remain valid for the duration of the query snapshot (pinned against concurrent compaction, tablet migration, or garbage collection).
- Deferred payload columns are not referenced by any predicate, join key, sort key, or aggregation upstream of the `FETCH` operator.
- The row-reduction ratio is high enough (small `LIMIT K` or selective filter/join) that remote random point lookups cost less than shipping the payload columns through the exchange.
- Ordering from `ORDER BY` is preserved across the asynchronous `FETCH` step (for example, by tagging rows with their Top-N rank or re-aligning fetched payloads with the input tuple order).
