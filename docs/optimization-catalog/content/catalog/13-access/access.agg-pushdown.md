---
id: "access.agg-pushdown"
title: "Aggregate push-down into source"
---

Push local aggregates into connectors implementing SupportsAggregatePushDown.

#### Example

```text
SUM(amount) GROUP BY region → request partial or complete aggregation from a source that advertises it
```
