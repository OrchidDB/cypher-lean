---
id: "phys.dynamic-broadcast-leaf"
title: "Dynamic broadcast semi-join pushdown to leaf stage"
---

In a multi-stage distributed engine, a selective semi-join (such as `WHERE customer_id IN (SELECT id FROM vip_customers)`) normally executes in an intermediate join stage: leaf nodes scan and emit the entire fact table across the network before the join stage discards non-matching rows.

Dynamic broadcast semi-join pushdown evaluates the small right-hand side first, broadcasts its distinct key set down to the leaf storage nodes, and injects it as a dynamic `IN` filter directly into the leaf scan pipeline. Because the predicate arrives at the leaf stage before scanning, storage nodes can evaluate it with inverted indexes, dictionary filters, or bloom/min-max segment pruning—skipping entire segments and avoiding network transfer of non-matching fact rows.

#### Example

```sql
SELECT o.region, SUM(o.amount)
FROM orders o
WHERE o.customer_id IN (SELECT id FROM customers WHERE tier = 'platinum')
GROUP BY o.region;
```

```text
-- before: full fact scan sent to intermediate semi-join stage
HashSemiJoin(o.customer_id = c.id)
├── Exchange(Scan(orders))
└── Exchange(Filter(tier='platinum', Scan(customers)))

-- after: right-side keys broadcast into leaf scan index/filter pipeline
PartialAgg(region, SUM(amount))
└── LeafScan(orders, dynamic_in_filter(customer_id IN $broadcast_ids))
      <-- Broadcast(Distinct(Filter(tier='platinum', Scan(customers))))
```

#### When it is valid

- The join is an equi semi-join (or inner join where the semi-join filter is pushed down as an additional pre-filter while keeping the original join if right-side columns are needed).
- The right-hand side is independent of the left-hand side (no correlation) and small enough that its distinct key set fits within a configured broadcast and leaf-filter cardinality budget; if it exceeds the budget at runtime, execution falls back to a standard distributed join.
- `NULL` semantics match SQL `IN` / semi-join rules: `NULL` keys on the right-hand side never match `NULL` keys on the left-hand side (and for anti-joins / `NOT IN`, a single `NULL` on the right-hand side must short-circuit to empty).
