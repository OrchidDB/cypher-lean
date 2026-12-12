---
id: "agg.topn-pushdown"
title: "Top-N boundary pushdown into hash aggregation"
---

When a query groups by a key, sorts by that same grouping key, and takes only the first $K$ groups (`GROUP BY k ORDER BY k LIMIT K`), a naive hash aggregation materializes every distinct group in the input before passing the full hash table to a Top-N sort operator. On high-cardinality keys this wastes both memory and CPU on groups that can never survive the `LIMIT`.

Top-N boundary pushdown tracks the running $K$-th largest (or smallest) grouping key inside the hash aggregation itself—using a small bounded heap or ordered boundary—and discards incoming rows whose grouping key falls strictly outside the current Top-$K$ boundary without inserting them into the hash table. In a two-phase distributed aggregation, the same boundary pruning applies independently in each local partial aggregate as well as the global merge aggregate, shrinking both hash-table memory and network shuffle volume.

#### Example

```sql
SELECT customer_id, SUM(amount)
FROM orders
GROUP BY customer_id
ORDER BY customer_id ASC
LIMIT 100;
```

```text
-- before: hash aggregate builds full table over all distinct customer_ids
TopN(customer_id ASC, limit=100)
└── HashAgg(group=[customer_id], SUM(amount))
    └── Scan(orders)

-- after: hash aggregate maintains K-th key bound and drops keys > bound
TopN(customer_id ASC, limit=100)
└── HashAgg(group=[customer_id], SUM(amount), topn_bound=100 ASC)
    └── Scan(orders)
```

#### When it is valid

- The `ORDER BY` expression is a prefix of (or depends solely on) the `GROUP BY` keys, **not** on an aggregate result (such as `ORDER BY SUM(amount) DESC`), because aggregate values are not finalized until all rows of a group have been seen.
- There is no `HAVING` clause that can filter out groups inside the current Top-$K$ boundary—otherwise a dropped group beyond the $K$-th key might have been needed to fill the `LIMIT`.
- Any `OFFSET` is folded into the boundary size (`K = LIMIT + OFFSET`).
- Ties on the `ORDER BY` key prefix (when `ORDER BY` is a strict prefix of `GROUP BY`) must keep all groups equal to the $K$-th boundary key, only pruning keys strictly worse than the boundary.
