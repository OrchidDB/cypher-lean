---
id: "agg.group-trim"
title: "Stage-level Top-K group trimming"
---

In a distributed `GROUP BY ... ORDER BY <agg> LIMIT K` query over high-cardinality keys, each worker's local aggregation table can accumulate millions of groups even though the final query returns only $K$ rows. Unlike key-ordered Top-N pushdown, sorting by an aggregate value (`SUM(amount) DESC`) prevents dropping unseen keys up front because a group's final value is unknown until all partitions are merged.

Stage-level group trimming periodically sorts and truncates each segment's or worker's intermediate group table to a larger safety cap $M \gg K$ (for example, $\max(5K, 5000)$) before shipping partial results upstream. Trimming bounds memory per worker and sharply reduces network shuffle volume, trading exactness on borderline tail groups for predictable latency and memory safety.

#### Example

```sql
SELECT product_id, SUM(revenue) AS rev
FROM sales
GROUP BY product_id
ORDER BY rev DESC
LIMIT 20;
```

```text
-- before: each worker shuffles all 2M local product groups to the coordinator
TopN(rev DESC, limit=20)
└── GlobalHashAgg(product_id, SUM(revenue))
    └── Exchange(all 2M groups per worker)
        └── LocalHashAgg(product_id, SUM(revenue))

-- after: each worker trims local table to top M=5000 groups before shuffle
TopN(rev DESC, limit=20)
└── GlobalHashAgg(product_id, SUM(revenue))
    └── Exchange(<= 5000 groups per worker)
        └── LocalHashAgg(product_id, SUM(revenue), trim_to=5000)
```

#### When it is valid

- Strictly exact only when the input is already partitioned by the full `GROUP BY` key (so each group exists on a single worker) and there is no `HAVING` clause that filters out groups after trimming.
- When groups are split across multiple segments or workers, trimming is an **approximate** heuristic: a group whose partial sum is modest on every worker could still rank in the global Top-$K$ after summing. It must therefore only be enabled when approximate Top-$K$ trimming is explicitly allowed or when the safety multiplier $M$ is tuned for the workload's skew.
- Disabled when `HAVING` predicates, non-monotonic expressions in `ORDER BY`, or negative values in `SUM` can invalidate local partial rankings.
