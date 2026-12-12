---
id: "col.adaptive-dop"
title: "Runtime adaptive pipeline DOP scaling"
---

Choosing a static degree of parallelism (DOP) at query-compile time relies on cardinality estimates that frequently drift by orders of magnitude after selective filters, joins, or aggregations. Running downstream pipelines with too many parallel drivers on a tiny intermediate result wastes scheduling overhead, memory, and exchange buffers; running with too few drivers on an unexpectedly large intermediate result starves CPU cores.

Runtime adaptive pipeline DOP scaling inserts lightweight statistics collection at pipeline breaks—recording actual row counts and byte volumes as data lands in a materializing sink—and uses those runtime measurements to scale the downstream pipeline's driver parallelism up or down before scheduling it.

#### Example

```sql
SELECT d.dept_name, AVG(e.salary)
FROM employees e
JOIN departments d ON e.dept_id = d.id
WHERE e.hire_date >= '2025-01-01'
GROUP BY d.dept_name;
```

```text
-- before: static DOP = 32 for all pipelines regardless of actual intermediate size
Pipeline 1 (DOP=32): Scan(employees) -> Filter -> HashJoin -> LocalAgg -> Exchange
Pipeline 2 (DOP=32): GlobalAgg -> Output   -- 32 drivers for only 12 rows

-- after: adaptive DOP at pipeline break
Pipeline 1 (DOP=32): Scan(employees) -> Filter -> HashJoin -> LocalAgg -> StatsSink
  [StatsSink observes 12 rows, 480 B -> scales downstream DOP from 32 to 1]
Pipeline 2 (DOP=1):  StatsSource -> GlobalAgg -> Output
```

#### When it is valid

- DOP adjustment occurs strictly at a pipeline breaker (such as after a hash-join build, sort, exchange, or local aggregation) before downstream pipeline drivers are instantiated.
- Downstream operators must be independent of any fixed driver count assumed upstream, or an adaptive exchange between the breaker and the downstream pipeline must repartition data to match the new DOP.
- If downstream execution relies on co-located partitioning (e.g., a co-located join with another branch whose DOP is fixed), both sides must share the same effective partition count or insert a repartitioning exchange.
