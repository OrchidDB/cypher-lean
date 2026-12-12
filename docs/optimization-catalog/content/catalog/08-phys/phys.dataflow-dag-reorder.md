---
id: "phys.dataflow-dag-reorder"
title: "Dataflow DAG locality reordering and parallel scheduling"
---

After horizontal partitioning (splitting scans and operators into per-partition slices), an intermediate-representation (IR) instruction graph often lists instructions in logical-plan order—all scans first, then all filters, then all projections—causing every partition's intermediate buffers to stay live simultaneously and thrashing CPU caches and memory bandwidth.

Locality reordering topologically sorts the instruction DAG to execute each partition's producer-to-consumer chain back-to-back before moving to the next partition, minimizing live intermediate lifetimes and keeping hot vectors in L1/L2 cache. Once chains are grouped, independent partition pipelines are wrapped in a parallel dataflow block so a worker pool can execute them concurrently while preserving cross-partition synchronization barriers (such as final merges or global aggregates).

#### Example

```text
-- before: breadth-first order keeps all 4 partition buffers live at once
v0 := scan(orders, p0);  v1 := scan(orders, p1);
v2 := scan(orders, p2);  v3 := scan(orders, p3);
f0 := filter(v0, amt>9); f1 := filter(v1, amt>9);
f2 := filter(v2, amt>9); f3 := filter(v3, amt>9);
res := union(f0, f1, f2, f3)

-- after: depth-first locality chains wrapped in a parallel dataflow block
dataflow {
  { v0 := scan(orders, p0); f0 := filter(v0, amt>9); }
  { v1 := scan(orders, p1); f1 := filter(v1, amt>9); }
  { v2 := scan(orders, p2); f2 := filter(v2, amt>9); }
  { v3 := scan(orders, p3); f3 := filter(v3, amt>9); }
}
res := union(f0, f1, f2, f3)
```

#### When it is valid

- Reordering strictly respects all data dependencies (def-use edges) and memory/side-effect barriers in the instruction DAG.
- Instructions placed in parallel dataflow branches are free of shared mutable state, or synchronize explicitly at the barrier following the block.
- Any operator that requires a deterministic output order either preserves partition order at the merge step or is excluded from reordering across its ordering boundary.
