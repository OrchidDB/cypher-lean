---
id: "phys.output-requirements"
title: "Output requirement bracketing"
---

During physical plan optimization, intermediate passes—such as repartitioning, join-distribution changes, or parallel scan rewrites—can inadvertently destroy the query's top-level ordering (`ORDER BY`) or single-partition output requirement because no operator sits above the root to advertise those constraints. **Output requirement bracketing** wraps the root physical plan in a temporary pseudo-operator (`OutputRequirementExec`) at the start of physical optimization that explicitly declares the required global sort order and output partitioning, then strips the wrapper once optimization finishes. Every intermediate physical rule inspects and preserves those properties automatically, preventing lost sorts or missing final merges without coupling every rule to top-level query metadata.

#### Example

```sql
SELECT cust_id, amount FROM orders ORDER BY amount DESC;

-- before bracketing: a repartition/parallelism rule at the root may drop global order
-- Sort(amount DESC) -> Scan orders

-- during physical optimization: wrapper pins required distribution & ordering
-- OutputRequirement(single_partition, order=[amount DESC])
--   -> SortPreservingMerge(amount DESC) -> Sort(amount DESC) -> Scan orders

-- after physical optimization: wrapper is stripped, leaving a valid physical plan
-- SortPreservingMerge(amount DESC) -> Sort(amount DESC) -> Scan orders
```

#### When it is valid

- Always semantically valid: the bracketing node is purely a compile-time carrier of physical property requirements and is removed before execution.
- All physical optimization passes between insertion and removal must honor the standard required-ordering and required-distribution contract of child operators.
