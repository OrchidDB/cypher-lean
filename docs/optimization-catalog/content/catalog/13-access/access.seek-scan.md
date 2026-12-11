---
id: "access.seek-scan"
title: "SeekScan adjacent-key probe for IN-list index lookups"
---

When an index scan evaluates an `IN (...)` predicate on a leading key column (`WHERE k IN (10, 11, 12, 15, 20)`), the standard execution strategy sorts the `IN` list and performs a full B-tree root-to-leaf seek for every value. When the `IN` values are dense or clustered (for example, sequential IDs, consecutive dates, or low-cardinality enum codes), those repeated root-to-leaf traversals repeatedly descend the same tree path just to land a few entries forward on the same leaf page.

`SeekScan` optimizes multi-value index lookups by probing a small number of adjacent leaf entries forward from the current cursor position before falling back to a full B-tree seek. If the next `IN` key (or a key greater than it, proving absence) is found within a few linear steps on the current leaf page, the lookup finishes in `O(1)` without re-traversing internal B-tree nodes.

#### Example

```sql
-- schema: orders(id PK, customer_id, status), index ix_cust(customer_id)
SELECT id, status
FROM orders
WHERE customer_id IN (1001, 1002, 1003, 1004, 1005);
```

```text
-- before: 5 separate root-to-leaf B-tree seeks
--   SeekGE(1001) -> SeekGE(1002) -> SeekGE(1003) -> SeekGE(1004) -> SeekGE(1005)
--
-- after:  1 root-to-leaf seek, then adjacent leaf probes
--   SeekGE(1001) -> SeekScan(1002) -> SeekScan(1003) -> SeekScan(1004) -> SeekScan(1005)
--   (falls back to full SeekGE only if next key is not found within K leaf steps)
```

#### When it is valid

- The `IN` list (or multi-key loop values) must be **deduplicated and sorted** in the same direction and collation order as the B-tree index, so each subsequent target key is strictly greater than the previous one.
- Works for both equality `IN` lists on a leading index prefix and multi-column `IN` / skip-scan loops where the cursor advances monotonically across the index.
- The probe limit `K` (typically a small constant like 4–10 entries) caps the worst-case overhead when keys are sparse: if the target is not reached within `K` steps, the operator immediately performs a normal binary-search B-tree seek.
- Safe only when the index is not modified concurrently in a way that invalidates the leaf cursor between probes.
