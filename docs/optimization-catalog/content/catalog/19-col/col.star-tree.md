---
id: "col.star-tree"
title: "Star-Tree multi-dimensional pre-aggregation traversal"
---

A Star-Tree index is a hierarchical, multi-dimensional tree built inside a columnar segment over a chosen ordered list of split dimensions `(d1, d2, ...)` and a set of pre-aggregated metrics. Each internal node splits on the next dimension into child nodes per distinct value, plus a special "star" (`*`) child that stores pre-aggregated records across all values of that dimension. Splitting stops when a node contains fewer than a configured threshold `T` of documents, bounding both index size and worst-case scan work.

When a filtered aggregation arrives, the engine traverses the Star-Tree from the root: if a dimension is constrained by a predicate, it descends into the matching value children; if a dimension is unconstrained and not in `GROUP BY`, it descends directly into the single `*` node instead of scanning all child subtrees. The query finishes by reading only the pre-aggregated records at the reached leaves, giving predictable sub-millisecond latency with a tunable space-time trade-off.

#### Example

```sql
-- Star-Tree split order: (country, device, os), metric: SUM(revenue)
SELECT device, SUM(revenue)
FROM clicks
WHERE country = 'US'
GROUP BY device;
```

```text
-- before: scan all 'US' rows across every os value and aggregate

-- after: Star-Tree traversal
Root
 └─ country='US'            (predicate matches single branch)
     ├─ device='mobile' ──► os='*'  (pre-aggregated across all OSes -> read 1 record)
     └─ device='desktop' ─► os='*'  (pre-aggregated across all OSes -> read 1 record)
```

#### When it is valid

- Every referenced aggregate must be pre-computed in the Star-Tree and be safely re-aggregatable (e.g., `SUM`, `COUNT`, `MIN`, `MAX`, or mergeable sketches).
- All filter predicates and `GROUP BY` columns must be covered by the Star-Tree's split dimensions (or, for leaf-level residual filters, evaluated only when the tree descends to raw leaf documents).
- Segment deletes or updates must be reflected in the Star-Tree; otherwise, segments with live deletions must fall back to the base columnar scan.

#### Pitfalls

- Predicates using `NOT IN`, `!=`, or `OR` across multiple dimensions may force traversal of many branches or disqualify the `*` shortcut, degrading toward a full scan.
- High-cardinality dimensions placed early in the split order inflate tree fan-out and storage overhead unless leaf threshold `T` is tuned carefully.
