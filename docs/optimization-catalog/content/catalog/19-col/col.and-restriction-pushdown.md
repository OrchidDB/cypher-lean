---
id: "col.and-restriction-pushdown"
title: "Eager & streaming AND restriction pushdown"
---

In a conjunction (`AND`) of filter predicates, evaluating every branch over the entire segment and intersecting their resulting `docId` sets wastes work on rows that a selective branch has already eliminated. Restriction pushdown propagates the matched `docId` bitmap from a selective index-backed branch down into downstream scan and composite (`AND`/`OR`/`NOT`) filter operators so they only inspect candidate rows within that restricted set.

In eager mode, the selective branch produces a complete `docId` bitmap that is passed down before remaining branches execute. In streaming mode—especially valuable for `LIMIT` queries—the restricting branch yields bounded chunks of matching `docId`s lazily, and downstream branches evaluate only the current chunk, allowing execution to terminate as soon as `LIMIT` surviving rows are found.

#### Example

```sql
SELECT order_id, notes
FROM orders
WHERE tenant_id = 42 AND notes LIKE '%expedite%'
LIMIT 20;
```

```text
-- before: independent evaluation + bitmap intersection
Limit(20)
  AND
    IndexFilter(tenant_id = 42)          -- 500 matching docIds
    ScanFilter(notes LIKE '%expedite%')  -- scans all 10M rows

-- after: streaming restriction pushdown
Limit(20)
  StreamingAND
    Driver: IndexFilter(tenant_id = 42)  -- yields docId chunks
    Restricted: ScanFilter(notes LIKE '%expedite%', only docIds in chunk)
```

#### When it is valid

- All predicates in the conjunction share a consistent, immutable segment `docId` space.
- Under SQL three-valued logic, `WHERE` drops rows evaluating to `FALSE` or `UNKNOWN`, so any row rejected by one `AND` branch can never satisfy the conjunction regardless of the other branches.
- When pushing a restriction into an `OR` or `NOT` child, the restriction acts as a candidate mask intersected with the child's result rather than altering the child's internal boolean semantics.
- Streaming early termination requires that no blocking operator (such as `ORDER BY` without matching index order or `GROUP BY`) sits between the restricted filter and the `LIMIT`.
