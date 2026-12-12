---
id: "col.join-filter-correlate"
title: "Join RHS-to-LHS filter correlation pushdown"
---

When a large fact table (LHS) is joined with a small broadcast or lookup dimension table (RHS), a post-join filter on RHS columns (such as `WHERE dim.region = 'EMEA'`) cannot normally be pushed directly onto the LHS storage scan because it references no LHS columns. Evaluating the join first forces a full scan of the LHS segment and a hash-table probe for every row, only to discard non-matching rows afterward.

RHS-to-LHS filter correlation evaluates the RHS filter against the small RHS table first to extract the set of matching RHS join keys. Those keys are then correlated across the equi-join condition into an `IN` or equality predicate on the LHS join column, which is pushed down into the LHS segment's bitmap or inverted index before any hash-join probing occurs.

#### Example

```sql
-- before: scan all orders, hash-join stores, then filter on stores.region
SELECT SUM(o.amount)
FROM orders o
JOIN stores s ON o.store_id = s.id
WHERE s.region = 'EMEA';
```

```text
-- after: evaluate s.region='EMEA' on small RHS -> extract matching ids {12, 19, 44}
--        push o.store_id IN (12, 19, 44) into LHS segment bitmap index
RHS: Filter(stores, region='EMEA') -> keys = {12, 19, 44}
LHS: BitmapIndexScan(orders, store_id IN {12, 19, 44}) -> HashJoin(stores) -> Sum(amount)
```

#### When it is valid

- The join is an **inner join** (or a **left outer join** where the post-join predicate is null-rejecting on the RHS, converting it into an inner join). For a true left outer join whose filter does not reject unmatched LHS rows, pushing RHS-derived keys onto LHS would wrongly drop unmatched LHS rows.
- The join condition is an equi-join (or conjunctive equi-join) between LHS column(s) and RHS key column(s) with matching comparison and type-coercion semantics.
- The RHS table is small and materialized (e.g., broadcast or in-memory lookup) so enumerating matching join keys is cheap, and the extracted key set stays below a cardinality cap so the pushed `IN` list does not degrade index evaluation.
- If the RHS predicate is selective enough to produce an empty key set, the inner join short-circuits immediately to an empty result.
