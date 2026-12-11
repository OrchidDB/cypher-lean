---
id: "order.star-schema"
title: "Star-schema join detection & DP pruning"
---

Analytical queries over star schemas join one large *fact* table to many smaller *dimension* tables (`F ⋈ D1 ⋈ D2 ⋈ ... ⋈ Dk`), with no direct predicates between the dimensions. Standard dynamic-programming (DP) join enumeration explores `O(2^k)` subsets—or even cross-product subsets of dimensions—even though joining two dimensions without the fact table almost always produces a Cartesian explosion, and the optimal plan is a left-deep (or right-deep hash-build) star around the fact table ordered by dimension selectivity.

Star-schema detection identifies the central fact table and its foreign-key-like dimension edges using table cardinalities, NDV/uniqueness statistics, and referential-integrity heuristics. Once a star (or snowflake) is detected, the optimizer can either prune non-star dimension-to-dimension subsets from the DP search space or apply a fast selectivity-ordered heuristic for the star block, keeping planning time tiny while finding near-optimal plans for 10+ table joins.

#### Example

```sql
-- schema: sales(date_id, store_id, prod_id, cust_id, amount) -- 1B rows (fact)
--         dim_date, dim_store, dim_product, dim_customer     -- 1K-100K rows (dimensions)
SELECT d.year, p.category, SUM(s.amount)
FROM sales s
JOIN dim_date d     ON s.date_id = d.id AND d.year = 2026
JOIN dim_store st   ON s.store_id = st.id AND st.region = 'West'
JOIN dim_product p  ON s.prod_id = p.id AND p.category = 'Books'
JOIN dim_customer c ON s.cust_id = c.id AND c.tier = 'Gold'
GROUP BY d.year, p.category;
```

```text
-- before: DP considers {d, st}, {d, p}, {st, p, c}, ... (Cartesian dimension subsets)
-- after:  Prune dimension-only subsets; pipeline fact probe through most selective dims first:
--         (((sales ⋈ dim_product) ⋈ dim_date) ⋈ dim_store) ⋈ dim_customer
```

#### When it is valid

- Join reordering of inner joins is always semantically valid; star-schema pruning is purely a **search-space restriction** to trade optimality guarantees for planning speed.
- Detection relies on accurate table row counts and column NDV/key metadata to distinguish the large fact table from small unique-key dimensions (typically checking that the dimension join key is near-unique and the fact table is significantly larger).
- Outer joins, semi/anti-joins, and non-equi-joins impose ordering constraints that must still be respected when forming or pruning the star.
- Trade-off: when two small dimensions have selective predicates *and* the fact table has a composite index on `(dim1_key, dim2_key)`, a Cartesian product of those two tiny dimensions followed by an index lookup into the fact table (a *star-join Cartesian plan*) can actually beat scanning the fact table—over-aggressive pruning can miss that plan.
