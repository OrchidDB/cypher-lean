---
id: "stream.dag-filter-relax-cse"
title: "Filter-relaxation CSE sharing unfiltered streaming joins across sinks"
---

When one sink computes a filtered `streamJoin` (e.g., `offer ⋈ vendor` with `country = 'US'`) and another sink computes an unfiltered `streamJoin` over the same inputs, shares the unfiltered join operator in the Flink DAG and applies the selective predicate as a stateless `Calc` filter on the filtered branch (`evalFlinkAt_filter_relax_share`), eliminating an entire duplicate stateful RocksDB join operator.

#### Example

```sql
-- Shared unfiltered join view (1 RocksDB join instead of 2)
CREATE TEMPORARY VIEW __v_offer_vendor AS
SELECT o.nr, o.product, o.price, o.deliverydays, v.label, v.country
FROM offer AS o JOIN vendor AS v ON o.vendor = v.nr;

-- Filtered sink applies stateless Calc over shared view
INSERT INTO bsbm_mat_us_offers
SELECT nr, product, price FROM __v_offer_vendor WHERE country = 'US' AND deliverydays <= 3;
```
