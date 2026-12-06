---
id: "phys.runtime-filter"
title: "Runtime join filters"
---

After a hash join's build side has been consumed, the set of join keys is known exactly. A
**runtime filter** summarizes it — as a Bloom filter, a min/max range, or a small IN-list — and
pushes it to the probe side's scan, possibly across exchanges and into storage. Probe rows that
cannot match are discarded before they are read, decoded, shuffled or joined; when the probe
side is partitioned on the join key, the filter can also prune whole partitions or files
("dynamic partition pruning"). This is a form of sideways information passing.

It pays off most in star joins: a selective dimension filter becomes a filter on the large fact
scan, which the static plan cannot express because the qualifying keys are unknown at plan time.

#### Example

```sql
SELECT SUM(s.amount)
FROM sales s JOIN stores st ON st.id = s.store_id
WHERE st.region = 'EU';
```

```text
-- after
HashJoin (s.store_id = st.id)
  -> Scan sales  [runtime filter: store_id IN bloom(st.id), min/max(st.id)]
  -> Hash <- Scan stores (region = 'EU')      -- builds filter
```

#### When it is valid

- The filter may only be applied to an input whose non-matching rows the join discards: either
  side of an inner join, the probe side of a semi join, the null-supplying side of an outer join.
  Never to the preserved side of an outer join, and never to drop rows feeding an anti join
  (Bloom false positives would also make that wrong).
- Bloom filters may give false positives but never false negatives, so they are only a pre-filter;
  the join still checks equality.
- The filter must be built from the *complete* build side. Applying a partial filter loses rows;
  if the filter is not ready, the probe must proceed unfiltered.
- Keys must be hashed/compared in the join's comparison type and collation.
- Plain `=` lets the filter drop NULL probe keys; null-safe equality must keep them.

#### Pitfalls

A filter that rejects little costs CPU on every probe row; engines usually estimate selectivity or
disable filters adaptively. Filters crossing a distribution boundary need merging of per-worker
partial filters before use.
