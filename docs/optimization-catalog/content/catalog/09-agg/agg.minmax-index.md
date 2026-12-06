---
id: "agg.minmax-index"
title: "MIN/MAX via index / ordered scan; COUNT(*) from metadata"
---

Use an ordered index boundary to get a minimum or maximum with an early stop.

#### Example

```text
SELECT MIN(ts) FROM events WHERE site=7 → seek first non-null ts in index(site,ts)
```

#### When it is valid

The ordering, filters and collation must match, and the empty result must be NULL for the scalar aggregate.
