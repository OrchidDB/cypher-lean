---
id: "agg.groupby-top-key"
title: "Top-key filter below grouped aggregate"
---

When Top-N orders by a prefix of the group keys, bound the aggregate input to rows whose key can be among the top N distinct keys.

#### Example

```sql
-- before
SELECT k, sum(v) FROM t GROUP BY k ORDER BY k LIMIT 10
-- after
TOP_N(10,k) <- AGG(k; sum v) <- TOP_KEY_FILTER(10, k) <- scan(t, dyn filter k <= b)
```
