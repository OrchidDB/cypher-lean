---
id: "stream.window-tvf-fusion"
title: "Window TVF fusion into window aggregate / rank / dedup / join"
---

Fold the window-assigning table function into the downstream window operator.

#### Example

```sql
SELECT * FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY window_start, window_end ORDER BY price DESC) rn
  FROM TABLE(TUMBLE(TABLE Bid, DESCRIPTOR(bidtime), INTERVAL '10' MINUTES))) WHERE rn <= 3
-- WindowRank(window=[TUMBLE(...)], rankRange=[1,3])
```
