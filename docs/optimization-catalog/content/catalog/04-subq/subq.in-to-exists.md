---
id: "subq.in-to-exists"
title: "IN-to-EXISTS predicate pushdown"
---

Rewrite IN into a correlated EXISTS with oe=ie pushed into the subquery (NULL-safe via trigger conditions), possibly down to a single index lookup.

#### Example

```text
-- before
WHERE oe IN (SELECT ie FROM t2 WHERE c>0)
-- after
WHERE EXISTS (SELECT 1 FROM t2 WHERE c>0 AND trigcond(oe=ie))
-- -> <index_lookup>(oe in t2 on idx where c>0)
```
