---
id: "access.fulltext"
title: "Full-text index scan with top-k pushdown"
---

Use the full-text index for MATCH predicates and push relevance ordering and LIMIT into it.

#### Example

```sql
SELECT * FROM a WHERE MATCH(body) AGAINST('db') ORDER BY MATCH(body) AGAINST('db') DESC LIMIT 10;
```
