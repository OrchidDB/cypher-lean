---
id: "setop.join-distribute"
title: "Join distributed over UNION ALL"
---

(A UNION ALL B) JOIN C -> (A JOIN C) UNION ALL (B JOIN C).

#### Example

```text
X JOIN (A UNION ALL B) → (X JOIN A) UNION ALL (X JOIN B) for a valid inner-join case
```
