---
id: "pred.or-expansion"
title: "OR expansion to UNION ALL / OR factoring (`(a AND b) OR (a AND c) ⇒ a AND (b OR c)`)"
---

Plan disjuncts as separate accesses, allowing each branch to use its own seek or join algorithm.

#### Example

```text
WHERE p OR q → branch WHERE p UNION ALL branch WHERE q AND p IS NOT TRUE
```

#### When it is valid

Disjoint branches must preserve input duplicates and account for UNKNOWN. Alternatively union row identities before fetching rows.
