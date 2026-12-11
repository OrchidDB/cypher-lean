---
id: "proj.costed-placement"
title: "Cost- and width-guided projection placement"
---

Uses propagated column statistics, expression evaluation cost estimates, and column byte-widths to decide whether to push a computed projection down below joins/filters or lift it above them. Naive rule-based placement either evaluates expensive expressions on rows that a downstream filter or selective join will discard, or carries wide raw columns through hash-join build tables and sorts when a compact derived expression would be cheaper to materialize.

By trading off expression CPU cost against intermediate tuple width and estimated operator cardinalities, the optimizer lifts costly or width-expanding expressions above selective operators while pushing width-shrinking expressions (such as extracting a small key from a large payload) below joins and pipelines.

#### Example

```sql
-- before: wide json_payload carried or expensive parse evaluated at the wrong level
SELECT o.order_id, parse_json(o.payload) AS doc
FROM orders o
JOIN active_accounts a ON a.acct_id = o.acct_id;

-- after (expensive/widening expression lifted above selective join):
--   PROJECTION(o.order_id, parse_json(o.payload))
--     └── HASH JOIN (orders ⋈ active_accounts)
-- after (cheap/shrinking expression like length(o.payload) pushed below join):
--   HASH JOIN (PROJECTION(o.order_id, o.acct_id, length(o.payload)) ⋈ active_accounts)
```

#### When it is valid

- Expressions moved across joins or filters must be deterministic, side-effect-free, and safe from new runtime errors (such as division by zero or invalid casts on rows that a filter would have excluded).
- Pushing a projection below a join requires that all referenced columns come from a single input side and that outer-join null semantics are preserved.
- Reliable cardinality and width statistics must be available; poor estimates can cause a costly expression to be evaluated more times than necessary.
