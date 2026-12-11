---
id: "phys.interleaved-mstvf"
title: "Interleaved Execution for Multi-Statement TVFs"
---

Pauses query compilation to materialize a multi-statement table-valued function (MSTVF) subtree first, then feeds its exact runtime row count back into the optimizer before planning downstream joins, aggregations, and memory grants. Because MSTVFs encapsulate imperative procedural logic, static optimizers typically fall back to a blind fixed-cardinality guess (such as 100 rows), which frequently triggers catastrophic nested-loop joins and severe sort/hash spills when the function actually returns tens of thousands of rows.

Interleaving execution of the opaque TVF with optimization of the surrounding query eliminates that cardinality blindness at the cost of deferring full plan finalization until the TVF finishes materializing.

#### Example

```sql
SELECT o.order_id, o.amount
FROM orders o
JOIN fn_eligible_customers(@region) c ON c.cust_id = o.cust_id;

-- before (fixed 100-row guess for MSTVF):
--   Nested Loops Join (est=100, actual=50,000) -> huge random I/O & memory spill
-- after (interleaved execution):
--   1. Execute & materialize fn_eligible_customers(@region) -> observe exact 50,000 rows
--   2. Resume optimization with cardinality=50,000 -> Hash Join + right-sized memory grant
```

#### When it is valid

- Applies to read-only `SELECT` statements where the MSTVF is not correlated with an outer row (e.g., not on the inner side of a `CROSS APPLY` referencing outer columns).
- The MSTVF must be safe to materialize independently before downstream operators run, without violating statement-level snapshot or transaction semantics.
- If the compiled plan is cached and reused with different parameters whose TVF output cardinality varies wildly, the first execution's observed row count may not fit subsequent calls.
