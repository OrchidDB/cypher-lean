---
id: "col.projection-chain"
title: "Fused OID projection-chain execution"
---

In late-materializing columnar engines, filters, joins, and sorts emit chains of positional row-ID (OID) mappings rather than copying payload columns immediately. Reconstructing a payload column at the end of a query therefore becomes a sequence of nested positional lookups—`projection(a, projection(b, c))`—where each step indexes into the next array. Executing each projection as a separate operator materializes an intermediate OID array per hop, doubling memory bandwidth and polluting CPU caches.

Fused projection-chain execution recognizes contiguous chains of positional OID lookups in the physical plan and collapses them into a single multi-hop `projectionpath(a, b, ..., payload)` operator. For each output position `i`, the fused loop chases the OIDs through all intermediate arrays in registers (`payload[c[b[a[i]]]]`) and writes the final value directly to the output vector, eliminating all intermediate buffers and keeping the lookup chain cache-friendly.

#### Example

```sql
SELECT p.name
FROM orders o
JOIN customers c ON o.cust_id = c.cust_id
JOIN products  p ON o.prod_id = p.prod_id
WHERE c.region = 'EU';
```

```text
-- before:
--   t1 = projection(cand_eu, join_o_c_oids)     -- materializes intermediate OID vector
--   t2 = projection(t1,      join_o_p_oids)     -- materializes second OID vector
--   out = projection(t2,     p.name)

-- after (fused projection chain):
--   out = projectionpath(cand_eu, join_o_c_oids, join_o_p_oids, p.name)
--         -- single loop: out[i] = p.name[join_o_p_oids[join_o_c_oids[cand_eu[i]]]]
```

#### When it is valid

- Every intermediate array in the chain must be a valid positional OID mapping (dense or zero-based with known sequence base) whose non-null entries are in bounds for the next array in the chain.
- Intermediate OID results are not shared by another consumer in the plan DAG (or if shared, the cost model confirms recomputing the hop is cheaper than materializing and reading the intermediate array).
- `NULL` (nil) OIDs produced by outer joins must short-circuit the hop chain and emit `NULL` in the final output rather than dereferencing an invalid index.
