---
id: "stream.multi-join"
title: "Multi-way and delta streaming joins"
---

A chain of binary regular joins `((A ⋈ B) ⋈ C) ⋈ D` keeps state for both inputs of every join, and the inputs of upper joins are themselves join results: the intermediate `A ⋈ B` is materialized in the state of the next join, then `A ⋈ B ⋈ C` in the next, and so on. Intermediate state can be far larger than the base tables, and an update to A cascades through several operators, each retracting and re-emitting intermediate rows.

A **multi-way join** operator joins all inputs that share a common join key (or key chain) in one operator that keeps only the base inputs' state per key, and on each input change probes the other inputs directly. Intermediate results are never stored, and an update produces its changes in one step. A **delta join** goes further: when every input is an indexed, lookup-able table (e.g. a key-value or lake table with an index on the join key), the operator keeps no join state at all; on a change to one input it looks up matching rows of the others, applying the delta rule ΔA ⋈ B ⋈ C. State drops to near zero, at the cost of lookups per change.

#### Example
```sql
-- three streams keyed by order_id
SELECT o.id, p.status, s.carrier
FROM orders o JOIN payments p ON o.id = p.order_id
              JOIN shipments s ON o.id = s.order_id;
```
```text
before: Join(o.id = s.order_id)          state: (o ⋈ p) rows + s rows
          Join(o.id = p.order_id)        state: o rows + p rows
after:  MultiJoin(o, p, s on order_id)   state: o + p + s rows only
```

#### When it is valid
- Multi-way: inputs must be co-partitionable on one key so a single keyed operator can see all matching rows; inner and left joins are usually supported, other outer-join mixes may not be.
- Delta join: each side must support lookup on the join key, and lookups must observe a consistent version: an input row must not join with a counterpart change both via its own delta and via the counterpart's delta (double counting) or via neither.

#### Pitfalls
A multi-way join probes all inputs for every change, which can cost more CPU than a binary cascade when one input is tiny and changes constantly. Delta joins move load to the external store.

#### For a graph→SQL compiler
Multi-hop patterns like `(a)-[:R]->(b)-[:S]->(c)` compile to join chains through node and edge tables; when consecutive hops share a key, a multi-way join keeps intermediate path state out of the streaming job.
