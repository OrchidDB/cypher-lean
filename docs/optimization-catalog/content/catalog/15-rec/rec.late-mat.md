---
id: "rec.late-mat"
title: "Late materialization out of recursion"
---

A recursive CTE stores every row it produces in the working table and the accumulated result, and under `UNION` it hashes and compares whole rows to deduplicate. If those rows carry wide payload columns (names, descriptions, JSON properties) that the recursive step never looks at, every iteration copies them for nothing. Late materialization keeps only the keys the step needs (node id, plus depth or other loop state) inside the recursion and joins the payload in once, after the fixpoint, for the rows that are actually returned.

#### Example

```cypher
MATCH (a:Person {id: 1})-[:KNOWS*1..3]->(b) RETURN DISTINCT b.name, b.email, b.bio
```

```sql
-- before: payload carried through every iteration and in the UNION dedup key
WITH RECURSIVE r(id, depth, name, email, bio) AS (
  SELECT p.id, 1, p.name, p.email, p.bio FROM knows k JOIN person p ON p.id = k.dst WHERE k.src = 1
  UNION
  SELECT p.id, r.depth + 1, p.name, p.email, p.bio
  FROM r JOIN knows k ON k.src = r.id JOIN person p ON p.id = k.dst WHERE r.depth < 3
) SELECT DISTINCT name, email, bio FROM r;
-- after: recurse on keys; one join to person at the end
WITH RECURSIVE r(id, depth) AS (
  SELECT dst, 1 FROM knows WHERE src = 1
  UNION SELECT k.dst, r.depth + 1 FROM r JOIN knows k ON k.src = r.id WHERE r.depth < 3
) SELECT DISTINCT p.name, p.email, p.bio FROM (SELECT DISTINCT id FROM r) x JOIN person p ON p.id = x.id;
```

The second version also removes the per-iteration join to `person`.

#### When it is valid

- The payload is functionally dependent on the carried key (`person.id` is a key), so the final join produces exactly one payload per key and set-semantics dedup on keys matches dedup on full rows.
- The step does not need the payload. If it filters on a node property (`WHERE p.active`), the step may still join to fetch that column for filtering but need not carry it.
- The join back must not lose rows: the key must reference an existing row (a foreign key / node existence), or the original's inner join to `person` must be kept as the same inner join.
- Under bag semantics, carry the keys with their multiplicities and join afterwards; the counts are unchanged.

#### Pitfalls

- Deferring a filtering join can make the recursion explore nodes the original would have rejected early (e.g. `person` rows that do not exist or are filtered); keep filtering joins in the step and defer only non-filtering payload.
- With huge results returned in full, a late join is a second pass over many keys; it still wins when the recursion iterates more than once per row.
