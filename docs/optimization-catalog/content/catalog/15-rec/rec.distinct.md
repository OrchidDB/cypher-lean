---
id: "rec.distinct"
title: "Deduplicating recursion for distinct consumers"
---

When the consumer of a recursive CTE is duplicate-insensitive — `SELECT DISTINCT`, `IN`/`EXISTS`, a semi-join, `GROUP BY` with only `MIN`/`MAX`/`COUNT(DISTINCT)` — the recursion itself can use set semantics: `UNION ALL` becomes `UNION`, or a deduplication is inserted into the recursive step. Each row is then expanded once instead of once per derivation. On graphs with many alternative paths (diamonds in a hierarchy, dense social graphs) this changes the work from proportional to the number of paths to proportional to the number of distinct rows, and it makes recursion over cyclic data terminate.

This is the SQL-level counterpart of `rec.reach`, which is about Cypher path enumeration; here the recursive rows are already what the consumer sees, and the question is only multiplicity.

#### Example

```sql
-- parts(assembly, component): a DAG with heavy sharing of subcomponents
-- before: every path through the DAG is a row
SELECT DISTINCT part FROM (
  WITH RECURSIVE sub(part) AS (
    SELECT component FROM parts WHERE assembly = 'bike'
    UNION ALL
    SELECT p.component FROM sub JOIN parts p ON p.assembly = sub.part
  ) SELECT part FROM sub) s;
-- after: UNION in the recursion; the outer DISTINCT becomes redundant
WITH RECURSIVE sub(part) AS (
  SELECT component FROM parts WHERE assembly = 'bike'
  UNION
  SELECT p.component FROM sub JOIN parts p ON p.assembly = sub.part
) SELECT part FROM sub;
```

#### When it is valid

- The consumer is duplicate-insensitive on exactly the columns the CTE produces. If the CTE also carries columns the consumer ignores (depth, path, quantities), project them away first; otherwise `UNION` deduplicates on the wrong key and gains nothing — and with a growing path column, still never terminates.
- The step is deterministic and depends only on the working row; then a deduplicated row derives the same set of successors as its duplicates did.
- Changing `UNION ALL` to `UNION` can make a non-terminating query terminate. That is a strict improvement (the original had no result), but the plan should not rely on the rewrite to bound a query the user expects to fail.

#### Pitfalls

- `SUM`/`COUNT(*)` consumers are bag-sensitive: a bill of materials that multiplies quantities along paths needs every path.
- Deduplication only within an iteration (not against the accumulated result) does not provide set semantics and does not guarantee termination.
