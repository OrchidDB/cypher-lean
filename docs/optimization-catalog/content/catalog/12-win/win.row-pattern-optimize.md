---
id: "win.row-pattern-optimize"
title: "SQL:2016 MATCH_RECOGNIZE row-pattern optimization"
---

Row-pattern recognition (`MATCH_RECOGNIZE`) compiles regular expressions over ordered input rows into a nondeterministic finite automaton (NFA) that tracks partial match states per partition. Optimizing the pattern expression—flattening nested sequences and alternations, simplifying redundant quantifiers (`(A+)+` → `A+`), pruning unreachable labels, merging compatible pattern-recognition nodes, and pushing unused-column projections out of the operator—shrinks the NFA state space and reduces per-row backtracking and memory overhead. Pushing projections and predicates across `MATCH_RECOGNIZE` is restricted to partition keys and unreferenced payload columns so match boundaries and `DEFINE` conditions remain intact.

#### Example

```sql
-- before: nested quantifiers, redundant grouping, and unused columns carried through NFA
SELECT r.acct_id, r.match_amt
FROM (
  SELECT * FROM txns
  MATCH_RECOGNIZE (
    PARTITION BY acct_id ORDER BY ts
    MEASURES LAST(up.amount) AS match_amt
    PATTERN ( (a) ( (up+)+ ) )
    DEFINE up AS up.amount > PREV(up.amount)
  )
) r;

-- after: pruned input columns (only acct_id, ts, amount) and flattened pattern (a up+)
SELECT acct_id, match_amt
FROM (SELECT acct_id, ts, amount FROM txns)
MATCH_RECOGNIZE (
  PARTITION BY acct_id ORDER BY ts
  MEASURES LAST(up.amount) AS match_amt
  PATTERN (a up+)
  DEFINE up AS up.amount > PREV(up.amount)
);
```

#### When it is valid

- Pattern rewrites must preserve SQL:2016 leftmost-longest / greedy vs. reluctant (`+?`, `*?`) matching semantics and match-variable binding order (`FIRST`, `LAST`, `PREV`).
- Column pruning may drop columns not referenced in `PARTITION BY`, `ORDER BY`, `MEASURES`, `DEFINE`, or `ALL ROWS PER MATCH` output.
- Merging two pattern-recognition nodes requires identical `PARTITION BY`, `ORDER BY`, and row-skipping semantics without interdependent `DEFINE` references.
