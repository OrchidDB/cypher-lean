---
id: "phys.join-miss-unwind"
title: "TreeTracker-style join loop unwinding & auto-index pruning"
---

In a multi-way nested-loop inner join `A ⋈ B ⋈ C` where `C` joins directly on a key from `A` (independent of `B`), a miss in `C` normally backtracks only one level to `B`, repeating the exact same failing lookup against `C` for every remaining row of `B`. **Join loop unwinding** (inspired by TreeTracker / Yannakakis-style backjumping) jumps directly back to the innermost outer loop `A` that produced the failing join key, skipping all remaining iterations of intermediate loops `B`. When `A` is scanned through a single-parent ephemeral/automatic index, the dead key can also be pruned from that index so subsequent iterations never revisit it; this is only sound for inner/semi equality joins where no intermediate loop can alter the failing predicate.

#### Example

```sql
-- 3-way join where c.a_id depends only on a, not on intermediate table b
SELECT a.id, b.val, c.info
FROM a
JOIN b ON b.group_id = a.group_id
JOIN c ON c.a_id = a.id;

-- before: when c has no match for a.id, loop still scans all remaining b rows for a.group_id
-- Loop(a) -> Loop(b) -> Lookup(c by a.id) [miss repeats for every b row]

-- after: miss in Lookup(c by a.id) unwinds directly to next row of Loop(a)
-- Loop(a) -> Loop(b) -> Lookup(c by a.id) [on miss: jump to Loop(a), prune a.id from auto-index]
```

#### When it is valid

- Every loop skipped between the failing lookup and the target outer loop is an `INNER JOIN` (not `LEFT`/`FULL OUTER`, which must still emit null-extended rows on a miss).
- The failing join predicate depends solely on columns from loops at or outside the jump target, with no dependency on any skipped intermediate loop and no volatile expressions.
- Pruning a dead key from an automatic index is valid only when that index is private to the query and has a single parent join condition that failed (so the key cannot match later via another path).
