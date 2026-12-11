---
id: "mat.optimized-plan-forcing"
title: "Optimized Plan Forcing (Compilation Replay Script)"
---

Persists a compact optimization replay script alongside a forced execution plan in a plan store so that subsequent compilations can skip full cost-based search-space exploration and reproduce the exact forced plan directly. Traditional plan forcing still runs the full optimizer (pruning search branches that do not match the forced plan shape), which can still burn substantial compilation CPU on complex multi-join queries.

Replaying the recorded sequence of algebraic transformations and physical operator choices cuts compilation time dramatically while guaranteeing deterministic plan reproduction. If schema changes, dropped indexes, or engine upgrades invalidate any step in the replay script, the compiler falls back safely to standard plan forcing or full optimization.

#### Example

```sql
-- complex 12-table analytical query with a forced plan in the plan store
SELECT ... FROM t1 JOIN t2 ON ... JOIN t12 ON ... WHERE ...;

-- before (traditional plan forcing):
--   Compile -> full rule exploration constrained by forced plan guide (e.g. 450 ms CPU)
-- after (optimized plan forcing):
--   Compile -> execute stored optimization replay script (e.g. 15 ms CPU) -> exact forced plan
```

#### When it is valid

- A valid forced plan and its corresponding replay script must exist in the plan store, and all referenced schema objects (tables, indexes, constraints, statistics) must remain compatible.
- Session settings and query semantics that affect correctness (such as ANSI null behavior or collation) must match the environment captured when the script was generated.
- Any mismatch or replay failure must transparently fall back to full compilation rather than producing an invalid plan.
