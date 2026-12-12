---
id: "phys.spool-deadlock-guard"
title: "Deadlock-safe stage spooling for common sub-plans"
---

Queries with CTEs, self-joins, or repeated subqueries often contain identical multi-stage sub-plans. Sharing a single producer stage across multiple consumer stages (a DAG exchange or spool) avoids recomputing the shared scan, filter, or join. However, in a pipelined execution engine with bounded buffers, fanning one producer out to two consumers that reconverge at a blocking operator—such as a hash join that must consume its entire build side before reading a single row from its probe side—can deadlock: the producer blocks waiting for the probe consumer to drain its buffer, while the probe consumer waits for the build side to finish.

Deadlock-safe stage spooling detects equivalent sub-plans, shares the producer across consumers, and runs a static deadlock analysis over the resulting stage DAG before enabling pipelined fan-out. Whenever a consumer path reaches a blocking operator that can stall a sibling branch of the same producer, the planner either inserts a materializing spool (memory/disk buffer) on the affected edge or declines to share the sub-plan and duplicates it instead.

#### Example

```text
-- unsafe pipelined DAG: HashJoin blocks probe until build finishes,
-- stalling SharedStage's bounded output buffer -> deadlock
           HashJoin (build=left, probe=right)
          /          \
   Filter(a)        Filter(b)
          \          /
        SharedStage(Scan(orders))

-- after deadlock guard: materialize spool on probe (or build) edge
           HashJoin (build=left, probe=right)
          /          \
   Filter(a)       Spool(disk/mem)
          \          /
        SharedStage(Scan(orders))
```

#### When it is valid

- The shared sub-plans are semantically identical (same inputs, predicates, projections, and deterministic expressions) so one execution produces valid rows for every consumer.
- Static cycle/blocking analysis models every operator that can pause reading one input while waiting on another (hash join probe vs. build, merge join, union-all with sequential drain, sort).
- Any producer edge feeding both sides of a blocking reconvergence point must be decoupled by an unbounded (spillable) spool buffer, or the sub-plan must be unshared (duplicated).
