---
id: "stream.subplan-reuse"
title: "Sub-plan reuse across sinks"
---

A streaming job often writes several results derived from the same input: a cleaned stream to a lake, an aggregate to a dashboard table, alerts to a topic. Submitted as separate INSERT statements, each is its own job that reads the source again, re-parses and re-filters, and possibly duplicates stateful operators. Planned together as one **statement set**, the optimizer sees a DAG with several sinks and merges identical sub-plans by digest: one source scan, one shared filter or join, fan-out to the sinks. Source reuse also matters for correctness of consumption: one consumer group and one set of offsets per source.

#### Example
```sql
SET 'table.optimizer.reuse-sub-plan-enabled' = 'true';
SET 'table.optimizer.reuse-source-enabled'   = 'true';
EXECUTE STATEMENT SET BEGIN
  INSERT INTO clean_clicks SELECT * FROM clicks WHERE user_id IS NOT NULL;
  INSERT INTO clicks_per_min
    SELECT window_start, COUNT(*) FROM TABLE(TUMBLE(TABLE clicks, DESCRIPTOR(ts), INTERVAL '1' MINUTE))
    WHERE user_id IS NOT NULL GROUP BY window_start, window_end;
END;
-- after: Source(clicks) -> Calc(user_id IS NOT NULL) -+-> Sink(clean_clicks)
--                                                     +-> WindowAgg -> Sink(clicks_per_min)
```

**State:** shared stateful operators are stored once. **Changelog/latency:** unchanged per sink, but sinks are now coupled: backpressure from one slows all.

#### When it is valid
- Reused sub-plans must be identical, including deterministic expressions; a non-deterministic function evaluated once and fanned out gives different (but usually more consistent) results than evaluating it per branch.
- If one branch needs a pushed-down projection or filter in the source and another does not, the source can be reused only with the union of required columns and the disjunction of filters, or not at all.

#### Pitfalls
Optimizations pushed into a shared source per branch can make the digests differ and silently prevent reuse; planners usually reuse first and push down only common parts. One failing sink restarts the whole job.
