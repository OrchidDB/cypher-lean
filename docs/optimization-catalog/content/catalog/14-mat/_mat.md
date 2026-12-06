---
id: "_mat"
title: "Materialization, reuse & caching"
---

These optimizations avoid recomputing work by storing it: inside one query (evaluating a shared sub-plan once), across queries (result caches, prepared-plan caches), or ahead of time (materialized views and summary tables that the optimizer substitutes into user queries). The common question is always *equivalence plus freshness*: the stored artifact must be provably equal to what the query would compute — by query containment for view matching, by exact fingerprint and invalidation for caches — and it must be current enough under the query's isolation and consistency rules.

Partial materialization extends the idea across engines: part of a plan is maintained continuously by a streaming or incremental engine, and the remaining residual query runs on demand over what it produced. It turns the choice of what to materialize into a plan-splitting problem, with the same containment reasoning as view matching plus the freshness semantics of a changelog.
