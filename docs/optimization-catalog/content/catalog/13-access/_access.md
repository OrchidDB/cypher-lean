---
id: "_access"
title: "Access paths & storage pruning"
---

Access-path optimizations decide how rows leave storage: a full scan, an index seek or range scan, an index-only scan that never touches the base table, a combination of several indexes through bitmaps, or a scan that skips whole partitions, files, row groups or blocks because metadata proves they cannot match. They sit at the leaves of the plan, so every row they avoid reading is a row no operator above them has to filter, join, sort or ship.

The members split into two families. *Index-based* paths (index scan, index-only, bitmap, skip scan, index condition pushdown) trade random I/O for selectivity and are chosen by cost, using cardinality estimates and correlation between index order and heap order. *Pruning-based* paths (partition pruning, zone maps, sampling) use coarse metadata or deliberate approximation to discard data in bulk; they matter most in columnar and lakehouse storage, where there are no secondary indexes. Most logical rewrites elsewhere in this catalog (predicate pushdown, transitive predicates, join-induced filters) exist partly to hand these leaves a sargable predicate.
