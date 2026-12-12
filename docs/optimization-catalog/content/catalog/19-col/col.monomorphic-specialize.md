---
id: "col.monomorphic-specialize"
title: "Runtime monomorphic bytecode specialization"
---

In a managed-runtime columnar engine, hot inner scan and aggregation loops typically invoke virtual interfaces for column selectors, value matchers, and aggregators. When a single engine process executes many queries with different column encodings (dictionary-encoded, RLE, bit-packed, flat numeric) and aggregator types, those call sites become megamorphic, preventing the JIT compiler from devirtualizing and inlining them.

Runtime monomorphic bytecode specialization dynamically generates a small, dedicated class for each distinct combination of concrete selector, matcher, and aggregator classes observed in a query loop. Because every call site inside the generated class now sees only a single concrete receiver type, the JIT devirtualizes, inlines, and unrolls the inner loop, eliminating per-row virtual dispatch overhead and enabling scalar replacement of intermediate objects.

#### Example

```text
-- before: megamorphic inner loop across diverse column/aggregator shapes
GenericScanLoop.run(ColumnSelector sel, BufferAggregator agg):
  for row in offset:
    val = sel.getDouble()          // megamorphic virtual call (4+ concrete impls)
    agg.aggregate(buf, pos, val)   // megamorphic virtual call

-- after: dynamically generated specialized class per (sel_class, agg_class)
SpecializedLoop$17.run(FlatDoubleSelector sel, DoubleSumAggregator agg):
  for row in offset:
    val = sel.getDouble()          // monomorphic -> JIT inlines direct array load
    agg.aggregate(buf, pos, val)   // monomorphic -> JIT inlines fused add
```

#### When it is valid

- The concrete runtime types of the selector, filter, and aggregator components remain fixed for the lifetime of the loop invocation (or segment scan).
- Generated classes are keyed by the tuple of concrete component classes and cached with bounded eviction (or weak classloader references) so dynamic class generation does not leak metaspace memory.
- Fallback to the generic loop remains available if specialization fails or the shape cache is full, preserving identical results.
