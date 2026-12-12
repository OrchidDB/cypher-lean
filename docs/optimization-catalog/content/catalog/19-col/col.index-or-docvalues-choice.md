---
id: "col.index-or-docvalues-choice"
title: "Adaptive Per-Segment Index vs. Doc-Values Filter Execution"
---

When a column has both a search index (BKD tree or inverted index) and columnar doc-values, choosing the best evaluation strategy for a predicate depends on how the predicate is used within a specific segment. If the predicate leads the query (or is the most selective clause in a conjunction), traversing the BKD or inverted index avoids scanning non-matching rows. If instead a sibling predicate in an `AND` is far more selective (matching only a handful of rows in that segment), building a full bitset from the index is wasteful compared to advancing the selective sibling and checking the remaining predicate per candidate row via doc-values.

Adaptive per-segment index-vs-doc-values execution defers this choice until segment-level scorer construction, after estimating the lead cost of each conjunct in that segment. When the predicate is chosen to lead, it runs via the index; when driven by a cheaper sibling, it switches to two-phase verification over columnar doc-values.

#### Example

```sql
-- orders(customer_id BIGINT [inverted], created_at TIMESTAMP [BKD + doc_values])
SELECT id FROM orders
WHERE customer_id = 42
  AND created_at >= TIMESTAMP '2026-01-01';
```

```text
-- Segment A: customer_id=42 matches 15 rows; created_at matches 90% of segment
Lead(inverted: customer_id=42) -> TwoPhaseVerify(doc_values: created_at >= 2026-01-01)

-- Segment B: created_at matches 8 rows (old archive segment); customer_id=42 matches 50,000 rows
Lead(BKD: created_at >= 2026-01-01) -> TwoPhaseVerify(doc_values: customer_id = 42)
```

#### When it is valid

- Both the index representation and the columnar doc-values representation encode the exact same values and comparison semantics (type, precision, collation, and multi-valued field handling) for the column.
- The two-phase verifier is purely a filter over candidate row IDs produced by a sound approximation iterator; it never introduces false positives or drops matching rows.
- Deleted/invisible documents and `NULL` / missing values are handled consistently across both paths.
