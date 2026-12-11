---
id: "proj.scan-cast-fn-pushdown"
title: "Scan-level type-cast & scalar-function pushdown"
---

Pushes top-level type casts (`CAST(col AS T)`) and single-column scalar functions (`fn(col)`) directly into table scans and columnar file readers when no other operator needs the raw, untransformed column. Evaluating the transformation inside the reader avoids materializing wide raw values (such as long strings or nested types) into intermediate vectors only to immediately discard them in a parent projection.

For dictionary-encoded or compressed columnar formats, pushing casts and scalar functions into the scan also enables evaluating the function once per distinct dictionary entry rather than once per row. The trade-off is tighter coupling between the logical projection layer and scan implementations, which must support only functions with well-defined null and error behavior.

#### Example

```sql
-- before: scan materializes full string column, then parent projection computes length
--   PROJECTION(strlen(msg))
--     └── TABLE_SCAN(events, cols=[msg])
SELECT strlen(msg) FROM events;

-- after: reader evaluates strlen(msg) directly while decoding column chunks
--   TABLE_SCAN(events, cols=[msg], pushed_fn=strlen(msg))
```

#### When it is valid

- The target column must be referenced exclusively through the same single cast or single-column scalar function; any conflicting raw reference disables pushdown for that column.
- The cast or function must be deterministic, side-effect-free, and supported by the underlying scan/file reader.
- Error semantics (such as overflow or invalid cast handling) must match evaluating the expression in a separate projection after any scan-level filters.
