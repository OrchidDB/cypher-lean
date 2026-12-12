---
id: "col.blockloader-expr-pushdown"
title: "Expression Pushdown into Columnar Block Loader"
---

Columnar engines normally decode raw column blocks (such as variable-length UTF-8 strings or binary blobs from doc-values or dictionary pages) into intermediate value vectors before an upstream projection or filter evaluates a unary expression like `LENGTH(msg)` or `BIT_LENGTH(payload)`. Materializing the full byte buffers only to compute a tiny scalar summary wastes allocation, memcpy, and cache bandwidth.

Pushing simple unary or scalar expressions directly into the columnar block loader evaluates the expression while reading the encoded column metadata or compressed representation. For instance, `LENGTH(s)` can be computed directly from the string offset array or UTF-8 byte lengths without copying string payloads, and dictionary-encoded columns can evaluate the expression once per dictionary entry instead of once per row.

#### Example

```sql
-- logs(id BIGINT, message STRING)
SELECT AVG(LENGTH(message)) FROM logs;
```

```text
-- before: decode full message strings into block vector, then compute LENGTH
BlockLoader(message -> BytesBlock) -> Eval(LENGTH(message) -> IntBlock) -> Avg

-- after: compute LENGTH directly from encoded string offsets/dictionary during load
BlockLoader(LENGTH(message) -> IntBlock) -> Avg
```

#### When it is valid

- The pushed expression is pure, deterministic, and depends only on the single column being loaded (plus optional constants), and the raw column itself is not needed elsewhere in the plan (or its reuse is accounted for).
- The loader's fast path preserves exact semantics: e.g., `LENGTH` on UTF-8 strings must count Unicode code points rather than raw byte lengths unless the column is known ASCII-only, and `NULL` / missing values must propagate as `NULL`.
- Multi-valued or array columns must either be excluded from the pushdown or follow the engine's exact multi-value evaluation semantics.
