---
id: "col.packed-template-dict"
title: "Per-position bit-packed template string dictionary with layout-level pattern pruning"
---

Structured identifiers—such as UUIDs, hex hashes, trace IDs, ULIDs, and base32 keys—appear pervasively in logs and telemetry. Storing them in a plain string dictionary wastes space on repeated separators and oversized ASCII bytes (8 bits per character for a 4-bit hex digit), and evaluating a prefix, regex, or equality filter still requires scanning and decoding dictionary entries.

A per-position bit-packed template dictionary analyzes a block's distinct strings to extract a fixed-length **template** of constant characters (e.g., `'-'` at UUID positions 8, 13, 18, 23) and a per-position **symbol alphabet** with minimal bit-width (e.g., 4 bits for hex digits, 5 bits for base32, 0 bits for constants). Each dictionary entry is stored as a tightly bit-packed integer vector. Beyond compression, the template and per-position alphabets act as a **layout-level summary**: before decoding a single dictionary entry, a pattern or equality filter checks whether its required length, constant characters, and per-position character classes are compatible with the layout—immediately pruning the entire block/dictionary when any position is impossible.

#### Example

```sql
-- traces(trace_id STRING [packed template dict], duration_ms DOUBLE)
-- Block A template: "req-[0-9a-f]{8}"  (length=12, pos 0..3="req-", pos 4..11 in [0-9a-f], 4 bits/pos)
SELECT duration_ms FROM traces
WHERE trace_id = 'err-9f3a01b2' OR trace_id LIKE 'req-zzzz%';
```

```text
-- before: decode dictionary strings in Block A and compare each entry
DecodeDict(Block A) -> Filter(trace_id = 'err-9f3a01b2' OR trace_id LIKE 'req-zzzz%')

-- after: check layout metadata before decoding any dictionary entry
CheckLayout('err-9f3a01b2'):  pos 0 'e' != constant 'r'   -> impossible (prune)
CheckLayout('req-zzzz%'):     pos 4 'z' not in [0-9a-f]   -> impossible (prune)
=> Skip entire Block A with 0 dictionary entries decoded
```

#### When it is valid

- Every non-null string in the encoded dictionary conforms strictly to the recorded length, constant template positions, and per-position symbol alphabets (blocks with heterogeneous or variable-length strings fall back to a general string dictionary).
- Layout-level pruning is **sound** (zero false negatives): a dictionary is skipped only when the filter mathematically cannot match *any* string expressible by the template and per-position alphabets (respecting exact case-sensitivity and collation rules).
- When a filter *is* layout-compatible, matching entries are still verified against the packed dictionary (often by bit-packing the search constant and comparing packed words directly without materializing ASCII strings).
