---
id: "col.adaptive-scan-ramp"
title: "Adaptive exponential & hit-rate block scan ramping"
---

Bounded or early-terminating queries (`LIMIT k`, `EXISTS`, or head-of-stream previews) present a classic prefetching trade-off in columnar storage. Issuing a large parallel batch of block reads upfront wastes I/O and decompression bandwidth when the first block already contains enough matching rows, whereas reading strictly one block at a time starves I/O concurrency and stalls on selective filters that require scanning thousands of blocks.

Adaptive scan ramping resolves this by starting a bounded scan with a single block (batch size 1) and dynamically adjusting subsequent batch sizes based on observed progress. When rows pass the filter at a high rate, the batch size stays proportional to the remaining `LIMIT` divided by the measured row hit rate (`kept / scanned`), avoiding overshoot. When matches are scarce or zero, the batch size ramps up exponentially (1, 2, 4, 8, ... up to a cap) to saturate parallel storage throughput until the remaining row budget is met.

#### Example

```sql
SELECT event_id, message
FROM logs
WHERE level = 'ERROR' AND service = 'billing'
LIMIT 100;
```

```text
-- before: prefetch fixed batch of 64 blocks -> wastes 63 blocks if block 0 yields 100 rows

-- after (adaptive ramp):
--   step 1: read 1 block  -> 40 rows kept (hit rate = 40/block) -> need ~2 more blocks
--   step 2: read 2 blocks -> 60+ rows kept -> LIMIT 100 satisfied, stop (3 blocks read)
--   (if step 1 kept 0 rows -> ramp batch size: 1, 2, 4, 8, 16, ... up to max concurrency)
```

#### When it is valid

- The operator has a known upper bound on required output rows (`LIMIT`, `FETCH FIRST`, semi-join existence check) and does not require consuming the full input (e.g. no unpushed `ORDER BY` or full-table aggregation above the scan).
- When `ORDER BY ... LIMIT` is present, ramping is valid only if the blocks are already scanned in the required sort order (such as reverse-chronological storage order for `ORDER BY ts DESC LIMIT k`).
- Output order does not depend on fixed batch boundaries (or blocks are emitted in deterministic block order after parallel prefetch).
