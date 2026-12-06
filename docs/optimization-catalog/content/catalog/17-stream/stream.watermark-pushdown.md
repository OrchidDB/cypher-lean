---
id: "stream.watermark-pushdown"
title: "Watermark push-down into sources"
---

A watermark declared on a table (`WATERMARK FOR ts AS ts - INTERVAL '5' SECOND`) can be generated in a separate operator after the source, or pushed into the source. After the source, each parallel task sees records already interleaved from several input partitions (e.g. Kafka partitions) and can only track a single maximum timestamp: one fast partition advances the watermark and makes records of slower partitions late, which are then dropped by windows and interval joins. Pushed into the source, the watermark is computed **per partition** and the task emits the minimum across its partitions, so per-partition order is respected and lateness is much lower. Push-down also lets the source mark idle partitions (`table.exec.source.idle-timeout`) so an empty partition does not stall the watermark indefinitely.

Related planner work is propagating the **time attribute** itself: projections, filters, and certain joins preserve a column's rowtime property so downstream window and interval operators remain applicable; operators that may reorder or update rows (regular joins, non-windowed aggregates) turn it into a plain timestamp.

#### Example
```sql
CREATE TABLE clicks (user_id BIGINT, url STRING, ts TIMESTAMP(3),
  WATERMARK FOR ts AS ts - INTERVAL '5' SECOND)
WITH ('connector' = 'kafka', ...);
-- before: Source(clicks) -> Calc -> WatermarkAssigner(ts - 5s)  (one watermark per task)
-- after:  Source(clicks, watermark=[ts - 5s] per partition) -> Calc
SELECT window_start, COUNT(*) FROM TABLE(TUMBLE(TABLE clicks, DESCRIPTOR(ts), INTERVAL '1' MINUTE))
GROUP BY window_start, window_end;
```

**State/changelog:** unchanged. **Emit behaviour:** fewer late drops and more predictable firing of windows.

#### When it is valid
- The source must support watermark push-down; the watermark expression must be computable on source columns (computed columns referenced by the watermark are pushed along with it).
- Filters or projections between the declaration and the source are pushed too, or the watermark assigner must stay above them if they change the time column.

#### Pitfalls
Too small a delay still drops genuinely out-of-order data; idleness detection can let a recovered partition's data be late. Pushing a filter below the watermark can change which records advance it.
