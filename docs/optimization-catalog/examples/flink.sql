SET 'execution.runtime-mode' = 'streaming';
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '1 s';
SET 'table.exec.mini-batch.size' = '1000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';

CREATE TEMPORARY TABLE clicks (
  user_id BIGINT,
  region AS MOD(user_id, 10)
) WITH ('connector' = 'datagen', 'rows-per-second' = '20');

EXPLAIN PLAN FOR
SELECT region, COUNT(*) AS clicks FROM clicks GROUP BY region;
