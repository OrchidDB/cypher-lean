import CypherLean.StreamSql

open CypherLean.StreamSql
open CypherLean.StreamSql.Parser
open CypherLean.StreamSql.Transform
open CypherLean.StreamSql.Render

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def check (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    throw (IO.userError s!"FAIL [{name}]: {detail}")
  IO.println s!"PASS [{name}]"

private def checkConvert (name : String) (src dst : Dialect) (input : String)
    (mustContain : List String) (mustNotContain : List String := [])
    (deCfg : DeStreamConfig := { target := dst })
    (stCfg : StreamifyConfig := {})
    (reparseTarget : Bool := true) : IO Unit := do
  match convertSql src dst input deCfg stCfg with
  | .error e =>
    throw (IO.userError s!"FAIL [{name}]: convertSql error: {e}")
  | .ok out =>
    for s in mustContain do
      if !containsSubstr out s then
        throw (IO.userError s!"FAIL [{name}]: expected substring '{s}' not found in:\n{out}")
    for s in mustNotContain do
      if containsSubstr out s then
        throw (IO.userError s!"FAIL [{name}]: forbidden substring '{s}' found in:\n{out}")
    if reparseTarget then
      match parseStreamSql dst out with
      | .error e =>
        throw (IO.userError s!"FAIL [{name}]: rendered {dst.toString} SQL failed to re-parse: {e}\nSQL:\n{out}")
      | .ok _ => pure ()
    IO.println s!"PASS [{name}]"

def main : IO Unit := do
  -- 1. Flink TUMBLE Windowing TVF -> Spark SQL & PostgreSQL
  let tumbleSql := "
    SELECT window_start, window_end, user_id, SUM(amount) AS total_amt
    FROM TABLE(
      TUMBLE(TABLE orders, DESCRIPTOR(order_time), INTERVAL '5' MINUTE)
    )
    GROUP BY window_start, window_end, user_id;
  "
  checkConvert "flink-tumble-to-spark" .flink .spark tumbleSql
    ["window(__win_src.order_time, '5 minutes').start AS window_start",
     "window(__win_src.order_time, '5 minutes').end AS window_end",
     "INTERVAL 1 MILLISECOND AS window_time",
     "GROUP BY window_start, window_end, user_id"]
    ["TABLE(TUMBLE"]

  checkConvert "flink-tumble-to-postgres" .flink .postgres tumbleSql
    ["EXTRACT(EPOCH FROM __win_src.order_time)",
     "to_timestamp(",
     "INTERVAL '5 minutes'",
     "INTERVAL '1 millisecond'"]
    ["TABLE(TUMBLE"]

  -- 2. Flink HOP Windowing TVF (named => args) -> Spark SQL & PostgreSQL
  let hopSql := "
    SELECT window_start, window_end, COUNT(*) AS cnt
    FROM TABLE(
      HOP(DATA => TABLE clicks, TIMECOL => DESCRIPTOR(ts), SLIDE => INTERVAL '5' MINUTE, SIZE => INTERVAL '15' MINUTE)
    )
    GROUP BY window_start, window_end;
  "
  checkConvert "flink-hop-to-spark" .flink .spark hopSql
    ["LATERAL VIEW explode(sequence(0, 2)) __hop AS __i",
     "unix_timestamp(__win_src.ts)",
     "AS window_start", "AS window_end"]
    ["TABLE(HOP"]

  checkConvert "flink-hop-to-postgres" .flink .postgres hopSql
    ["CROSS JOIN LATERAL generate_series(0, 2) AS __hop(__i)",
     "EXTRACT(EPOCH FROM __win_src.ts)",
     "AS window_start", "AS window_end"]
    ["TABLE(HOP"]

  -- 3. Flink CUMULATE Windowing TVF -> Spark SQL & PostgreSQL
  let cumulateSql := "
    SELECT window_start, window_end, SUM(revenue) AS rev
    FROM TABLE(
      CUMULATE(TABLE sales, DESCRIPTOR(sale_ts), INTERVAL '1' HOUR, INTERVAL '1' DAY)
    )
    GROUP BY window_start, window_end;
  "
  checkConvert "flink-cumulate-to-spark" .flink .spark cumulateSql
    ["LATERAL VIEW explode(sequence(1, 24)) __cum AS __i",
     "WHERE __win_src.sale_ts <"]
    ["TABLE(CUMULATE"]

  checkConvert "flink-cumulate-to-postgres" .flink .postgres cumulateSql
    ["CROSS JOIN LATERAL generate_series(1, 24) AS __cum(__i)",
     "WHERE __win_src.sale_ts <"]
    ["TABLE(CUMULATE"]

  -- 4. Flink SESSION Windowing TVF -> Spark SQL & PostgreSQL
  let sessionSql := "
    SELECT window_start, window_end, user_id, COUNT(*) AS events
    FROM TABLE(
      SESSION(TABLE events, PARTITION BY (user_id), DESCRIPTOR(event_ts), INTERVAL '30' MINUTE)
    )
    GROUP BY window_start, window_end, user_id;
  "
  checkConvert "flink-session-to-spark" .flink .spark sessionSql
    ["LAG(__win_src.event_ts) OVER (PARTITION BY __win_src.user_id ORDER BY __win_src.event_ts ASC)",
     "SUM(CASE WHEN", "AS __sess_id",
     "MIN(event_ts) OVER (PARTITION BY user_id, __sess_id) AS window_start",
     "INTERVAL 30 MINUTES AS window_end"]
    ["TABLE(SESSION"]

  checkConvert "flink-session-to-postgres" .flink .postgres sessionSql
    ["LAG(__win_src.event_ts)", "AS __sess_id", "INTERVAL '30 minutes' AS window_end"]
    ["TABLE(SESSION"]

  -- 5. Legacy Flink group window (TUMBLE_START / TUMBLE_END / GROUP BY TUMBLE)
  let legacyWinSql := "
    SELECT
      TUMBLE_START(ts, INTERVAL '10' MINUTE) AS w_start,
      TUMBLE_END(ts, INTERVAL '10' MINUTE) AS w_end,
      TUMBLE_ROWTIME(ts, INTERVAL '10' MINUTE) AS w_rt,
      COUNT(*) AS cnt
    FROM raw_events
    GROUP BY TUMBLE(ts, INTERVAL '10' MINUTE);
  "
  checkConvert "flink-legacy-tumble-to-spark" .flink .spark legacyWinSql
    ["window(ts, '10 minutes').start AS w_start",
     "window(ts, '10 minutes').end AS w_end",
     "INTERVAL 1 MILLISECOND AS w_rt",
     "GROUP BY window(ts, '10 minutes').start"]
    ["TUMBLE_START", "TUMBLE_END", "TUMBLE_ROWTIME"]

  -- 6. Event-time Temporal Join (FOR SYSTEM_TIME AS OF) + DDL metadata extraction
  let temporalPipelineSql := "
    SET 'pipeline.name' = 'fx-enrichment';

    CREATE TABLE orders (
      order_id BIGINT,
      currency STRING,
      amount DECIMAL(12, 2),
      order_time TIMESTAMP(3),
      proc_time AS PROCTIME(),
      WATERMARK FOR order_time AS order_time - INTERVAL '5' SECOND
    ) WITH (
      'connector' = 'kafka',
      'topic' = 'orders',
      'format' = 'json'
    );

    CREATE TABLE rates (
      currency STRING,
      rate DOUBLE,
      update_time TIMESTAMP(3),
      WATERMARK FOR update_time AS update_time - INTERVAL '10' SECOND,
      PRIMARY KEY (currency) NOT ENFORCED
    ) WITH (
      'connector' = 'upsert-kafka',
      'topic' = 'rates'
    );

    CREATE TEMPORARY VIEW enriched_orders AS
    SELECT o.order_id, o.amount * r.rate AS usd_amount
    FROM orders AS o
    LEFT JOIN rates FOR SYSTEM_TIME AS OF o.order_time AS r
      ON o.currency = r.currency;
  "
  checkConvert "flink-temporal-pipeline-to-spark" .flink .spark temporalPipelineSql
    ["-- stripped streaming SET 'pipeline.name'",
     "USING parquet",
     "monotonically_increasing_id() AS __probe_row_id",
     "ROW_NUMBER() OVER (PARTITION BY o.__probe_row_id ORDER BY r.update_time DESC NULLS LAST) AS __asof_rn",
     "__asof_out.order_id",
     "r.update_time <= o.order_time",
     "__asof_rn = 1 OR __asof_rn IS NULL"]
    ["WATERMARK FOR", "PROCTIME()", "FOR SYSTEM_TIME AS OF", "'connector' = 'kafka'"]

  checkConvert "flink-temporal-pipeline-to-postgres" .flink .postgres temporalPipelineSql
    ["PRIMARY KEY (currency)",
     "ROW_NUMBER() OVER () AS __probe_row_id",
     "ROW_NUMBER() OVER (PARTITION BY o.__probe_row_id ORDER BY r.update_time DESC NULLS LAST) AS __asof_rn",
     "__asof_out.order_id",
     "r.update_time <= o.order_time"]
    ["NOT ENFORCED", "WATERMARK FOR", "FOR SYSTEM_TIME AS OF", "USING parquet"]

  -- 7. Processing-time lookup join -> regular batch JOIN
  let lookupJoinSql := "
    SELECT /*+ LOOKUP('table'='dim_users'), BROADCAST(u) */ o.id, u.name
    FROM orders AS o
    INNER JOIN dim_users FOR SYSTEM_TIME AS OF o.proc_time AS u
      ON o.user_id = u.id;
  "
  checkConvert "flink-proctime-lookup-to-spark" .flink .spark lookupJoinSql
    ["/*+ BROADCAST(u) */", "INNER JOIN dim_users AS u ON o.user_id = u.id"]
    ["FOR SYSTEM_TIME AS OF", "LOOKUP", "__asof_rn"]

  checkConvert "flink-proctime-lookup-to-postgres" .flink .postgres lookupJoinSql
    ["INNER JOIN dim_users AS u ON o.user_id = u.id"]
    ["FOR SYSTEM_TIME AS OF", "BROADCAST", "LOOKUP"]

  -- 8. Deduplication -> Spark QUALIFY mode
  let dedupSql := "
    SELECT id, status, updated_at
    FROM (
      SELECT id, status, updated_at,
             ROW_NUMBER() OVER (PARTITION BY id ORDER BY updated_at DESC) AS __rn
      FROM order_updates
    ) AS t
    WHERE __rn = 1;
  "
  checkConvert "flink-dedup-to-spark-qualify" .flink .spark dedupSql
    ["QUALIFY ROW_NUMBER() OVER (PARTITION BY id ORDER BY updated_at DESC) = 1"]
    ["__rn"]
    { target := .spark, dedupMode := .qualify }

  -- 9. MATCH_RECOGNIZE (fixed sequence PATTERN (A B) with WITHIN) -> Spark & Postgres
  let mrSeqSql := "
    SELECT *
    FROM ticker
    MATCH_RECOGNIZE (
      PARTITION BY symbol
      ORDER BY rowtime ASC
      MEASURES
        A.price AS start_price,
        B.price AS drop_price
      ONE ROW PER MATCH
      AFTER MATCH SKIP PAST LAST ROW
      PATTERN (A B)
      WITHIN INTERVAL '10' MINUTE
      DEFINE
        A AS A.price > 100,
        B AS B.price < A.price
    ) AS m;
  "
  checkConvert "flink-match-recognize-seq-to-spark" .flink .spark mrSeqSql
    ["LEAD(price, 1) OVER (PARTITION BY symbol ORDER BY rowtime ASC) AS drop_price",
     "INTERVAL 10 MINUTES",
     "WHERE __mr_match = TRUE"]
    ["MATCH_RECOGNIZE"]

  checkConvert "flink-match-recognize-seq-to-postgres" .flink .postgres mrSeqSql
    ["LEAD(price, 1) OVER (PARTITION BY symbol ORDER BY rowtime ASC) AS drop_price",
     "INTERVAL '10 minutes'",
     "WHERE __mr_match = TRUE"]
    ["MATCH_RECOGNIZE"]

  -- 10. MATCH_RECOGNIZE (quantified PATTERN (A B+)) -> Spark SQL
  let mrQuantSql := "
    SELECT *
    FROM ticker
    MATCH_RECOGNIZE (
      PARTITION BY symbol
      ORDER BY rowtime ASC
      MEASURES
        FIRST(A.price) AS open_price,
        LAST(B.price) AS close_price
      ONE ROW PER MATCH
      PATTERN (A B+)
      DEFINE
        A AS A.price > 50,
        B AS B.price >= 50
    ) AS m;
  "
  checkConvert "flink-match-recognize-quant-to-spark" .flink .spark mrQuantSql
    ["AS __mr_var", "AS __mr_chg", "AS __mr_grp",
     "MIN(price) AS open_price", "MAX(price) AS close_price"]
    ["MATCH_RECOGNIZE"]

  -- 11. UNNEST, LISTAGG, IFNULL, IF -> Spark & PostgreSQL
  let fnSql := "
    SELECT u.id, t.tag, LISTAGG(u.name, ',') AS names, IFNULL(u.nick, 'anon') AS nick, IF(u.active, 1, 0) AS flag
    FROM users AS u
    CROSS JOIN UNNEST(u.tags) AS t(tag)
    GROUP BY u.id, t.tag, u.nick, u.active;
  "
  checkConvert "flink-funcs-to-spark" .flink .spark fnSql
    ["LATERAL VIEW explode(u.tags) t AS tag",
     "concat_ws(',', collect_list(u.name)) AS names",
     "COALESCE(u.nick, 'anon') AS nick"]
    ["UNNEST", "LISTAGG", "IFNULL"]

  checkConvert "flink-funcs-to-postgres" .flink .postgres fnSql
    ["CROSS JOIN LATERAL unnest(u.tags) AS t(tag)",
     "STRING_AGG(u.name, ',') AS names",
     "COALESCE(u.nick, 'anon') AS nick",
     "CASE WHEN u.active THEN 1 ELSE 0 END AS flag"]
    ["LISTAGG", "IFNULL"]

  -- 12. Watermark cutoff injection
  let wmCutoffSql := "
    SELECT CURRENT_WATERMARK(ts) AS wm, COUNT(*) AS cnt
    FROM TABLE(TUMBLE(TABLE logs, DESCRIPTOR(ts), INTERVAL '1' HOUR))
    GROUP BY window_start, window_end;
  "
  checkConvert "flink-watermark-cutoff" .flink .spark wmCutoffSql
    ["CAST('2026-06-01 00:00:00' AS TIMESTAMP) AS wm",
     "WHERE __win_src.ts <= CAST('2026-06-01 00:00:00' AS TIMESTAMP)"]
    ["CURRENT_WATERMARK"]
    { target := .spark, watermarkCutoff? := some "2026-06-01 00:00:00" }

  -- 13. Spark SQL -> Flink SQL: QUALIFY lowering
  let sparkQualifySql := "
    SELECT user_id, event_ts, amount
    FROM purchases
    QUALIFY ROW_NUMBER() OVER (PARTITION BY user_id ORDER BY event_ts DESC) = 1;
  "
  checkConvert "spark-qualify-to-flink" .spark .flink sparkQualifySql
    ["ROW_NUMBER() OVER (PARTITION BY user_id ORDER BY event_ts DESC) AS __qualify_val",
     "WHERE __qualify_val = 1"]
    ["QUALIFY"]

  -- 14. Spark SQL -> Flink SQL: window(ts, '5 minutes') -> TABLE(TUMBLE(...))
  let sparkTumbleSql := "
    SELECT window(event_ts, '5 minutes').start AS ws, window(event_ts, '5 minutes').end AS we, COUNT(*) AS cnt
    FROM clicks
    GROUP BY window(event_ts, '5 minutes');
  "
  checkConvert "spark-window-to-flink-tumble" .spark .flink sparkTumbleSql
    ["TABLE(TUMBLE(TABLE clicks, DESCRIPTOR(event_ts), INTERVAL '5' MINUTE))",
     "window_start AS ws", "window_end AS we",
     "GROUP BY window_start, window_end"]
    ["window(event_ts"]

  -- 15. Spark SQL -> Flink SQL: window(ts, '10 minutes', '5 minutes') -> TABLE(HOP(...))
  let sparkHopSql := "
    SELECT window(event_ts, '10 minutes', '5 minutes').start AS ws, COUNT(*) AS cnt
    FROM clicks
    GROUP BY window(event_ts, '10 minutes', '5 minutes');
  "
  checkConvert "spark-window-to-flink-hop" .spark .flink sparkHopSql
    ["TABLE(HOP(TABLE clicks, DESCRIPTOR(event_ts), INTERVAL '5' MINUTE, INTERVAL '10' MINUTE))",
     "GROUP BY window_start, window_end"]
    ["window(event_ts"]

  -- 16. Spark SQL -> Flink SQL: LATERAL VIEW OUTER explode + DDL + functions + watermark injection
  let sparkDdlSql := "
    CREATE OR REPLACE TABLE raw_events (
      id BIGINT,
      event_ts TIMESTAMP,
      payload BINARY,
      meta STRUCT<k: STRING, v: INT>,
      tags ARRAY<STRING>
    ) USING parquet;

    SELECT id, tag, concat_ws(',', collect_list(NVL(tag, 'none'))) AS all_tags
    FROM raw_events
    LATERAL VIEW OUTER explode(tags) t AS tag
    WHERE tag RLIKE '^[a-z]+$'
    GROUP BY id, tag;
  "
  checkConvert "spark-ddl-and-explode-to-flink" .spark .flink sparkDdlSql
    ["payload BYTES",
     "meta ROW<k STRING, v INT>",
     "WATERMARK FOR event_ts AS event_ts - INTERVAL '5' SECOND",
     "'connector' = 'filesystem'",
     "'format' = 'parquet'",
     "LEFT JOIN UNNEST(tags) AS t(tag) ON TRUE",
     "LISTAGG(COALESCE(tag, 'none'), ',') AS all_tags",
     "REGEXP(tag, '^[a-z]+$')"]
    ["USING parquet", "LATERAL VIEW", "RLIKE", "NVL"]
    {}
    { watermarks := [("raw_events", "event_ts", { amount := 5, unit := .second })] }

  -- 17. Round-trip: Flink -> Spark -> Flink
  let rtSql := "
    SELECT window_start, window_end, COUNT(*) AS cnt
    FROM TABLE(TUMBLE(TABLE orders, DESCRIPTOR(order_time), INTERVAL '5' MINUTE))
    GROUP BY window_start, window_end;
  "
  match deStreamFlinkToSpark rtSql with
  | .error e => throw (IO.userError s!"FAIL [roundtrip-1]: {e}")
  | .ok sparkOut =>
    match convertSparkToFlink sparkOut with
    | .error e => throw (IO.userError s!"FAIL [roundtrip-2]: {e}")
    | .ok flinkOut =>
      match parseFlinkSql flinkOut with
      | .error e => throw (IO.userError s!"FAIL [roundtrip-3]: {e}\n{flinkOut}")
      | .ok _ => check "roundtrip-flink-spark-flink" true

  -- 18. Flink -> Spark Structured Streaming (stream-preserving, NOT de-event-streamed!)
  let sssPipelineSql := "
    CREATE TABLE orders (
      order_id BIGINT,
      user_id BIGINT,
      amount BIGINT,
      order_time TIMESTAMP(3),
      WATERMARK FOR order_time AS order_time - INTERVAL '5' SECOND
    ) WITH (
      'connector' = 'kafka',
      'topic' = 'orders',
      'properties.bootstrap.servers' = 'kafka:9092'
    );

    SELECT window_start, window_end, user_id, SUM(amount) AS total_amt
    FROM TABLE(TUMBLE(TABLE orders, DESCRIPTOR(order_time), INTERVAL '5' MINUTE))
    GROUP BY window_start, window_end, user_id;

    SELECT window_start, window_end, COUNT(*) AS cnt
    FROM TABLE(HOP(TABLE orders, DESCRIPTOR(order_time), INTERVAL '5' MINUTE, INTERVAL '15' MINUTE))
    GROUP BY window_start, window_end;

    SELECT user_id, window_start, window_end, COUNT(*) AS events
    FROM TABLE(SESSION(TABLE orders PARTITION BY (user_id), DESCRIPTOR(order_time), INTERVAL '30' MINUTE))
    GROUP BY user_id, window_start, window_end;
  "
  checkConvert "flink-to-spark-streaming-preserving" .flink .sparkStreaming sssPipelineSql
    ["WATERMARK order_time DELAY OF INTERVAL 5 SECONDS",
     "USING kafka",
     "'subscribe' = 'orders'",
     "'kafka.bootstrap.servers' = 'kafka:9092'",
     "GROUP BY window(order_time, '5 minutes'), user_id",
     "GROUP BY window(order_time, '15 minutes', '5 minutes')",
     "GROUP BY session_window(order_time, '30 minutes'), user_id"]
    ["explode(sequence", "LAG(", "USING parquet"]

  -- 19. Spark Structured Streaming -> Flink SQL (WATERMARK DELAY OF + session_window)
  let sssToFlinkSql := "
    CREATE TABLE clicks (
      user_id BIGINT,
      click_ts TIMESTAMP,
      WATERMARK click_ts DELAY OF INTERVAL 10 SECONDS
    ) USING kafka;

    SELECT user_id, session_window(click_ts, '30 minutes').start AS ws, session_window(click_ts, '30 minutes').end AS we, COUNT(*) AS cnt
    FROM clicks
    GROUP BY user_id, session_window(click_ts, '30 minutes');
  "
  checkConvert "spark-streaming-to-flink" .sparkStreaming .flink sssToFlinkSql
    ["WATERMARK FOR click_ts AS click_ts - INTERVAL '10' SECOND",
     "TABLE(SESSION(TABLE clicks, DESCRIPTOR(click_ts), INTERVAL '30' MINUTE))",
     "GROUP BY user_id, window_start, window_end"]
    ["session_window(", "DELAY OF"]

  IO.println "\nAll StreamSql tests passed!"
