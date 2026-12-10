import CypherLean.UnifiedIR
import CypherLean.Frontend
import CypherLean.Sql.PgLower
import CypherLean.Cypher.Parser

open CypherLean
open CypherLean.Unified

/-- Shared unified `Mapping` carrying BOTH graph topology (Person, Account, Transaction,
KNOWS, MADE_TX) AND streaming metadata (`appendStream` with `WATERMARK`, `versionedTable`
with `PRIMARY KEY`) in one single catalog! -/
private def unifiedMapping : Mapping :=
  { tables := [
      { name := "persons"
        columns := [
          { name := "id", type := .int64, nullable := false },
          { name := "name", type := .text, nullable := false },
          { name := "country", type := .text, nullable := false },
          { name := "updated_at", type := .timestamp, nullable := false }
        ]
        stream := some {
          kind := .versionedTable
          primaryKey := ["id"]
          watermark := some { column := "updated_at", outOfOrdernessMs := 5000 }
          mutableColumns := some ["country", "updated_at"]
          hardDeletes := false
        }
      },
      { name := "knows"
        columns := [
          { name := "src_id", type := .int64, nullable := false },
          { name := "dst_id", type := .int64, nullable := false },
          { name := "eid", type := .int64, nullable := false },
          { name := "since", type := .int64, nullable := false }
        ]
        stream := some {
          kind := .appendStream
          primaryKey := ["eid"]
          watermark := none
        }
      },
      { name := "tx_events"
        columns := [
          { name := "tx_id", type := .int64, nullable := false },
          { name := "person_id", type := .int64, nullable := false },
          { name := "amount", type := .int64, nullable := false },
          { name := "event_time", type := .timestamp, nullable := false }
        ]
        stream := some {
          kind := .appendStream
          primaryKey := ["tx_id"]
          watermark := some { column := "event_time", outOfOrdernessMs := 10000 }
        }
      }
    ]
    nodes := [
      { label := "Person"
        table := "persons"
        key := ["id"]
        properties := [("id", "id"), ("name", "name"), ("country", "country")]
      },
      { label := "TxEvent"
        table := "tx_events"
        key := ["tx_id"]
        properties := [("tx_id", "tx_id"), ("person_id", "person_id"), ("amount", "amount")]
      }
    ]
    edges := [
      { relationship := "KNOWS"
        table := "knows"
        sourceLabel := "Person"
        targetLabel := "Person"
        sourceKey := ["src_id"]
        targetKey := ["dst_id"]
        id := ["eid"]
        properties := [("since", "since")]
      },
      { relationship := "MADE_TX"
        table := "tx_events"
        sourceLabel := "Person"
        targetLabel := "TxEvent"
        sourceKey := ["person_id"]
        targetKey := ["tx_id"]
        id := ["tx_id"]
        properties := [("amount", "amount")]
      }
    ]
    computed := []
  }

private def sectionHeader (title : String) : IO Unit := do
  IO.println "======================================================================"
  IO.println title
  IO.println "======================================================================"

private def assertOk {α : Type} (label : String) : Except String α → IO α
  | .ok v => pure v
  | .error e => throw (IO.userError s!"FAILED [{label}]: {e}")

def main : IO Unit := do
  -- =========================================================================
  -- PERMUTATION 1: Flink SQL -> Unified IR -> {Flink, Spark Streaming, PG Batch, Spark Batch}
  -- =========================================================================
  sectionHeader "PERMUTATION 1: Flink SQL -> Unified IR -> Direct Stream vs Lowered+Optimized Relational"
  let flinkSql := "
    SELECT person_id, COUNT(*) AS tx_cnt, SUM(amount) AS total_amt
    FROM TABLE(
      TUMBLE(TABLE tx_events, DESCRIPTOR(event_time), INTERVAL '5' MINUTE)
    )
    WHERE amount > 100
    GROUP BY window_start, window_end, person_id
  "
  let (m1, p1) ← assertOk "P1 elaborate" (parseAndElaborateStreamSql .flink flinkSql unifiedMapping)
  IO.println "[Unified IR]"
  IO.println (renderUnifiedPlan p1)
  let p1Flink ← assertOk "P1 -> Flink" (renderUnifiedFlink m1 p1)
  let p1Sss ← assertOk "P1 -> Spark Streaming" (renderUnifiedSparkStreaming p1.root)
  let p1Pg ← assertOk "P1 -> Optimized PG Batch" (renderUnifiedBatchSql .postgres m1 p1)
  let p1Spark ← assertOk "P1 -> Optimized Spark Batch" (renderUnifiedBatchSql .spark m1 p1)
  IO.println s!"\n[Direct -> Flink SQL]\n{p1Flink}"
  IO.println s!"\n[Direct -> Spark Structured Streaming]\n{p1Sss}"
  IO.println s!"\n[Lower -> Sql.Select -> Optimize/Pipeline -> Postgres Batch]\n{p1Pg}"
  IO.println s!"\n[Lower -> Sql.Select -> Optimize/Pipeline -> Spark Batch]\n{p1Spark}"

  -- =========================================================================
  -- PERMUTATION 2: Spark SQL (QUALIFY dedup + window) -> Unified IR -> Flink SQL & PG Batch
  -- =========================================================================
  sectionHeader "PERMUTATION 2: Spark SQL (window) -> Unified IR -> Flink SQL vs Postgres Batch"
  let sparkWinSql := "
    SELECT person_id, SUM(amount) AS total_amt
    FROM tx_events
    WHERE amount > 50 AND 1 = 1
    GROUP BY window(event_time, '10 minutes'), person_id
  "
  let (m2, p2) ← assertOk "P2 elaborate" (parseAndElaborateStreamSql .spark sparkWinSql unifiedMapping)
  IO.println "[Unified IR]"
  IO.println (renderUnifiedPlan p2)
  let p2Flink ← assertOk "P2 -> Flink" (renderUnifiedFlink m2 p2)
  let p2Pg ← assertOk "P2 -> Optimized PG (notice 1=1 constant-folded!)" (renderUnifiedBatchSql .postgres m2 p2)
  IO.println s!"\n[Direct -> Flink SQL]\n{p2Flink}"
  IO.println s!"\n[Lower -> Sql.Select -> Optimize/Pipeline -> Postgres]\n{p2Pg}"

  -- =========================================================================
  -- PERMUTATION 3: Cypher -> Unified IR -> Lower -> Optimize -> Lift BACK to Streaming (Flink)
  -- =========================================================================
  sectionHeader "PERMUTATION 3: Cypher -> Unified IR -> Sql.Select (Optimized) -> Lift to Flink Stream"
  let cypherQuery := "MATCH (p:Person)-[:MADE_TX]->(t:TxEvent) WHERE t.amount > 100 RETURN p.name AS person_name, t.amount AS amt"
  let cypherAst ← assertOk "P3 parse Cypher" (Cypher.parseWire cypherQuery)
  let p3Graph ← assertOk "P3 elaborate Cypher" (elaborateCypher unifiedMapping cypherAst)
  IO.println "[Unified IR (from Cypher)]"
  IO.println (renderUnifiedPlan p3Graph)
  let p3Sql ← assertOk "P3 lower+opt" (lowerAndOptimizeUnified unifiedMapping p3Graph)
  let p3Pg ← assertOk "P3 PG SQL" (Sql.renderPostgres unifiedMapping p3Sql)
  IO.println s!"\n[Lowered + Optimized Sql.Select (Postgres)]\n{p3Pg}"
  let lifted3 := liftSqlToStream unifiedMapping p3Sql
    { allowUpsertAgg := true, allowStreamToStreamJoin := true, allowMutableDrive := true,
      tumbleWindowMs := none, exactTemporalJoins := false }
  match lifted3.streamPlan with
  | some sp =>
    IO.println "\n[Lifted BACK to Unified IR (Streaming FlinkPlan)]"
    IO.println (renderUnifiedPlan sp)
    let flink3 ← assertOk "P3 lifted -> Flink SQL" (renderUnifiedFlink unifiedMapping sp)
    let resPg3 ← assertOk "P3 residual PG" (Sql.renderPostgres unifiedMapping lifted3.residualSql)
    IO.println s!"\n[Lifted Flink SQL (Temporal Join!)]\n{flink3}"
    IO.println s!"\n[Residual Postgres Serving Query]\n{resPg3}"
  | none =>
    throw (IO.userError "FAILED [P3]: expected Cypher query to lift into a Flink temporal-join stream plan")

  -- =========================================================================
  -- PERMUTATION 4: Postgres SQL -> Sql.Select -> Optimize -> Lift BACK to Graph IR -> Cypher!
  -- =========================================================================
  sectionHeader "PERMUTATION 4: Postgres SQL (2-hop join) -> Sql.Select -> Optimize -> Lift to Graph IR -> Cypher"
  let pgSql := "
    SELECT p1.name AS src_name, p2.name AS dst_name
    FROM persons p1
    JOIN knows k ON p1.id = k.src_id
    JOIN persons p2 ON k.dst_id = p2.id
    WHERE p1.country = 'US' AND 2 = 2
  "
  let p4Sql ← assertOk "P4 parse+lower PG" (Sql.PgLower.parseAndLowerPg unifiedMapping pgSql)
  let p4Opt := optimizeGeneralSql unifiedMapping {} p4Sql
  let p4OptSql ← assertOk "P4 render opt PG" (Sql.renderPostgres unifiedMapping p4Opt)
  IO.println s!"[Optimized Sql.Select (notice 2=2 eliminated!)]\n{p4OptSql}"
  let p4Graph ← assertOk "P4 lift -> Graph IR" (liftSqlToGraph unifiedMapping p4Opt)
  IO.println "\n[Lifted BACK to Unified IR (Graph)]"
  IO.println (renderUnifiedPlan p4Graph)
  let p4Cypher ← assertOk "P4 render Cypher" (renderUnifiedCypher p4Graph)
  IO.println s!"\n[Rendered Cypher]\n{p4Cypher}"

  -- =========================================================================
  -- PERMUTATION 5: Full Round-Trip! Flink SQL -> Unified IR -> Sql.Select -> Optimize -> Lift BACK -> Flink SQL
  -- =========================================================================
  sectionHeader "PERMUTATION 5: Round-Trip Flink SQL -> Unified IR -> Optimize in Relational -> Lift BACK -> Flink SQL"
  let flinkJoinSql := "
    SELECT tx.person_id AS pid, tx.amount AS amt, p.country AS country
    FROM tx_events AS tx
    JOIN persons FOR SYSTEM_TIME AS OF tx.event_time AS p
      ON tx.person_id = p.id
    WHERE tx.amount > 500 AND 1 = 1
  "
  let (m5, p5) ← assertOk "P5 elaborate Flink" (parseAndElaborateStreamSql .flink flinkJoinSql unifiedMapping)
  IO.println "[Original Unified IR (from Flink SQL)]"
  IO.println (renderUnifiedPlan p5)
  let p5Sql ← assertOk "P5 lower+opt" (lowerAndOptimizeUnified m5 p5)
  let p5OptPg ← assertOk "P5 opt SQL" (Sql.renderPostgres m5 p5Sql)
  IO.println s!"\n[Optimized Relational IR (Sql.Select)]\n{p5OptPg}"
  let lifted5 := liftSqlToStream m5 p5Sql
    { allowUpsertAgg := true, allowStreamToStreamJoin := true, allowMutableDrive := true }
  match lifted5.streamPlan with
  | some sp5 =>
    IO.println "\n[Lifted BACK to Unified IR (Streaming)]"
    IO.println (renderUnifiedPlan sp5)
    let flink5 ← assertOk "P5 -> Optimized Flink SQL" (renderUnifiedFlink m5 sp5)
    IO.println s!"\n[Re-Rendered Optimized Flink SQL]\n{flink5}"
  | none =>
    throw (IO.userError "FAILED [P5]: expected round-trip Flink query to lift back into streaming plan")

  -- =========================================================================
  -- PERMUTATION 6: Cypher -> Unified IR -> Flink SQL -> (re-parse Flink) -> Postgres SQL
  -- =========================================================================
  sectionHeader "PERMUTATION 6: Full Chain Cypher -> Flink SQL -> Postgres SQL"
  let cypher6 := "MATCH (p:Person)-[:MADE_TX]->(t:TxEvent) WHERE t.amount > 100 RETURN p.name AS person_name, t.amount AS amt"
  IO.println s!"[Step 1: Input Cypher]\n{cypher6}"
  let ast6 ← assertOk "P6 parse Cypher" (Cypher.parseWire cypher6)
  let ir6a ← assertOk "P6 elaborate Cypher" (elaborateCypher unifiedMapping ast6)
  IO.println s!"\n[Step 2: Unified IR (from Cypher)]\n{renderUnifiedPlan ir6a}"
  let sql6a ← assertOk "P6 lower+opt Cypher" (lowerAndOptimizeUnified unifiedMapping ir6a)
  let lift6 := liftSqlToStream unifiedMapping sql6a
    { allowUpsertAgg := true, allowStreamToStreamJoin := true, allowMutableDrive := true,
      tumbleWindowMs := none, exactTemporalJoins := false }
  let sp6 ← match lift6.streamPlan with
    | some sp => pure sp
    | none => throw (IO.userError "FAILED [P6]: liftSqlToStream returned none")
  let flink6 ← assertOk "P6 render Flink SQL" (renderUnifiedFlink unifiedMapping sp6)
  IO.println s!"\n[Step 3: Compiled Flink SQL (from Cypher)]\n{flink6}"
  -- Feed the generated Flink SQL directly back into our compiler and compile to Postgres SQL!
  let (m6b, ir6b) ← assertOk "P6 re-parse Flink SQL" (parseAndElaborateStreamSql .flink flink6 unifiedMapping)
  IO.println s!"\n[Step 4: Re-Elaborated Unified IR (from Flink SQL)]\n{renderUnifiedPlan ir6b}"
  let pg6 ← assertOk "P6 Flink -> Postgres SQL" (renderUnifiedBatchSql .postgres m6b ir6b)
  IO.println s!"\n[Step 5: Compiled Postgres SQL (from Flink SQL)]\n{pg6}"

  -- =========================================================================
  -- PERMUTATION 7: HOP Window + Multi-Statement Script + Triangle/OPTIONAL Lift
  -- =========================================================================
  sectionHeader "PERMUTATION 7: HOP Window Lowering + Multi-Statement Script + OPTIONAL MATCH Lift"
  let hopScript := "
    CREATE VIEW high_tx AS SELECT person_id, amount, event_time FROM tx_events WHERE amount > 200;
    SELECT person_id, SUM(amount) AS total_amt
    FROM TABLE(HOP(TABLE tx_events, DESCRIPTOR(event_time), INTERVAL '5' MINUTE, INTERVAL '15' MINUTE))
    GROUP BY window_start, window_end, person_id;
  "
  let (m7, stmts7) ← assertOk "P7 script elaborate" (parseAndElaborateStreamScript .flink hopScript unifiedMapping)
  IO.println s!"[Multi-Statement Script: elaborated {stmts7.length} statements]"
  if let some hopStmt := stmts7[1]? then
    let hopPg ← assertOk "P7 HOP -> Postgres" (renderUnifiedBatchSql .postgres m7 hopStmt.plan)
    IO.println s!"\n[HOP(5m, 15m) -> Lowered+Optimized Postgres SQL (with unnest multi-bucket!)]\n{hopPg}"
  -- Test Postgres LEFT JOIN -> OPTIONAL MATCH lift!
  let pgOptJoin := "
    SELECT p1.name AS src_name, p2.name AS friend_name
    FROM persons p1
    LEFT JOIN knows k ON p1.id = k.src_id
    LEFT JOIN persons p2 ON k.dst_id = p2.id
  "
  let p7Sql ← assertOk "P7 parse PG LEFT JOIN" (Sql.PgLower.parseAndLowerPg unifiedMapping pgOptJoin)
  let p7Graph ← assertOk "P7 lift -> Graph" (liftSqlToGraph unifiedMapping p7Sql)
  let p7Cypher ← assertOk "P7 render Cypher" (renderUnifiedCypher p7Graph)
  IO.println s!"\n[Postgres LEFT JOIN -> Lifted Graph IR -> Cypher]\n{p7Cypher}"

  -- =========================================================================
  -- PERMUTATION 8: Symmetric All-Database Matrix (DuckDB, Trino, ClickHouse, MySQL, SQLite)
  -- =========================================================================
  sectionHeader "PERMUTATION 8: Symmetric All-Database Input -> Output Matrix"
  let dbCases : List (String × StreamSql.Dialect × Sql.Dialect × String) := [
    ("DuckDB -> ClickHouse", .duckdb, .clickhouse,
      "SELECT src_id, COUNT(*) AS edge_cnt FROM knows WHERE since > 2020 GROUP BY src_id"),
    ("Trino -> MySQL", .trino, .mysql,
      "SELECT \"src_id\", \"dst_id\" FROM \"knows\" WHERE \"since\" > 2019"),
    ("ClickHouse -> DuckDB", .clickhouse, .duckdb,
      "SELECT `person_id`, SUM(`amount`) AS `total_amt` FROM `tx_events` WHERE `amount` > 50 GROUP BY `person_id`"),
    ("MySQL -> PostgreSQL", .mysql, .postgres,
      "SELECT `id`, IFNULL(`name`, 'anon') AS `display_name` FROM `persons` WHERE `country` = 'DE'"),
    ("SQLite -> Trino", .sqlite, .trino,
      "SELECT id, name FROM persons WHERE country = 'JP' LIMIT 10"),
    ("Snowflake -> BigQuery", .snowflake, .bigquery,
      "SELECT id, IFF(country = 'US', 'domestic', 'intl') AS region, NVL(name, 'anon') AS display_name FROM persons"),
    ("BigQuery -> Polars", .bigquery, .polars,
      "SELECT `src_id`, COUNT(*) AS `edge_cnt` FROM `knows` WHERE `since` >= 2020 GROUP BY `src_id` ORDER BY `edge_cnt` DESC"),
    ("Polars -> Snowflake", .polars, .snowflake,
      "SELECT \"id\", \"name\" FROM \"persons\" WHERE STARTS_WITH(\"name\", 'A') ORDER BY \"id\" ASC LIMIT 5")
  ]
  for (label, srcD, dstD, qSql) in dbCases do
    let (mCase, pCase) ← assertOk s!"P8 elaborate {label}" (parseAndElaborateStreamSql srcD qSql unifiedMapping)
    let outSql ← assertOk s!"P8 render {label}" (renderUnifiedBatchSql dstD mCase pCase)
    IO.println s!"[{label}]\n{outSql}\n"

  -- =========================================================================
  -- PERMUTATION 9: ksqlDB <-> Flink SQL <-> Spark Streaming <-> PostgreSQL
  -- =========================================================================
  sectionHeader "PERMUTATION 9: ksqlDB <-> Flink SQL <-> Spark Streaming <-> PostgreSQL"
  let ksqlWin := "
    SELECT person_id, COUNT(*) AS tx_cnt, SUM(amount) AS total_amt
    FROM tx_events
    WINDOW TUMBLING (SIZE 5 MINUTES)
    WHERE amount > 100
    GROUP BY person_id
    EMIT CHANGES
  "
  let (mK, pK) ← assertOk "P9 elaborate ksqlDB" (parseAndElaborateStreamSql .ksql ksqlWin unifiedMapping)
  let kToFlink ← assertOk "P9 ksql -> Flink" (renderUnifiedFlink mK pK)
  let kToSparkS ← assertOk "P9 ksql -> Spark Streaming" (renderUnifiedSparkStreaming pK.root)
  let kToKsql ← assertOk "P9 ksql -> ksqlDB" (renderUnifiedKsql pK.root)
  let kToPg ← assertOk "P9 ksql -> Postgres" (renderUnifiedBatchSql .postgres mK pK)
  IO.println s!"[ksqlDB -> Flink SQL]\n{kToFlink}\n"
  IO.println s!"[ksqlDB -> Spark Structured Streaming]\n{kToSparkS}\n"
  IO.println s!"[ksqlDB -> ksqlDB]\n{kToKsql}\n"
  IO.println s!"[ksqlDB -> PostgreSQL Batch]\n{kToPg}\n"

  -- =========================================================================
  -- PERMUTATION 10: Arroyo <-> Feldera (DBSP) <-> Flink SQL <-> PostgreSQL
  -- =========================================================================
  sectionHeader "PERMUTATION 10: Arroyo <-> Feldera (DBSP) <-> Flink SQL <-> PostgreSQL"
  let felderaWin := "
    SELECT person_id, COUNT(*) AS tx_cnt, SUM(amount) AS total_amt
    FROM TABLE(
      TUMBLE(TABLE tx_events, DESCRIPTOR(event_time), INTERVAL '5' MINUTE)
    )
    WHERE amount > 100
    GROUP BY window_start, window_end, person_id
  "
  let (mF, pF) ← assertOk "P10 elaborate Feldera" (parseAndElaborateStreamSql .feldera felderaWin unifiedMapping)
  let fToArroyo ← assertOk "P10 Feldera -> Arroyo" (renderUnifiedArroyo pF.root)
  let fToFeldera ← assertOk "P10 Feldera -> Feldera" (renderUnifiedFeldera pF.root)
  let fToFlink ← assertOk "P10 Feldera -> Flink" (renderUnifiedFlink mF pF)
  let fToPg ← assertOk "P10 Feldera -> Postgres" (renderUnifiedBatchSql .postgres mF pF)
  IO.println s!"[Feldera -> Arroyo SQL]\n{fToArroyo}\n"
  IO.println s!"[Feldera -> Feldera SQL]\n{fToFeldera}\n"
  IO.println s!"[Feldera -> Flink SQL]\n{fToFlink}\n"
  IO.println s!"[Feldera -> PostgreSQL Batch]\n{fToPg}\n"

  let arroyoQuery := "
    SELECT person_id, COUNT(*) AS tx_cnt, SUM(amount) AS total_amt
    FROM tx_events
    WHERE amount > 100
    GROUP BY person_id
  "
  let (mA, pA) ← assertOk "P10 elaborate Arroyo" (parseAndElaborateStreamSql .arroyo arroyoQuery unifiedMapping)
  let aToFeldera ← assertOk "P10 Arroyo -> Feldera" (renderUnifiedFeldera pA.root)
  let aToArroyo ← assertOk "P10 Arroyo -> Arroyo" (renderUnifiedArroyo pA.root)
  IO.println s!"[Arroyo -> Feldera SQL]\n{aToFeldera}\n"
  IO.println s!"[Arroyo -> Arroyo SQL]\n{aToArroyo}\n"

  IO.println "ALL 10 UNIFIED IR PERMUTATIONS PASSED!"
