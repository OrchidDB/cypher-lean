import CypherLean.StreamSql.IR
import CypherLean.StreamSql.Parser
import CypherLean.StreamSql.Transform
import CypherLean.StreamSql.Render
import CypherLean.StreamSql.Proof

/-!
# StreamSql: Flink SQL De-Event-Streaming & Bidirectional Spark SQL Conversion

Public API for consuming Flink SQL or Spark SQL into the unified `StreamSql.IR`,
applying de-event-streaming or streamification transformations, and rendering to
Spark SQL, PostgreSQL, or Flink SQL.
-/

namespace CypherLean.StreamSql

/-- Parse SQL in `srcDialect`, transform it to `dstDialect`, and render SQL. -/
def convertSql (srcDialect dstDialect : Dialect) (sql : String)
    (deCfg : Transform.DeStreamConfig := { target := dstDialect })
    (stCfg : Transform.StreamifyConfig := {}) : Except String String := do
  let script ← Parser.parseStreamSql srcDialect sql
  let transformed := Transform.convertScript srcDialect dstDialect script deCfg stCfg
  pure (Render.renderScript dstDialect transformed)

/-- Consume Flink SQL, de-event-stream it via SQL transformations, and render as Batch Spark SQL. -/
def deStreamFlinkToSpark (flinkSql : String)
    (cfg : Transform.DeStreamConfig := { target := .spark }) : Except String String :=
  convertSql .flink .spark flinkSql { cfg with target := .spark }

/-- Consume Flink SQL and translate it stream-preservingly to Spark Structured Streaming SQL
(preserving `WATERMARK ... DELAY OF`, Kafka/streaming connectors, `window(...)`, and `session_window(...)`). -/
def convertFlinkToSparkStreaming (flinkSql : String)
    (cfg : Transform.DeStreamConfig := { target := .sparkStreaming }) : Except String String :=
  convertSql .flink .sparkStreaming flinkSql { cfg with target := .sparkStreaming }

/-- Consume Spark Structured Streaming SQL and convert it to Flink SQL. -/
def convertSparkStreamingToFlink (sparkStreamingSql : String)
    (cfg : Transform.StreamifyConfig := {}) : Except String String :=
  convertSql .sparkStreaming .flink sparkStreamingSql {} cfg

/-- Consume Flink SQL, de-event-stream it via SQL transformations, and render as PostgreSQL. -/
def deStreamFlinkToPostgres (flinkSql : String)
    (cfg : Transform.DeStreamConfig := { target := .postgres }) : Except String String :=
  convertSql .flink .postgres flinkSql { cfg with target := .postgres }

/-- Consume Spark SQL and convert it to Flink SQL. -/
def convertSparkToFlink (sparkSql : String)
    (cfg : Transform.StreamifyConfig := {}) : Except String String :=
  convertSql .spark .flink sparkSql {} cfg

/-- Consume Spark SQL and convert it to PostgreSQL. -/
def convertSparkToPostgres (sparkSql : String)
    (cfg : Transform.DeStreamConfig := { target := .postgres }) : Except String String :=
  convertSql .spark .postgres sparkSql { cfg with target := .postgres }

end CypherLean.StreamSql
