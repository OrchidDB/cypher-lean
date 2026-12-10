import CypherLean.Unified.Bridge
import CypherLean.Unified.Elaborate
import CypherLean.Unified.Lower
import CypherLean.Unified.Lift
import CypherLean.Unified.Render
import CypherLean.Unified.Dml
import CypherLean.Unified.Proof

/-!
# Unified Graph + Streaming + Relational IR (`CypherLean.UnifiedIR`)

Single entry point for the merged architecture where Cypher, Gremlin, SPARQL, GQL,
Flink SQL, Spark SQL, Spark Structured Streaming, and PostgreSQL all converge on ONE
unified `GraphIR.Plan`:
- Elaborate: `parseAndElaborateStreamSql` (Flink/Spark/SSS/PG) & `CypherLean.elaborate*` (Graph)
- Lower (optional): `lowerUnified` / `lowerAndOptimizeUnified` → `Sql.Select` + `Optimize/Pipeline.lean`
- Lift (bidirectional): `liftSqlToStream` (`Sql.Select` → Streaming `GraphIR.Plan`) and
  `liftSqlToGraph` (`Sql.Select` → Graph `GraphIR.Plan`)
- Render: `renderUnifiedPlan`, `renderUnifiedCypher`, `renderUnifiedFlink`,
  `renderUnifiedSparkStreaming`, `renderUnifiedBatchSql`.
-/
