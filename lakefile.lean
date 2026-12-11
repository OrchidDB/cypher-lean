import Lake
open Lake DSL

package «cypher-lean» where
  version := v!"0.1.0"
  buildType := .release
  moreLeancArgs := #["-Oz", "-ffunction-sections", "-fdata-sections"]
  moreLinkArgs :=
    if System.Platform.isOSX then #["-Wl,-dead_strip"]
    else #["-Wl,--gc-sections"]

lean_lib «CypherLean»

@[default_target]
lean_exe «cypher-lower» where
  root := `Main

@[default_target]
lean_exe «cypher-lean» where
  root := `Main

lean_exe «cypher-tests» where
  root := `Tests

lean_exe «sparql-spec» where
  root := `SparqlSpec

lean_exe «gremlin-spec» where
  root := `GremlinSpec

lean_exe «gremlin-tests» where
  root := `GremlinTests

lean_exe «flink-workload» where
  root := `FlinkWorkload

lean_exe «stream-sql-tests» where
  root := `StreamSqlTests

lean_exe «unified-ir-tests» where
  root := `UnifiedIRTests
