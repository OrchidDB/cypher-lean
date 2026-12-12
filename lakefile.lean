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

target posix_net_fs.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "posix_net_fs.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "posix_net_fs.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-fPIC", "-O2", "-Wall", "-Wextra"] "cc" getLeanTrace

extern_lib libposix_net_fs pkg := do
  let ffiO ← posix_net_fs.o.fetch
  let name := nameToStaticLib "posix_net_fs"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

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

lean_exe «dist-bsbm-bench» where
  root := `DistBsbmBench

lean_exe «dist-worker» where
  root := `ClusterWorker

lean_exe «dist-coord» where
  root := `ClusterCoord

lean_exe «single-posix-bench» where
  root := `SingleNodeBench
