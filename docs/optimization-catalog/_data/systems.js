// Column order of the comparison matrix and pinned source revisions.
// `key` matches research/<key>.json. Postgres is split into two columns (15, 16).
export default [
  { key: "cypher-lean", col: "cypher-lean", label: "cypher-lean", short: "ours", kind: ["graph", "relational", "streaming"],
    repo: "https://github.com/OrchidDB/cypher-lean", sha: "6445ad39362f97be53b9a615020880237af80fe2", ours: true },
  { key: "calcite", col: "calcite", label: "Calcite", kind: ["relational"],
    repo: "https://github.com/apache/calcite", sha: "7787830156eed8e6e85d407e65fa428b2aa6533b" },
  { key: "postgres", col: "postgres-15", version: "15", label: "PG 15", kind: ["relational"],
    repo: "https://github.com/postgres/postgres", sha: "de5888ecb8944efc667c66f2144448dd0741536f" },
  { key: "postgres", col: "postgres-16", version: "16", label: "PG 16", kind: ["relational"],
    repo: "https://github.com/postgres/postgres", sha: "af15ae2b8bdc252d86d967276f68e06632d28f2d" },
  { key: "mysql", col: "mysql", label: "MySQL", kind: ["relational"],
    repo: "https://github.com/mysql/mysql-server", sha: "4573da3722ad8cb3395b032b06f990226dd2db4d" },
  { key: "duckdb", col: "duckdb", label: "DuckDB", kind: ["relational"],
    repo: "https://github.com/duckdb/duckdb", sha: "c3285b74725adf478a95b17c43a17083cf0a1586" },
  { key: "neo4j", col: "neo4j", label: "Neo4j", kind: ["graph"],
    repo: "https://github.com/neo4j/neo4j", sha: "2994b43b44f35bf6520bd2667ab181bb76a45585" },
  { key: "falkordb", col: "falkordb", label: "FalkorDB", kind: ["graph"],
    repo: "https://github.com/FalkorDB/FalkorDB", sha: "617955cf660770f33e69fb9765e8b75df03636c1" },
  { key: "sqlg", col: "sqlg", label: "Sqlg", kind: ["graph", "relational"],
    repo: "https://github.com/pietermartin/sqlg", sha: "f930b4df7fcd9f2c2b6c615493642541801c8dbe" },
  { key: "flink", col: "flink", label: "Flink", kind: ["streaming", "relational"],
    repo: "https://github.com/apache/flink", sha: "b285dbd808c1d4ab40ab2217d5d1b66f55998b3d" },
];
