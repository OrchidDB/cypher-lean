import Lean.Data.Json.Parser
import CypherLean
import CypherLean.MappedResults
import CypherLean.TemporalResults

open Lean CypherLean
open CypherLean.Cypher (parseWire)

private def hexCode (digits : List Char) : Option Nat := do
  digits.foldlM (fun n c => do
    let c := c.toLower
    if c.isDigit then pure (16*n + c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then pure (16*n + c.toNat - 'a'.toNat + 10)
    else none) 0

private def surrogatePair (hi lo : Nat) : Option Char := do
  guard (0xd800 ≤ hi && hi ≤ 0xdbff && 0xdc00 ≤ lo && lo ≤ 0xdfff)
  pure (Char.ofNat (0x10000 + (hi - 0xd800) * 1024 + lo - 0xdc00))

private def normalizeJsonEscapes (input : List Char) (acc : String := "") : String :=
  match input with
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: rest =>
    let scalar := do surrogatePair (← hexCode [a,b,c,d]) (← hexCode [e,f,g,h])
    match scalar with
    | some ch => normalizeJsonEscapes rest (acc.push ch)
    | none => normalizeJsonEscapes ('\\' :: 'u' :: e :: f :: g :: h :: rest)
        (acc ++ String.mk ['\\','u',a,b,c,d])
  | '\\' :: c :: rest => normalizeJsonEscapes rest (acc.push '\\' |>.push c)
  | c :: rest => normalizeJsonEscapes rest (acc.push c)
  | [] => acc

/-- The historical JSON fixtures may contain escaped UTF-16 surrogate pairs. -/
private def parseLegacyJson (input : String) : Except String Json :=
  Json.parse (if (input.splitOn "\\u").length > 1 then normalizeJsonEscapes input.toList else input)

private partial def fixtureValue : Lean.Json → WireValue
  | .null => .null
  | .str s => .str s
  | .bool b => .bool b
  | .num n => .num ⟨n.mantissa, n.exponent⟩
  | .arr xs => .arr (xs.map fixtureValue)
  | .obj fields => WireValue.mkObj (fields.fold (fun acc k v => (k, fixtureValue v) :: acc) [])

private def parseFixtureJson (text : String) : Except String WireValue :=
  (parseLegacyJson text).map fixtureValue

private def require (test : Bool) (message : String) : Except String Unit :=
  unless test do throw message

private def wireExpr (k : String) (fields : List (String × WireValue)) : WireValue :=
  WireValue.mkObj (("k", toWire k) :: fields)

private def integer (n : String) : WireValue := wireExpr "lit" [("v", wireExpr "int" [("v", toWire n)])]

/-- The new parser retains comparison chains and omitted slice bounds in the AST. -/
private partial def normalizeAst (j : WireValue) : WireValue := Id.run do
  match j with
  | .arr xs => return .arr (xs.map normalizeAst)
  | .obj fields =>
    let obj := WireValue.foldFields fields (fun acc k v => acc.setObjVal! k (normalizeAst v)) (WireValue.mkObj [])
    match (Cypher.Wire.str obj "k").toOption with
    | some "cmp" =>
      let first := (Cypher.Wire.field obj "first").toOption.getD .null
      let rest := (Cypher.Wire.arr obj "rest").toOption.getD #[]
      let mut prev := first
      let mut chain := none
      for item in rest do
        if let .ok (_, expr) := Cypher.Wire.pair item then
          let next := wireExpr "cmp" [("first", prev), ("rest", .arr #[item])]
          chain := some (match chain with
            | none => next
            | some prior => wireExpr "and" [("a", prior), ("b", next)])
          prev := expr
      return chain.getD obj
    | some "slice" =>
      let lo := (Cypher.Wire.opt obj "lo").getD (integer "0")
      let hi := (Cypher.Wire.opt obj "hi").getD (integer "9223372036854775807")
      return (obj.setObjVal! "lo" lo).setObjVal! "hi" hi
    | _ => return obj
  | _ => return j

private def checkParser (fixture : WireValue) : Except String Unit := do
  let text ← Cypher.Wire.str fixture "query"
  let parsed := parseWire text
  match Cypher.Wire.opt fixture "ast", parsed with
  | some want, .ok got =>
    require (normalizeAst got == normalizeAst want) s!"AST differs for {text}"
  | some _, .error e => throw s!"could not parse {text}\n{e}"
  | none, .ok _ => throw s!"expected a parse error for {text}"
  | none, .error _ => pure ()

private def compileText (m : Mapping) (query : String) : Except String String := do
  let plan ← elaborateCypher m (← parseWire query)
  let sql ← compileOptimized ⟨plan, m⟩
  Sql.renderPostgres m sql

private def checkCompile (fixture : WireValue) : IO Bool := do
  if (Cypher.Wire.str fixture "frontend").toOption != some "rust" ||
    (Cypher.Wire.opt fixture "sql").isNone then return false
  let check ← match Cypher.Wire.str fixture "fixture" with
    | .error e => pure (.error e)
    | .ok file =>
      let text ← IO.FS.readFile (file.replace ".json" ".sexp")
      pure (do
        let m : Mapping ← SExpr.decode text >>= fromWire?
        let query ← Cypher.Wire.str fixture "query"
        match compileText m query with
        | .ok sql => require (sql.startsWith "SELECT" || sql.startsWith "(") s!"invalid SQL for {query}"
        | .error e => throw s!"compilation failed for {query}\n{e}")
  IO.ofExcept check
  pure true

private def fixtures (path : System.FilePath) : IO (List WireValue) := do
  let content ← IO.FS.readFile path
  (content.splitOn "\n").filterMapM fun line => do
    if line.trim.isEmpty then pure none
    else some <$> IO.ofExcept (parseFixtureJson line)

/-- Declared `acyclic` and `unchained` relationship tables change the SQL, not the rows. -/
private def shapeRegressions : IO Unit := do
  let shapesText ← IO.FS.readFile "tests/fixtures/shapes.sexp"
  let plainText := (shapesText.replace "(acyclic true)" "").replace "(unchained true)" ""
  IO.ofExcept do
    let shapes : Mapping ← SExpr.decode shapesText >>= fromWire?
    let plain : Mapping ← SExpr.decode plainText >>= fromWire?
    let db : Tables Elaborate.CypherScalar := fun table =>
      let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
        fun column => columns.lookup column
      let person (id : Int) := row [("tenant", .int 1), ("id", .int id), ("display_name", .string "P")]
      let edge (a b : String) (id src dst : Int) := row [("id", .int id), ("tenant", .int 1), (a, .int src), (b, .int dst)]
      match table with
      | "people" => [person 1, person 2, person 3, person 4, person 5]
      | "follows" => [1, 2, 3, 4, 5].zip [(1, 2), (1, 3), (2, 4), (3, 4), (3, 4)] |>.map
          fun (id, src, dst) => edge "src" "dst" id src dst
      | "mentors" => [1, 2, 3].zip [(1, 3), (1, 4), (2, 4)] |>.map
          fun (id, src, dst) => edge "mentor" "mentee" id src dst
      | _ => []
    let compileWith (m : Mapping) (query : String) : Except String Sql.Query := do
      compileOptimized ⟨← elaborateCypher m (← parseWire query), m⟩
    for query in ["MATCH (a:Person)-[:FOLLOWS*]->(b:Person) RETURN a.id AS a, b.id AS b",
        "MATCH (a:Person)<-[:FOLLOWS*0..]-(b:Person) RETURN a.id AS a, b.id AS b",
        "MATCH (a:Person)-[:MENTORS*]->(b:Person) RETURN a.id AS a, b.id AS b",
        "MATCH (a:Person)<-[:MENTORS*0..]-(b:Person) RETURN a.id AS a, b.id AS b",
        "MATCH (a:Person)-[:MENTORS*2..]->(b:Person) RETURN a.id AS a, b.id AS b"] do
      let shaped ← compileWith shapes query
      let reference ← compileWith plain query
      require (Sql.evalQuery db shaped == Sql.evalQuery db reference)
        s!"declared relationship shapes changed the rows of {query}"
      let sql ← Sql.renderPostgres shapes shaped
      require ((sql.splitOn "_visited").length == 1)
        s!"a declared relationship shape left trail history in {query}"
      if (query.splitOn "MENTORS").length > 1 then
        require ((sql.splitOn "RECURSIVE").length == 1)
          s!"an unchained relationship kept a recursive trail in {query}"
    let undeclared ← Sql.renderPostgres plain
      (← compileWith plain "MATCH (a:Person)-[:FOLLOWS*]->(b:Person) RETURN a.id AS a")
    require ((undeclared.splitOn "_visited").length > 1)
      "an undeclared relationship table lost its trail history"

/-- Recursive `EXISTS` to a bound node is answered by deduplicated reachability. -/
private def reachRegressions : IO Unit := do
  let trailsText ← IO.FS.readFile "tests/fixtures/trails.sexp"
  IO.ofExcept do
    let trailsMapping : Mapping ← SExpr.decode trailsText >>= fromWire?
    let trailsDb : Tables Elaborate.CypherScalar := fun table =>
      let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
        fun column => columns.lookup column
      let person (id : Int) := row [("tenant", .int 1), ("id", .int id), ("display_name", .string "P")]
      let follow (id src dst : Int) := row [("id", .int id), ("tenant", .int 1), ("src", .int src), ("dst", .int dst)]
      match table with
      | "people" => [person 1, person 2, person 3, person 4]
      | "follows" => [follow 1 1 2, follow 2 2 1, follow 3 2 3, follow 4 2 3]
      | _ => []
    let compileTrails (query : String) : Except String Sql.Query := do
      compileOptimized ⟨← elaborateCypher trailsMapping (← parseWire query), trailsMapping⟩
    let reachSql ← compileTrails
      "MATCH (a:Person), (b:Person) WHERE (a)-[:FOLLOWS*]->(b) RETURN a.id AS a, b.id AS b"
    let reachWire := SExpr.encode (reachSql.wireWithJoins ⟨Sql.planJoinPredicates, some trailsMapping⟩ [])
    require ((reachWire.splitOn "(reach").length > 1)
      "a recursive EXISTS to a bound node was not answered by reachability"
    let pairs := (Sql.evalQuery trailsDb reachSql).map fun row => row.map (·.2)
    let expected : List (List (Option Elaborate.CypherScalar)) := [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3)].map
      fun (a, b) => [some (.int a), some (.int b)]
    require (pairs == expected) "recursive EXISTS reachability returned the wrong pairs"
    let trailSql ← compileTrails
      "MATCH (a:Person), (b:Person) MATCH (a)-[:FOLLOWS*]->(b) RETURN a.id AS a, b.id AS b"
    require ((Sql.evalQuery trailsDb trailSql).length == 10)
      "a variable-length MATCH to a bound node lost trail multiplicity"

private def statisticsRegressions : IO Unit := do
  let trailsText ← IO.FS.readFile "tests/fixtures/trails.sexp"
  let statsText ← IO.FS.readFile "tests/fixtures/trails.stats.sexp"
  let hubText ← IO.FS.readFile "tests/fixtures/trails.hub.sexp"
  let joinText ← IO.FS.readFile "tests/fixtures/trails.join.sexp"
  IO.ofExcept do
    let m : Mapping ← SExpr.decode trailsText >>= fromWire?
    let stats : Statistics ← SExpr.decode statsText >>= fromWire?
    stats.validate m
    let db : Tables Elaborate.CypherScalar := fun table =>
      let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
        fun column => columns.lookup column
      let person (id : Int) := row [("tenant", .int 1), ("id", .int id), ("display_name", .string "P")]
      let follow (id src dst : Int) := row [("id", .int id), ("tenant", .int 1), ("src", .int src), ("dst", .int dst)]
      match table with
      | "people" => [person 1, person 2, person 3, person 4, person 5]
      | "follows" => [follow 1 1 2, follow 2 2 1, follow 3 2 3, follow 4 2 3, follow 5 4 5, follow 6 5 4]
      | _ => []
    let query := "MATCH (a:Person), (b:Person) WHERE (a)-[:FOLLOWS*]->(b) RETURN a.id AS a, b.id AS b"
    let plan ← elaborateCypher m (← parseWire query)
    let forward ← compileOptimized ⟨plan, m⟩
    let backward ← compileOptimized ⟨plan, m⟩ (stats.planChoice m)
    let wire (q : Sql.Query) := SExpr.encode (q.wireWithJoins ⟨Sql.planJoinPredicates, some m⟩ [])
    require (wire forward != wire backward)
      "statistics that favor backward reachability did not change the plan"
    require (wire forward == wire (← compileOptimized ⟨plan, m⟩ (Statistics.planChoice {} m)))
      "empty statistics changed the plan"
    require (Sql.evalQuery db forward == Sql.evalQuery db backward)
      "backward reachability returned different rows"
    let pairs := (Sql.evalQuery db backward).map fun row => row.map (·.2)
    let expected : List (List (Option Elaborate.CypherScalar)) :=
      [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (4, 4), (4, 5), (5, 4), (5, 5)].map
        fun (a, b) => [some (.int a), some (.int b)]
    require (pairs == expected) "backward reachability returned the wrong pairs"
    let compileWith (choice : Sql.PlanChoice) (query : String) : Except String Sql.Query := do
      compileOptimized ⟨← elaborateCypher m (← parseWire query), m⟩ choice
    let backwardFrom (st : Statistics) (query : String) : Except String Bool := do
      let q ← compileWith (st.planChoice m) query
      pure (((wire q).splitOn "(far (list \"tenant\" \"src\"))").length > 1)
    -- A start bound to a hub runs backward; a start bound to a rare value runs forward.
    let hub : Statistics ← SExpr.decode hubText >>= fromWire?
    hub.validate m
    let fromValue (v : Nat) :=
      s!"MATCH (a:Person), (b:Person) WHERE a.id = {v} AND (a)-[:FOLLOWS*]->(b) RETURN b.id AS b"
    require (← backwardFrom hub (fromValue 1)) "a reachability from a hub value did not run backward"
    require (!(← backwardFrom hub (fromValue 2))) "a reachability from a rare value did not run forward"
    -- Without an index on the target column, backward probes would scan.
    let srcOnly : Statistics := { stats with tables := stats.tables.map fun t =>
      if t.name == "follows" then { t with indexes := [["tenant", "src"]] } else t }
    require (!(← backwardFrom srcOnly query)) "a backward walk without an index was chosen"
    -- Per-row recursion under a small LIMIT, magic seeding otherwise; same rows.
    let trailQuery := "MATCH (a:Person)-[:FOLLOWS*]->(b:Person) RETURN a.id AS a, b.id AS b"
    let magicWire := fun (q : Sql.Query) => ((wire q).splitOn "magicRecTrail").length > 1
    let limited ← compileWith (stats.planChoice m) (trailQuery ++ " LIMIT 3")
    require (!magicWire limited) "a small LIMIT kept magic seeding"
    require (magicWire (← compileWith (stats.planChoice m) trailQuery))
      "statistics dropped magic seeding without a LIMIT"
    let allLimited := trailQuery ++ " LIMIT 1000"
    let perRow ← compileWith (stats.planChoice m) allLimited
    let seeded ← compileWith {} allLimited
    require (!magicWire perRow && magicWire seeded) "the LIMIT plans did not differ"
    require (Sql.evalQuery db perRow == Sql.evalQuery db seeded)
      "per-row recursion returned different rows than magic seeding"
    -- Join order: a selective company filter starts the join. The rows stay the
    -- same up to order, and an EXISTS keeps its exact answer.
    let joinStats : Statistics ← SExpr.decode joinText >>= fromWire?
    joinStats.validate m
    let jobDb : Tables Elaborate.CypherScalar := fun table =>
      let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
        fun column => columns.lookup column
      match table with
      | "companies" => [row [("id", .int 1), ("name", .string "Acme")], row [("id", .int 2), ("name", .string "Other")]]
      | "jobs" => [row [("id", .int 1), ("tenant", .int 1), ("person_id", .int 2), ("company_id", .int 1)],
          row [("id", .int 2), ("tenant", .int 1), ("person_id", .int 3), ("company_id", .int 2)],
          row [("id", .int 3), ("tenant", .int 1), ("person_id", .int 1), ("company_id", .int 1)]]
      | _ => db table
    let chain := "MATCH (a:Person)-[:FOLLOWS]->(b:Person)-[:WORKS_AT]->(c:Company) WHERE c.name = 'Acme' RETURN a.id AS a, b.id AS b"
    let plain ← compileChosen ⟨← elaborateCypher m (← parseWire chain), m⟩
    let joined ← compileChosen ⟨← elaborateCypher m (← parseWire chain), m⟩ (joinStats.planChoice m)
    require (wire plain != wire joined) "join statistics did not change the join order"
    let rowsOf (q : Sql.Query) := (Sql.evalQuery jobDb q).map fun row => row.map (·.2)
    require ((rowsOf plain).Perm (rowsOf joined) && !(rowsOf plain).isEmpty)
      "reordered joins returned different rows"
    let existsQuery := "MATCH (a:Person) WHERE EXISTS { MATCH (a)-[:FOLLOWS]->(b:Person)-[:WORKS_AT]->(c:Company) WHERE c.name = 'Acme' } RETURN a.id AS a"
    let ePlain ← compileChosen ⟨← elaborateCypher m (← parseWire existsQuery), m⟩
    let eJoined ← compileChosen ⟨← elaborateCypher m (← parseWire existsQuery), m⟩ (joinStats.planChoice m)
    require (Sql.evalQuery jobDb ePlain == Sql.evalQuery jobDb eJoined) "a reordered EXISTS changed the answer"
    -- Non-recursive EXISTS / NOT EXISTS omits LIMIT 1 so PostgreSQL can pull it up into a Hash Semi/Anti-Join.
    let ePlainSql ← Sql.renderPostgres m ePlain
    require ((ePlainSql.splitOn "LIMIT 1").length == 1)
      "non-recursive EXISTS emitted LIMIT 1, blocking PostgreSQL semi-join pull-up"
    let notExistsQuery := "MATCH (a:Person) WHERE NOT EXISTS { MATCH (a)-[:WORKS_AT]->(:Company) } RETURN a.id AS a"
    let neOpt ← compileChosen ⟨← elaborateCypher m (← parseWire notExistsQuery), m⟩
    let neSql ← Sql.renderPostgres m neOpt
    require ((neSql.splitOn "LIMIT 1").length == 1)
      "non-recursive NOT EXISTS emitted LIMIT 1, blocking PostgreSQL anti-join pull-up"
    -- Four-hop self-loop chain: PK-FK elimination drops all intermediate vertices
    -- (and the target company when only its key is read), drops tautological key
    -- equalities, and reorders backward from the selective relationship.
    let fourHop := "MATCH (a:Person)-[:FOLLOWS]->(b:Person)-[:FOLLOWS]->(c:Person)-[:FOLLOWS]->(d:Person)-[:WORKS_AT]->(e:Company) WHERE e.id = 1 RETURN a.id AS a, a.name AS name"
    let fourHopPlan ← elaborateCypher m (← parseWire fourHop)
    let fourHopRaw ← lowerPlan m fourHopPlan
    let fourHopOpt ← compileChosen ⟨fourHopPlan, m⟩ (joinStats.planChoice m)
    let fourHopSql ← Sql.renderPortable .postgres m fourHopOpt
    require ((fourHopSql.splitOn "\"companies\"").length == 1)
      "four-hop join elimination kept redundant company table"
    require ((fourHopSql.splitOn "\"people\"").length == 2)
      "four-hop self-loop join elimination kept intermediate people tables"
    require ((fourHopSql.splitOn "INNER JOIN ").length == 5)
      "portable renderer did not place four-hop predicates into INNER JOIN ON"
    require ((fourHopSql.splitOn "FROM\n  \"jobs\" AS \"t0_0\"").length == 2)
      "four-hop join ordering did not start from selective jobs table"
    require ((rowsOf fourHopOpt).Perm (rowsOf fourHopRaw))
      "four-hop optimized query returned different rows"
    -- Mapped whole-node return receives the same elimination and join ordering.
    let fourHopNode := "MATCH (a:Person)-[:FOLLOWS]->(b:Person)-[:FOLLOWS]->(c:Person)-[:FOLLOWS]->(d:Person)-[:WORKS_AT]->(e:Company) WHERE e.id = 1 RETURN a"
    let fourHopNodeSql ← Sql.renderPostgres m
      (← compileMappedResults ⟨← elaborateCypher m (← parseWire fourHopNode), m⟩ (joinStats.planChoice m))
    require ((fourHopNodeSql.splitOn "\"companies\"").length == 1 &&
      (fourHopNodeSql.splitOn "\"people\"").length == 2 &&
      (fourHopNodeSql.splitOn "FROM\n  \"jobs\" AS \"t0_0\"").length == 2)
      "mapped whole-node return did not eliminate intermediate vertices and reorder joins"
    -- Global COUNT and GROUP BY + COUNT eliminate all five vertices (leaving 4 edge tables) and reorder backward.
    let fourHopCount := "MATCH (a:Person)-[:FOLLOWS]->(b:Person)-[:FOLLOWS]->(c:Person)-[:FOLLOWS]->(d:Person)-[:WORKS_AT]->(e:Company) WHERE e.id = 1 RETURN count(*) AS n"
    let countPlan ← elaborateCypher m (← parseWire fourHopCount)
    let countRaw ← lowerPlan m countPlan
    let countOpt ← compileChosen ⟨countPlan, m⟩ (joinStats.planChoice m)
    let countSql ← Sql.renderPortable .postgres m countOpt
    require ((countSql.splitOn "\"people\"").length == 1 && (countSql.splitOn "\"companies\"").length == 1 &&
      (countSql.splitOn "FROM\n  \"jobs\" AS \"t0_0\"").length == 2)
      "four-hop count(*) kept redundant vertex tables or failed to reorder backward"
    require (Sql.evalQuery jobDb countOpt == Sql.evalQuery jobDb countRaw)
      "four-hop count(*) changed exact result"
    let fourHopGroup := "MATCH (a:Person)-[:FOLLOWS]->(b:Person)-[:FOLLOWS]->(c:Person)-[:FOLLOWS]->(d:Person)-[:WORKS_AT]->(e:Company) WHERE e.id = 1 RETURN a.id AS a, count(*) AS n"
    let groupPlan ← elaborateCypher m (← parseWire fourHopGroup)
    let groupRaw ← lowerPlan m groupPlan
    let groupOpt ← compileChosen ⟨groupPlan, m⟩ (joinStats.planChoice m)
    let groupSql ← Sql.renderPortable .postgres m groupOpt
    require ((groupSql.splitOn "\"people\"").length == 1 && (groupSql.splitOn "\"companies\"").length == 1 &&
      (groupSql.splitOn "FROM\n  \"jobs\" AS \"t0_0\"").length == 2)
      "four-hop grouped count(*) kept redundant vertex tables or failed to reorder backward"
    require ((rowsOf groupOpt).Perm (rowsOf groupRaw))
      "four-hop grouped count(*) returned different rows"
    -- Leading unused vertex is eliminated even without statistics.
    let leadQuery := "MATCH (a:Person)-[:FOLLOWS]->(b:Person) WHERE a.id = 1 RETURN b.name AS name"
    let leadPlan ← elaborateCypher m (← parseWire leadQuery)
    let leadRaw ← lowerPlan m leadPlan
    let leadOpt ← compileChosen ⟨leadPlan, m⟩
    let leadSql ← Sql.renderPortable .postgres m leadOpt
    require ((leadSql.splitOn "\"people\"").length == 2 && (leadSql.splitOn "\"follows\"").length == 2)
      "leading unused vertex was not eliminated"
    require ((rowsOf leadOpt).Perm (rowsOf leadRaw) && !(rowsOf leadOpt).isEmpty)
      "leading vertex elimination changed result rows"
    -- Filtered OPTIONAL MATCH converts bottom-up and flattens ON so JoinElim drops the endpoint table.
    let optFilt := "MATCH (a:Person) OPTIONAL MATCH (a)-[:WORKS_AT]->(c:Company) WITH a, c WHERE c.id = 1 RETURN a.name AS name"
    let optPlan ← elaborateCypher m (← parseWire optFilt)
    let optRaw ← lowerPlan m optPlan
    let optOpt ← compileChosen ⟨optPlan, m⟩ (joinStats.planChoice m)
    let optSql ← Sql.renderPortable .postgres m optOpt
    require ((optSql.splitOn "LEFT OUTER JOIN").length == 1 && (optSql.splitOn "\"companies\"").length == 1)
      "filtered OPTIONAL MATCH did not convert to inner join and eliminate company table"
    require ((rowsOf optOpt).Perm (rowsOf optRaw) && !(rowsOf optOpt).isEmpty)
      "filtered OPTIONAL MATCH optimization changed result rows"
    let unknown : Statistics := { tables := [{ name := "missing" }] }
    require (!(unknown.validate m).isOk) "statistics for an unknown table were accepted"
    let descending : ColumnStats := { name := "id", histogram := [.num 5, .num 1] }
    let badHistogram : Statistics := { tables := [{ name := "people", columns := [descending] }] }
    require (!(badHistogram.validate m).isOk) "a descending histogram was accepted"


private def sqliteRegressions : IO Unit := do
  let mappingText ← IO.FS.readFile "examples/mapping.sexp"
  let trailsText ← IO.FS.readFile "tests/fixtures/trails.sexp"
  IO.ofExcept do
    require (Sql.Dialect.ofString? "sqlite" == some .sqlite && Sql.Dialect.ofString? "sqlite3" == some .sqlite &&
      Sql.Dialect.name .sqlite == "SQLite") "SQLite dialect aliases/name are missing"
    let mapping : Mapping ← SExpr.decode mappingText >>= fromWire?
    let trails : Mapping ← SExpr.decode trailsText >>= fromWire?
    let ast ← parseWire "MATCH (a:Person) WHERE EXISTS { MATCH (a)-[:FOLLOWS*]->(b:Person) WHERE b.id = 4 } RETURN a.id AS id"
    let plan ← elaborateCypher trails ast
    let sql ← Sql.renderPortable .sqlite trails (← compileOptimized ⟨plan, trails⟩) false
    require ((sql.splitOn "WITH RECURSIVE \"__reach\"").length > 1 &&
      (sql.splitOn "json_each(").length > 1)
      "SQLite failed to render deduplicated recursive reachability"
    let ast ← parseWire "RETURN 'abc' STARTS WITH 'a' AS starts, 'abc' CONTAINS 'b' AS contains"
    let plan ← elaborateCypher mapping ast
    let sql ← Sql.renderPortable .sqlite mapping (← compileOptimized ⟨plan, mapping⟩) false
    require ((sql.splitOn "instr(").length > 1 &&
      (sql.splitOn "starts_with(").length == 1 && (sql.splitOn "strpos(").length == 1)
      "SQLite emitted non-native string predicate syntax"



set_option maxRecDepth 2048 in

private def regressions : IO Unit := do
  let text ← IO.FS.readFile "examples/mapping.sexp"
  IO.ofExcept do
    let mapping : Mapping ← SExpr.decode text >>= fromWire?
    let db : Tables Elaborate.CypherScalar := fun table =>
      let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
        fun column => columns.lookup column
      match table with
      | "people" => [row [("tenant", .int 1), ("id", .int 2), ("display_name", .string "P")]]
      | "employees" => [row [("tenant", .int 1), ("id", .int 3), ("display_name", .string "E")]]
      | "links" => [row [("tenant", .int 1), ("person_id", .int 2), ("employee_id", .int 3)]]
      | _ => []
    let trail ← parseWire
      "MATCH (p:Person)-[:KNOWS]->(e:Employee)<-[:KNOWS]-(q:Person) RETURN p.id AS id"
      >>= Cypher.Wire.query
    let trailSql ← compileCypher mapping trail
    require (Sql.evalQuery db trailSql).isEmpty
      "multi-hop core MATCH reused a relationship within one trail"
    let separate ← parseWire
      "MATCH (p:Person)-[:KNOWS]->(e:Employee) MATCH (e)<-[:KNOWS]-(q:Person) RETURN q.id AS id"
      >>= Cypher.Wire.query
    let separateSql ← compileCypher mapping separate
    require ((Sql.evalQuery db separateSql).length == 1)
      "core MATCH carried relationship exclusions across clauses"
    let temporal (args : List Sql.Expr) : Sql.Query :=
      .mk false [(.fn "cypher_temporal.date" args, "d")] [] [] none [] 0 none
    let dateText : Sql.Expr := .lit (.string "2024-02-29")
    require (!(Sql.checkOutput mapping (temporal [dateText, dateText])).isOk)
      "output checker accepted a date constructor arity that PostgreSQL cannot render"
    Sql.checkOutput mapping (temporal [dateText])
    let _ ← Sql.renderPostgres mapping (temporal [dateText])
    let functionMapping : Mapping := {
      nodes := [], edges := [], computed := []
      tables := [⟨"f", [⟨"arg", .int64, false⟩]⟩]
      tableFunctions := [⟨"f", "f", [⟨"arg", none, none, false⟩]⟩] }
    let inner (filters : List Sql.Expr) : Sql.Query :=
      .mk false [(.col 1 0 "arg", "x")] [.item (.table "f")] filters none [] 0 none
    let lateral (q : Sql.Query) : Sql.Query :=
      .mk false [(.lit (.int 1), "x")] [.item (.lateral q)] [] none [] 0 none
    let missing := inner []
    require (!(Sql.checkOutput functionMapping (lateral missing)).isOk)
      "nested lateral table function accepted a missing required argument"
    let valid := lateral (inner [.cmp .eq (.col 1 0 "arg") (.lit (.int 9))])
    Sql.checkOutput functionMapping valid
    let rendered ← Sql.renderPostgres functionMapping valid
    require ((rendered.splitOn "\"f\"(9)").length > 1)
      "nested table function lost its bound argument"
    let existsMissing : Sql.Query :=
      .mk false [(.exists missing, "x")] [] [] none [] 0 none
    require (!(Sql.checkOutput functionMapping existsMissing).isOk)
      "EXISTS accepted a nested table function with a missing required argument"
    let plan ← elaborateCypher mapping (← parseWire
      "MATCH (p:Person)-[:KNOWS]->(e:Employee) RETURN e.name AS name")
    let encodedPlan := toWire plan
    let mappingWire ← SExpr.decode text
    let request := WireValue.mkObj [("plan", encodedPlan), ("mapping", mappingWire)]
    let decoded ← decode (← SExpr.decode (SExpr.encode request))
    require (toWire decoded.plan == encodedPlan) "Graph IR request failed to round trip"
    let extra := encodedPlan.setObjVal! "unknownField" .null
    require (!(decode (request.setObjVal! "plan" extra)).isOk)
      "Graph IR decoder accepted an unknown field"
    let optional ← compileText mapping "OPTIONAL MATCH (p:Person) RETURN p.name AS name"
    require ((optional.splitOn "FROM\n  (VALUES (1))").length == 2)
      "standalone OPTIONAL MATCH requires a one-row left input"
    let q ← compileText mapping "RETURN date({year: 2024, month: 2, day: 29}) AS d"
    require ((q.splitOn "DATE '1970-01-01' + ").length == 2 && (q.splitOn "CypherError:InvalidArgumentValue").length == 2)
      "expected the shared, checked date constructor"

    let ch := Sql.Dialect.clickhouse
    require (ch.ops.integerDivision "a" "b" == "intDiv(a, b)" &&
      ((ch.ops.array.elementAt "a" "i").splitOn "arrayElement(a, CAST((i) AS Int64))").length > 1 &&
      (ch.ops.array.slice.getD (fun _ _ _ => "") "a" "1" "2") == "arraySlice(a, 1, 2)" &&
      ch.ops.structType [("x", "Int64")] == "Tuple(x Int64)" &&
      ch.ops.field "s" "x" == "tupleElement(s, 'x')")
      "ClickHouse native primitives changed"
    let runCh := fun (p : Sql.Portable.P String) => (p.run false).run' 0
    require ((← runCh (Sql.Portable.transformOf ch "a" "x" "x + 1")) == "arrayMap(x -> x + 1, a)" &&
      (← runCh (Sql.Portable.filterOf ch "a" "x" "x > 0")) == "arrayFilter(x -> x > 0, a)" &&
      (← runCh (Sql.Portable.zipWithOf ch "a" "b" "x" "y" "x + y")) == "arrayMap((x, y) -> x + y, a, b)")
      "ClickHouse lambda rendering changed"
    require (!(runCh (Sql.Portable.typedNull ch (.list .int))).isOk &&
      !(runCh (Sql.Portable.sqlType ch (.list (.map [("x", .int)])))).isOk &&
      !(runCh (Sql.Portable.sqlType ch (.union [.int, .text]))).isOk)
      "ClickHouse accepted an unrepresentable nullable compound type"
    require (Sql.Dialect.ofString? "clickhouse" == some .clickhouse)
      "ClickHouse dialect parsing failed"
    require (Sql.Dialect.clickhouse.name == "ClickHouse" &&
      !Sql.Dialect.clickhouse.supportsRecursiveCTE)
      "ClickHouse native profile capabilities changed"
    for (query, fragment) in [
      ("RETURN [1, 2] AS xs", "[CAST(1 AS BIGINT), CAST(2 AS BIGINT)]"),
      ("RETURN {x: 1} AS m", "tuple("),
      ("RETURN split('a,b', ',') AS xs", "splitByString(',', 'a,b')"),
      ("RETURN rand() AS r", "randCanonical()"),
      ("RETURN date('2024-02-29') AS d", "toDate32('2024-02-29')"),
      ("RETURN localdatetime('2024-02-29T12:30:00') AS t", "$localdatetime"),
      ("RETURN substring('héllo', 1, 2) AS s", "substringUTF8"),
      ("RETURN 'abc' CONTAINS 'b' AS yes", "positionUTF8"),
      ("RETURN reverse('héllo') AS s", "reverseUTF8"),
      ("RETURN [x IN [1, 2] | x + 1] AS xs", "arrayMap(")] do
      let plan ← elaborateCypher mapping (← parseWire query)
      let sql ← Sql.renderPortable .clickhouse mapping (← compileOptimized ⟨plan, mapping⟩) false
      require ((sql.splitOn fragment).length > 1) s!"missing ClickHouse SQL {fragment}: {sql}"
      require ((sql.splitOn "ARRAY[").length == 1 && (sql.splitOn "UNNEST(").length == 1)
        s!"non-ClickHouse array syntax: {sql}"
    let rejectsCh := fun (query : String) => do
      let plan ← elaborateCypher mapping (← parseWire query)
      let result := Sql.renderPortable .clickhouse mapping (← compileOptimized ⟨plan, mapping⟩) false
      pure (match result with | .error e => e.startsWith "unsupported in ClickHouse:" | .ok _ => false)
    require (← rejectsCh "RETURN localdatetime(null) AS t")
      "ClickHouse rendered a nullable localdatetime array"
    require (← rejectsCh "UNWIND [2024] AS y RETURN date({year: y, month: 2, day: 29}) AS d")
      "ClickHouse emitted a checked dynamic date constructor inside an eager lambda"
    require (← rejectsCh "UNWIND [12] AS h RETURN localtime({hour: h}) AS t")
      "ClickHouse emitted a checked dynamic localtime constructor inside an eager lambda"
    require (← rejectsCh "RETURN [{x: 1}] AS xs")
      "ClickHouse rendered an array with compound elements"
    require (← rejectsCh "RETURN date('1800-01-01') AS d")
      "ClickHouse rendered a date outside its Date32 profile range"
    require (← rejectsCh "RETURN 1 / 2 AS quotient")
      "ClickHouse rendered integer division with an eager runtime error arm"
    require (← rejectsCh "RETURN range(1, 3) AS xs")
      "ClickHouse rendered range with eager runtime error checks"
    require (← rejectsCh "UNWIND [0] AS i RETURN [1, 2][i..2] AS xs")
      "ClickHouse rendered a slice with nullable dynamic bounds"


    require (Sql.Dialect.ofString? "mysql" == some .mysql && Sql.Dialect.mysql.name == "MySQL")
      "MySQL dialect parsing/name"
    let opError (op : Sql.Portable.P String) := (op.run false).run' 0
    require ((match opError (Sql.Portable.joinOf .mysql "[]" ",") with | .error e => e.startsWith "unsupported in MySQL" | .ok _ => false) &&
      (match opError (Sql.Portable.sliceOf .mysql "[]" "1" "1") with | .error e => e.startsWith "unsupported in MySQL" | .ok _ => false) &&
      (match opError (Sql.Portable.indicesOf .mysql "[]") with | .error e => e.startsWith "unsupported in MySQL" | .ok _ => false))
      "MySQL JSON array helpers must reject unsupported list operations instead of emitting placeholder SQL"
    let mysql (query : String) := do
      let plan ← elaborateCypher mapping (← parseWire query)
      Sql.renderPortable .mysql mapping (← compileChosenUnchecked ⟨plan, mapping⟩)
    let sql ← mysql "MATCH (p:Person) RETURN p.id AS id ORDER BY id DESC SKIP 1 LIMIT 2"
    require (sql.contains '`' && (sql.splitOn "LIMIT 2 OFFSET 1").length == 2 &&
      !(sql.splitOn "IS NULL").tail.isEmpty && (sql.splitOn "NULLS FIRST").length == 1 &&
      (sql.splitOn "ARRAY").length == 1)
      "MySQL identifiers, explicit null ordering and paging"
    let sql ← mysql "RETURN 1 + 2 AS n, 'hello' AS s, date('2024-02-29') AS d"
    require ((sql.splitOn "AS SIGNED").length == 3 && (sql.splitOn "USING utf8mb4").length == 2 &&
      (sql.splitOn "DATE '2024-02-29'").length > 1 && (sql.splitOn "JSON_OBJECT('$date'").length == 2 &&
      (sql.splitOn "ARRAY").length == 1)
      "MySQL scalar literals, arithmetic and date literal"
    let sql ← mysql "RETURN true OR false AS b, CASE WHEN true THEN 1 ELSE 2 END AS c"
    require ((sql.splitOn " OR ").length == 2 && (sql.splitOn "CASE WHEN").length == 2)
      "MySQL boolean OR/CASE"
    let sql ← mysql "MATCH (p:Person) RETURN count(*) AS n"
    require ((sql.splitOn "COUNT(*)").length == 2) "MySQL COUNT"
    let sql ← mysql "RETURN 'a' + 'b' AS s, size('é') AS n"
    require ((sql.splitOn "CONCAT(").length == 2 && (sql.splitOn "CHAR_LENGTH(").length == 2)
      "MySQL concatenation and Unicode length"
    let sql ← mysql "RETURN 'é' AS s, 'a ' = 'a' AS same"
    require ((sql.splitOn "CHAR(195, 169 USING utf8mb4)").length == 2 &&
      (sql.splitOn "CAST(").length > 2 && (sql.splitOn "AS BINARY)").length == 3)
      "MySQL UTF-8 byte literals and binary text equality"
    let sql ← mysql "RETURN 'a\\'b\\\\c' AS s"
    require ((sql.splitOn "CHAR(97, 39, 98, 92, 99 USING utf8mb4)").length == 2 &&
      (sql.splitOn "a'b").length == 1)
      "MySQL string literals must not depend on SQL backslash-escape modes"
    let q : Sql.Query := .mk false [(.lit (.int 1), "a`b")] [] [] none [] 3 none
    let sql ← Sql.renderPortable .mysql mapping q
    require ((sql.splitOn "`a``b`").length == 2 &&
      (sql.splitOn "LIMIT 18446744073709551615 OFFSET 3").length == 2)
      "MySQL escaped identifier and offset without limit"
    for query in ["RETURN [1, 2] AS xs", "UNWIND [1, 2] AS x RETURN x",
      "RETURN localdatetime('2024-01-01T12:00:00') AS t",
      "RETURN date('0001-01-01') AS d", "RETURN date('2024-02-29').year AS y",
      "RETURN 1 / 0 AS n", "MATCH (p:Person) RETURN DISTINCT p.name AS name",
      "MATCH (p:Person) RETURN collect(p.id) AS ids",
      "MATCH (p:Person) WITH p.id AS id ORDER BY id RETURN id"] do
      require (match mysql query with | .error e => (e.splitOn "unsupported in MySQL").length > 1 | .ok _ => false)
        s!"MySQL must explicitly reject unsupported query: {query}"
    require (Sql.NativeTemporal.epochPlus .mysql "2" == "DATE_ADD(DATE '1970-01-01', INTERVAL (2) DAY)" &&
      Sql.NativeTemporal.epochDays .mysql "d" == "DATEDIFF(d, DATE '1970-01-01')" &&
      Sql.NativeTemporal.extract .mysql .week "d" == "WEEK(d, 3)")
      "MySQL native calendar primitives"
    for dialect in [Sql.Dialect.duckdb, .trino, .spark] do

      let ast ← parseWire "UNWIND [2024] AS y RETURN date({year: y, week: 9, dayOfWeek: 4}).dayOfQuarter AS d"
      let plan ← elaborateCypher mapping ast
      let sql ← Sql.renderPortable dialect mapping (← compileOptimized ⟨plan, mapping⟩)
      require ((sql.splitOn "CypherError:InvalidArgumentValue").length == 2)
        s!"expected a checked {dialect.name} week date"
      let ast ← parseWire "UNWIND [12] AS h RETURN localtime.truncate('microsecond', localtime({hour: h, minute: 31, second: 14, nanosecond: 645876123})) AS t"
      let sql ← Sql.renderPortable dialect mapping (← compileOptimized ⟨← elaborateCypher mapping ast, mapping⟩)
      require ((sql.splitOn "$localtime").length == 2 && (sql.splitOn "645876123").length > 1)
        s!"expected an exact {dialect.name} local time carried as nanoseconds"
      let rejected := Sql.renderPortable dialect mapping
        (← compileOptimized ⟨← elaborateCypher mapping (← parseWire "UNWIND [1] AS x RETURN duration({days: x}) AS u"), mapping⟩)
      require (match rejected with | .error e => e.startsWith "unsupported in" | .ok _ => false)
        s!"{dialect.name} rendered a function outside its declared profile"
    require (Sql.Dialect.ofString? "spark" == some .spark &&
      Sql.Dialect.ofString? "sparksql" == some .spark && Sql.Dialect.spark.name == "Spark SQL")
      "Spark dialect parsing/name"
    require (!Sql.Dialect.spark.supportsRecursiveCTE && Sql.Dialect.duckdb.supportsRecursiveCTE)
      "Spark recursive CTE capability"
    let recursive : Sql.Query := .mk false [(.lit (.int 1), "x")]
      [.item (.reach "links" ["person_id"] ["employee_id"] "people" ["id"] [.lit (.int 1)])]
      [] none [] 0 none
    require (match Sql.renderPortable .spark mapping recursive with
      | .error e => (e.splitOn "recursive CTE").length > 1
      | .ok _ => false) "Spark must reject recursive CTEs before emitting SQL"
    require ((← Sql.NativeTemporal.typeName .spark (.array .text)) == "ARRAY<STRING>")
      "Spark array type syntax"
    require (Sql.Dialect.spark.finishSql "SELECT 'a''b\\c', \"a`b\"" == "SELECT 'a\\'b\\\\c', `a``b`")
      "Spark quoted tokens must preserve values and escape identifiers"
    let spark := fun (query : String) => do
      let ast ← parseWire query
      Sql.renderPortable .spark mapping (← compileOptimized ⟨← elaborateCypher mapping ast, mapping⟩) false
    for query in [
        "UNWIND [1, 2, 3] AS x RETURN collect(x) AS xs",
        "RETURN [x IN [1, 2] WHERE x > 1 | x + 1] AS xs",
        "RETURN {a: [1, 2], b: 'hello'} AS m",
        "UNWIND [2024] AS y RETURN date({year: y, month: 2, day: 29}) AS d",
        "UNWIND [12] AS h RETURN localdatetime({year: 2024, hour: h, nanosecond: 1}) AS t",
        "RETURN split('a.b.', '.') AS xs, 'abc' STARTS WITH 'a' AS a, 'abc' CONTAINS 'b' AS b",
        "RETURN range(3, 1, -1) AS xs, [1, 2][-1] AS last",
        "RETURN toInteger('1.5') AS i, 1.5 % 1.0 AS r"] do
      let sql ← spark query
      for forbidden in ["ARRAY[", "UNNEST(", "struct_pack(", "AS VARCHAR", "starts_with(", "strpos("] do
        require ((sql.splitOn forbidden).length == 1) s!"Spark emitted {forbidden} in {query}"
    let collected ← spark "UNWIND [3, 1, 2] AS x RETURN collect(x) AS xs"
    require ((collected.splitOn "collect_list(named_struct").length > 1 &&
      (collected.splitOn "array_sort(").length > 1) "Spark collect must preserve input order"
    let checked ← spark "UNWIND [0] AS x RETURN 1 / x AS y"
    require ((checked.splitOn "raise_error('CypherError:DivisionByZero')").length > 1)
      "Spark typed errors"
    let plan ← elaborateCypher mapping (← parseWire "MATCH (n) RETURN DISTINCT n ORDER BY n.name")
    let mapped ← compileMappedResults ⟨plan, mapping⟩
    let sql ← Sql.renderPostgres mapping mapped
    require (mapped.outputNames == ["n"]) "mapped DISTINCT leaked a hidden key or sort column"
    require ((sql.splitOn "SELECT DISTINCT").length == 2 &&
      (sql.splitOn "'$identity'").length > 1)
      "mapped DISTINCT did not preserve identity across node mappings"
    let plan ← elaborateCypher mapping (← parseWire
      "MATCH path = (p:Person)-[:KNOWS*0..2]->(e) RETURN nodes(path) AS vertices")
    let mapped ← compileMappedResults ⟨plan, mapping⟩
    let sql ← Sql.renderPostgres mapping mapped
    require (mapped.outputNames == ["vertices"] && (sql.splitOn "_trails(depth").length > 1 &&
      (sql.splitOn "WITH ORDINALITY AS _items").length > 1)
      "named trails must preserve the start vertex and segment order across mappings"
    let plan ← elaborateCypher mapping (← parseWire
      "MATCH (n) WITH n, n.name AS name ORDER BY name SKIP 1 LIMIT 2 RETURN n AS element")
    let mapped ← compileMappedResults ⟨plan, mapping⟩
    let sql ← Sql.renderPostgres mapping mapped
    require (mapped.outputNames == ["element"] && (sql.splitOn "UNION ALL\n(").length == 2 &&
      (sql.splitOn "LIMIT 2").length == 2 && (sql.splitOn "OFFSET 1").length == 2)
      "ordered WITH did not slice the union across node mappings"
    let plan ← elaborateCypher mapping (← parseWire "RETURN [1] IN [null, [1]] AS found")
    require (!(compileOptimized ⟨plan, mapping⟩).isOk)
      "nested JSONB membership changed the portable IR contract"
    let mapped ← compileMappedResults ⟨plan, mapping⟩
    let sql ← Sql.renderPostgres mapping mapped
    require ((sql.splitOn "jsonb_array_elements").length > 1 && (sql.splitOn "BOOL_OR").length > 1)
      "nested JSONB membership did not preserve three-valued equality"
    let plan ← elaborateCypher mapping (← parseWire
      "UNWIND [[2, 0], [], [1, 9], [1]] AS xs RETURN xs ORDER BY xs")
    let mapped ← compileMappedResults ⟨plan, mapping⟩
    let sql ← Sql.renderPostgres mapping mapped
    require ((sql.splitOn "ARRAY_AGG(ROW").length > 1)
      "nested lists need a lexicographic sort key in PostgreSQL"
    let ast ← parseWire "WITH localtime({hour: 12, nanosecond: 1}) AS t RETURN t, t.nanosecond AS ns"
    let plan ← elaborateCypher mapping ast
    let native ← compileOptimized ⟨plan, mapping⟩
    let exact ← Sql.renderPostgres mapping (exactTemporalProjection mapping ast native)
    require ((exact.splitOn "12:00:00.000000001").length == 2 && (exact.splitOn "1 AS \"ns\"").length == 2)
      "exact temporal transport lost nanoseconds through WITH"
    let ast ← parseWire
      "UNWIND [time('12:00:00.000000002+01:00'), time('12:00:00.000000001Z')] AS t RETURN t ORDER BY t"
    let plan ← elaborateCypher mapping (packExactTemporal mapping ast)
    let packed ← compileMappedResults ⟨plan, mapping⟩
    let sql ← Sql.renderPostgres mapping packed
    require ((sql.splitOn "12:00:00.000000002+01:00").length == 2 &&
      (sql.splitOn "ARRAY_AGG(ROW").length > 1)
      "exact temporal sort lost the offset or nanosecond ordering key"
    let clock ← parseWire "RETURN datetime({date: date(), nanosecond: 1}) AS t"
    let clockPlan ← elaborateCypher mapping clock
    let clockSql ← compileOptimized ⟨clockPlan, mapping⟩
    let runtime ← Sql.renderPostgres mapping (exactTemporalProjection mapping clock clockSql)
    require ((runtime.splitOn "CURRENT_DATE").length > 1 && (runtime.splitOn "$datetime").length == 1)
      "exact temporal transport evaluated a statement clock at compile time"
    let q ← compileText mapping "RETURN [x IN [3, 1, 3] WHERE x > 1 | x * 2] AS xs"
    require ((q.splitOn "WITH ORDINALITY").length == 2) "expected an ordered list comprehension"
    let volatile ← compileText mapping
      "UNWIND range(1, 32) AS i WITH [x IN [1] | rand()] AS xs RETURN count(DISTINCT head(xs)) AS draws"
    require ((volatile.splitOn "PG_COLUMN_SIZE").length > 1)
      "an uncorrelated comprehension reused a volatile draw across input rows"
    let q ← compileText mapping "RETURN 0.0000000000000000141592653589793 AS x"
    require (!((q.splitOn "0.000000::").length > 1)) "floating-point literal lost precision"
    let q ← compileText mapping "RETURN 'a\nb' AS s"
    require ((q.splitOn "'a\nb'").length == 2) "SQL renderer altered newline inside literal"
    let malformed := ["RETURN (", "MATCH (p)-", "RETURN [1,]", "RETURN 1; RETURN 2"]
    for query in malformed do
      require (!(parseWire query).isOk) s!"parser accepted {query}"
    let unicode ← parseFixtureJson "\"\\ud83e\\uddd0\""
    require (unicode == .str "🧐") "JSON Unicode surrogate pair did not round trip"
    let wire := "(map (items (list null true false -7 0.125 \"🧐\\n\\\"\")) (\"with spaces\" (map)))"
    let value ← SExpr.decode wire
    let roundTrip ← SExpr.decode (SExpr.encode value)
    require (roundTrip == value) "S-expression wire values did not round trip"
    for invalid in ["(map (x 1) (x 2))", "(map (x))", "(list 1", "(unknown)", "1 2"] do
      require (!(SExpr.decode invalid).isOk) s!"accepted malformed wire value {invalid}"
    let request := WireValue.mkObj [("op", "scenario"), ("query", ← parseWire
      "UNWIND range(1000000, 2000000) AS i WITH i LIMIT 3000 RETURN sum(i)")]
    let result ← Cypher.specRun request
    let rows ← Cypher.Wire.field result "rows"
    require (rows == toWire [[(3004498500 : Nat)]]) "large-range scenario produced the wrong sum"
    let query ← parseWire "UNWIND [0, 0] AS i RETURN rand() AS a, [x IN [i, i] | rand()] AS b"
    let request := WireValue.mkObj [("query", query), ("seed", toWire (17 : Nat))]
    let result ← Cypher.specRun request
    require ((← Cypher.specRun request) == result) "random stream did not repeat for the same seed"
    let other ← Cypher.specRun (request.setObjVal! "seed" (toWire (18 : Nat)))
    require (other != result) "changing the seed did not change the random stream"
    let .list [.list [.float a, .list [.float b, .float c]],
      .list [.float d, .list [.float e, .float f]]] ←
      Cypher.Wire.field result "rows" >>= Cypher.Wire.value | throw "expected six random floats"
    let draws := [a, b, c, d, e, f]
    require (draws.all (fun x => x >= 0.0 && x < 1.0)) "random draw outside [0, 1)"
    require ((draws.map Float.toBits).eraseDups.length == draws.length)
      "separate evaluations reused a random draw"
    let grouped ← parseWire "UNWIND [0, 0] AS i RETURN rand() AS a, count(*) AS n"
    let ungrouped ← parseWire "UNWIND [0, 0] AS i RETURN rand() AS a, 1 AS n"
    let grouped ← Cypher.specRun (request.setObjVal! "query" grouped)
    let ungrouped ← Cypher.specRun (request.setObjVal! "query" ungrouped)
    require (grouped == ungrouped) "aggregation evaluated random grouping keys twice"
    let query ← parseWire "MERGE (n:N {x: rand()}) RETURN n.x AS x, rand() AS next"
    let merged ← Cypher.specRun (request.setObjVal! "query" query)
    let query ← parseWire "RETURN rand() AS x, rand() AS next"
    let reference ← Cypher.specRun (request.setObjVal! "query" query)
    require (merged == reference) "MERGE evaluated the pattern properties more than once"
    match compileText mapping "MERGE (n:N) ON CREATE SET n:New RETURN n" with
    | .error error => require (error.startsWith "MERGE is a write clause") error
    | .ok _ => throw "read-only lowering accepted MERGE"

/-- Dedicated regression suite for verified optimization passes. -/
def optimizationRegressions : IO Unit := do
  let mapText ← IO.FS.readFile "tests/fixtures/trails.sexp"
  IO.ofExcept do
    let m : Mapping ← SExpr.decode mapText >>= fromWire?
    let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
      fun column => columns.lookup column
    let db : Tables Elaborate.CypherScalar := fun table =>
      match table with
      | "people" => [
          row [("id", .int 1), ("tenant", .int 1), ("display_name", .string "Alice")],
          row [("id", .int 2), ("tenant", .int 1), ("display_name", .string "Bob")],
          row [("id", .int 3), ("tenant", .int 1), ("display_name", .string "Carol")]]
      | "follows" => [
          row [("id", .int 1), ("tenant", .int 1), ("src", .int 1), ("dst", .int 2)],
          row [("id", .int 2), ("tenant", .int 1), ("src", .int 2), ("dst", .int 3)],
          row [("id", .int 3), ("tenant", .int 1), ("src", .int 1), ("dst", .int 1)]]
      | "companies" => [
          row [("id", .int 1), ("name", .string "Acme")],
          row [("id", .int 2), ("name", .string "Other")]]
      | "jobs" => [
          row [("id", .int 1), ("tenant", .int 1), ("person_id", .int 2), ("company_id", .int 1)],
          row [("id", .int 2), ("tenant", .int 1), ("person_id", .int 3), ("company_id", .int 2)],
          row [("id", .int 3), ("tenant", .int 1), ("person_id", .int 1), ("company_id", .int 1)]]
      | _ => []
    let rowsOf (q : Sql.Query) := (Sql.evalQuery db q).map fun r => r.map (·.2)
    -- Equivalence-class constant propagation & contradiction elimination:
    let propQuery := "MATCH (a:Person)-[:FOLLOWS]->(b:Person) WHERE a.id = 1 AND b.id = a.id RETURN b.name AS name"
    let propPlan ← elaborateCypher m (← parseWire propQuery)
    let propRaw ← lowerPlan m propPlan
    let propOpt ← compileChosen ⟨propPlan, m⟩
    let propSql ← Sql.renderPostgres m propOpt
    require ((propSql.splitOn "= 1").length >= 3)
      s!"constant propagation did not expose constant across equivalence class:\n{propSql}"
    require ((rowsOf propOpt).Perm (rowsOf propRaw) && !(rowsOf propOpt).isEmpty)
      "constant-propagated query returned different rows"
    let contraQuery := "MATCH (a:Person) WHERE a.id = 1 AND a.id = 2 RETURN a.name AS name"
    let contraOpt ← compileChosen ⟨← elaborateCypher m (← parseWire contraQuery), m⟩
    let contraSql ← Sql.renderPostgres m contraOpt
    require ((contraSql.splitOn "FALSE").length >= 2)
      s!"contradiction elimination did not short-circuit to FALSE:\n{contraSql}"
    require (Sql.evalQuery db contraOpt == [])
      "contradictory query did not evaluate to empty"
    -- PK-FK join elimination inside LEFT JOIN:
    let optCountQuery := "MATCH (a:Person) OPTIONAL MATCH (a)-[:WORKS_AT]->(c:Company) RETURN a.name AS person, count(c) AS n"
    let optCountPlan ← elaborateCypher m (← parseWire optCountQuery)
    let optCountRaw ← lowerPlan m optCountPlan
    let optCountOpt ← compileChosen ⟨optCountPlan, m⟩
    let optCountSql ← Sql.renderPostgres m optCountOpt
    require ((optCountSql.splitOn "\"companies\"").length == 1)
      s!"LEFT JOIN PK-FK elimination kept redundant companies table:\n{optCountSql}"
    require ((rowsOf optCountOpt).Perm (rowsOf optCountRaw))
      "LEFT JOIN PK-FK elimination changed result rows"
    -- PK self-join elimination:
    let selfJoinQuery := "MATCH (a:Person), (b:Person) WHERE a.id = b.id AND a.tenant = b.tenant RETURN a.name AS aname, b.name AS bname"
    let selfJoinPlan ← elaborateCypher m (← parseWire selfJoinQuery)
    let selfJoinRaw ← lowerPlan m selfJoinPlan
    let selfJoinOpt ← compileChosen ⟨selfJoinPlan, m⟩
    let selfJoinSql ← Sql.renderPostgres m selfJoinOpt
    require ((selfJoinSql.splitOn "\"people\"").length == 2)
      s!"PK self-join elimination kept duplicate people scan:\n{selfJoinSql}"
    require ((rowsOf selfJoinOpt).Perm (rowsOf selfJoinRaw) && !(rowsOf selfJoinOpt).isEmpty)
      "PK self-join elimination changed result rows"
    -- Redundant DISTINCT elimination:
    let distQuery := "MATCH (a:Person) RETURN DISTINCT a.id AS id, a.tenant AS tenant, a.name AS name"
    let distPlan ← elaborateCypher m (← parseWire distQuery)
    let distRaw ← lowerPlan m distPlan
    let distOpt ← compileChosen ⟨distPlan, m⟩
    let distSql ← Sql.renderPostgres m distOpt
    require ((distSql.splitOn "DISTINCT").length == 1)
      s!"redundant DISTINCT on node PK scan was not eliminated:\n{distSql}"
    require ((rowsOf distOpt).Perm (rowsOf distRaw) && !(rowsOf distOpt).isEmpty)
      "redundant DISTINCT elimination changed result rows"
    -- Top-K pushdown into UNION ALL:
    let topKQuery := "MATCH (a:Person) RETURN a.id AS id, a.name AS name UNION ALL MATCH (b:Person) RETURN b.id AS id, b.name AS name"
    let topKInner ← compileChosen ⟨← elaborateCypher m (← parseWire topKQuery), m⟩
    let topKWrapped : Sql.Query :=
      .mk false [(.col 0 0 "id", "id"), (.col 0 0 "name", "name")]
        [.item (.derived topKInner)] [] none [(0, .desc, .last)] 0 (some 2)
    let topKPushed := Sql.unionTopK topKWrapped
    let topKSql ← Sql.renderPostgres m topKPushed
    require ((topKSql.splitOn "LIMIT 2").length >= 4)
      s!"Top-K pushdown did not push LIMIT 2 into both UNION ALL branches:\n{topKSql}"
    require (Sql.evalQuery db topKPushed == Sql.evalQuery db topKWrapped)
      "Top-K pushdown into UNION ALL changed result rows"
    -- Pattern comprehension decorrelation:
    let compQuery := "MATCH (a:Person) RETURN a.name AS person, [(a)-[:FOLLOWS]->(b:Person) | b.name] AS friends"
    let compPlan ← elaborateCypher m (← parseWire compQuery)
    let compRaw ← lowerPlan m compPlan
    let compOpt ← compileChosen ⟨compPlan, m⟩
    let compSql ← Sql.renderPostgres m compOpt
    require ((compSql.splitOn "LEFT OUTER JOIN").length >= 2 && (compSql.splitOn "GROUP BY").length >= 2)
      s!"pattern comprehension was not decorrelated into grouped LEFT JOIN:\n{compSql}"
    require ((rowsOf compOpt).Perm (rowsOf compRaw) && !(rowsOf compOpt).isEmpty)
      "decorrelated pattern comprehension returned different rows"
    -- Late materialization out of WITH RECURSIVE loops:
    let lateTrailQuery := "MATCH (a:Person)-[:FOLLOWS*1..]->(b:Person) WHERE a.id = 1 RETURN b.name AS name"
    let lateTrailOpt ← compileChosen ⟨← elaborateCypher m (← parseWire lateTrailQuery), m⟩
    let lateTrailSql ← Sql.renderPostgres m lateTrailOpt
    let unionPart := (lateTrailSql.splitOn "UNION ALL").getD 1 ""
    let recBody := (unionPart.splitOn ")").getD 0 ""
    require ((recBody.splitOn "\"people\"").length == 1)
      s!"WITH RECURSIVE step still joined people inside loop:\n{lateTrailSql}"
    let lateReachQuery := "MATCH (a:Person), (b:Person) WHERE (a)-[:FOLLOWS*]->(b) RETURN a.id AS a, b.id AS b"
    let lateReachOpt ← compileChosen ⟨← elaborateCypher m (← parseWire lateReachQuery), m⟩
    let lateReachSql ← Sql.renderPostgres m lateReachOpt
    let reachPart := (lateReachSql.splitOn "WITH RECURSIVE").getD 1 ""
    require ((reachPart.splitOn "\"people\"").length == 1)
      s!"reach CTE still joined people table:\n{lateReachSql}"
    -- Deduplicated reachability beyond key-only EXISTS:
    -- 1) Filtered EXISTS reading non-key target property:
    let filtExistsQuery := "MATCH (a:Person) WHERE EXISTS { MATCH (a)-[:FOLLOWS*1..]->(b:Person) WHERE b.name = 'Bob' } RETURN a.id AS id"
    let filtExistsPlan ← elaborateCypher m (← parseWire filtExistsQuery)
    let filtExistsRaw ← lowerPlan m filtExistsPlan
    let filtExistsOpt ← compileChosen ⟨filtExistsPlan, m⟩
    let filtExistsSql ← Sql.renderPostgres m filtExistsOpt
    require ((filtExistsSql.splitOn "WITH RECURSIVE \"__reach\"").length >= 2 &&
      (filtExistsSql.splitOn "_visited").length == 1)
      s!"filtered EXISTS did not rewrite to deduplicated reachability:\n{filtExistsSql}"
    require ((rowsOf filtExistsOpt).Perm (rowsOf filtExistsRaw))
      "filtered EXISTS reachability changed result rows"
    -- 2) *0.. EXISTS:
    let zeroExistsQuery := "MATCH (a:Person) WHERE EXISTS { MATCH (a)-[:FOLLOWS*0..]->(b:Person) WHERE b.id = 2 } RETURN a.id AS id"
    let zeroExistsPlan ← elaborateCypher m (← parseWire zeroExistsQuery)
    let zeroExistsRaw ← lowerPlan m zeroExistsPlan
    let zeroExistsOpt ← compileChosen ⟨zeroExistsPlan, m⟩
    let zeroExistsSql ← Sql.renderPostgres m zeroExistsOpt
    require ((zeroExistsSql.splitOn "WITH RECURSIVE \"__reach\"").length >= 2 &&
      (zeroExistsSql.splitOn "_visited").length == 1)
      s!"*0.. EXISTS did not rewrite to deduplicated reachability:\n{zeroExistsSql}"
    require ((rowsOf zeroExistsOpt).Perm (rowsOf zeroExistsRaw))
      "*0.. EXISTS reachability changed result rows"
    -- 3) COUNT(DISTINCT ...) over *1..:
    let cntDistQuery := "MATCH (a:Person)-[:FOLLOWS*1..]->(b:Person) WHERE a.id = 1 RETURN count(DISTINCT b.id) AS cnt"
    let cntDistPlan ← elaborateCypher m (← parseWire cntDistQuery)
    let cntDistRaw ← lowerPlan m cntDistPlan
    let cntDistOpt ← compileChosen ⟨cntDistPlan, m⟩
    let cntDistSql ← Sql.renderPostgres m cntDistOpt
    require ((cntDistSql.splitOn "WITH RECURSIVE \"__reach\"").length >= 2 &&
      (cntDistSql.splitOn "_visited").length == 1)
      s!"COUNT(DISTINCT) over *1.. did not rewrite to deduplicated reachability:\n{cntDistSql}"
    require (Sql.evalQuery db cntDistOpt == Sql.evalQuery db cntDistRaw)
      "COUNT(DISTINCT) reachability changed result rows"
    -- 4) RETURN DISTINCT over *1.. (with non-key column):
    let retDistQuery := "MATCH (a:Person)-[:FOLLOWS*1..]->(b:Person) WHERE a.id = 1 RETURN DISTINCT b.id AS id, b.name AS name"
    let retDistPlan ← elaborateCypher m (← parseWire retDistQuery)
    let retDistRaw ← lowerPlan m retDistPlan
    let retDistOpt ← compileChosen ⟨retDistPlan, m⟩
    let retDistSql ← Sql.renderPostgres m retDistOpt
    require ((retDistSql.splitOn "WITH RECURSIVE \"__reach\"").length >= 2 &&
      (retDistSql.splitOn "_visited").length == 1)
      s!"RETURN DISTINCT over *1.. did not rewrite to deduplicated reachability:\n{retDistSql}"
    require ((rowsOf retDistOpt).Perm (rowsOf retDistRaw))
      "RETURN DISTINCT reachability changed result rows"
    -- Target-seeded (reverse) magic recursion for unbounded trails with target filter:
    let revMagicQuery := "MATCH (a:Person)-[:FOLLOWS*1..]->(b:Person) WHERE b.name = 'Bob' RETURN a.name AS a, b.name AS b"
    let revMagicPlan ← elaborateCypher m (← parseWire revMagicQuery)
    let revMagicRaw ← lowerPlan m revMagicPlan
    let revMagicOpt ← compileChosen ⟨revMagicPlan, m⟩
    let revMagicSql ← Sql.renderPostgres m revMagicOpt
    let magicSeedPart := (revMagicSql.splitOn "AS \"_m\"").getD 0 ""
    require ((magicSeedPart.splitOn "'Bob'").length >= 2)
      s!"reverse magic recursion did not push target filter into magic seed:\n{revMagicSql}"
    require ((rowsOf revMagicOpt).Perm (rowsOf revMagicRaw))
      "reverse magic recursion changed result rows"

def derivedFlattenRegressions : IO Unit := do
  let mapText ← IO.FS.readFile "tests/fixtures/trails.sexp"
  IO.ofExcept do
    let m : Mapping ← SExpr.decode mapText >>= fromWire?
    let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
      fun column => columns.lookup column
    let db : Tables Elaborate.CypherScalar := fun table =>
      match table with
      | "people" => [
          row [("id", .int 1), ("tenant", .int 1), ("display_name", .string "Alice")],
          row [("id", .int 2), ("tenant", .int 1), ("display_name", .string "Bob")],
          row [("id", .int 3), ("tenant", .int 1), ("display_name", .string "Carol")]]
      | "follows" => [
          row [("id", .int 10), ("tenant", .int 1), ("src", .int 1), ("dst", .int 2)],
          row [("id", .int 11), ("tenant", .int 1), ("src", .int 2), ("dst", .int 3)],
          row [("id", .int 12), ("tenant", .int 1), ("src", .int 3), ("dst", .int 1)]]
      | _ => []
    let rowsOf (q : Sql.Query) := Sql.evalQuery db q
    -- 1) Plain WITH derived table flattened into enclosing SELECT:
    let flatWithQuery := "MATCH (a:Person)-[:FOLLOWS]->(b:Person) WITH a, b WHERE b.name = 'Bob' RETURN a.name AS a"
    let flatWithPlan ← elaborateCypher m (← parseWire flatWithQuery)
    let flatWithRaw ← lowerPlan m flatWithPlan
    let flatWithOpt ← compileChosen ⟨flatWithPlan, m⟩
    let flatWithSql ← Sql.renderPostgres m flatWithOpt
    require ((flatWithSql.splitOn "SELECT").length == 2)
      s!"plain WITH derived table was not flattened:\n{flatWithSql}"
    require ((rowsOf flatWithOpt).Perm (rowsOf flatWithRaw))
      "plain WITH flattening changed result rows"
    -- 2) GROUP BY key predicate pushed below GROUP BY barrier:
    let grpPushQuery := "MATCH (a:Person)-[:FOLLOWS]->(b:Person) WITH b, count(a) AS cnt WHERE b.name = 'Bob' AND cnt > 0 RETURN b.name AS name, cnt"
    let grpPushPlan ← elaborateCypher m (← parseWire grpPushQuery)
    let grpPushRaw ← lowerPlan m grpPushPlan
    let grpPushOpt ← compileChosen ⟨grpPushPlan, m⟩
    let grpPushSql ← Sql.renderPostgres m grpPushOpt
    let beforeGrp := (grpPushSql.splitOn "GROUP BY").getD 0 ""
    require ((beforeGrp.splitOn "'Bob'").length >= 2)
      s!"GROUP BY key filter was not pushed below GROUP BY:\n{grpPushSql}"
    require ((rowsOf grpPushOpt).Perm (rowsOf grpPushRaw))
      "GROUP BY predicate pushdown changed result rows"
    -- 3) DISTINCT predicate pushed below DISTINCT barrier:
    let distPushQuery := "MATCH (a:Person)-[:FOLLOWS]->(b:Person) WITH DISTINCT b WHERE b.name = 'Bob' RETURN b.id AS id"
    let distPushPlan ← elaborateCypher m (← parseWire distPushQuery)
    let distPushRaw ← lowerPlan m distPushPlan
    let distPushOpt ← compileChosen ⟨distPushPlan, m⟩
    let distPushSql ← Sql.renderPostgres m distPushOpt
    let beforeAs := (distPushSql.splitOn ") AS \"t0_0\"").getD 0 ""
    require ((beforeAs.splitOn "'Bob'").length >= 2)
      s!"DISTINCT filter was not pushed below DISTINCT:\n{distPushSql}"
    require ((rowsOf distPushOpt).Perm (rowsOf distPushRaw))
      "DISTINCT predicate pushdown changed result rows"

def columnPruneRegressions : IO Unit := do
  let mapText ← IO.FS.readFile "tests/fixtures/trails.sexp"
  IO.ofExcept do
    let m : Mapping ← SExpr.decode mapText >>= fromWire?
    let row (columns : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
      fun column => columns.lookup column
    let db : Tables Elaborate.CypherScalar := fun table =>
      match table with
      | "people" => [
          row [("id", .int 1), ("tenant", .int 1), ("display_name", .string "Alice")],
          row [("id", .int 2), ("tenant", .int 1), ("display_name", .string "Bob")],
          row [("id", .int 3), ("tenant", .int 1), ("display_name", .string "Carol")]]
      | "follows" => [
          row [("id", .int 10), ("tenant", .int 1), ("src", .int 1), ("dst", .int 2)],
          row [("id", .int 11), ("tenant", .int 1), ("src", .int 1), ("dst", .int 3)],
          row [("id", .int 12), ("tenant", .int 1), ("src", .int 2), ("dst", .int 3)]]
      | _ => []
    let rowsOf (q : Sql.Query) := Sql.evalQuery db q
    -- 1) Derived-table column pruning + PK GROUP BY minimization:
    let pruneQuery := "MATCH (a:Person)-[:FOLLOWS]->(b:Person) WITH a, count(b) AS cnt WHERE cnt > 0 RETURN a.id AS id, cnt"
    let prunePlan ← elaborateCypher m (← parseWire pruneQuery)
    let pruneRaw ← lowerPlan m prunePlan
    let pruneOpt ← compileChosen ⟨prunePlan, m⟩
    let pruneSql ← Sql.renderPostgres m pruneOpt
    require ((pruneSql.splitOn "display_name").length == 1)
      s!"unused column display_name was not pruned from derived table / GROUP BY:\n{pruneSql}"
    require ((rowsOf pruneOpt).Perm (rowsOf pruneRaw))
      "column pruning / PK GROUP BY minimization changed result rows"
    -- 2) Eager aggregation: aggregate follows before joining people on PK:
    let eagerQuery := "MATCH (a:Person)-[:FOLLOWS]->(b:Person) WITH a, count(b) AS degree RETURN a.name AS name, degree"
    let eagerPlan ← elaborateCypher m (← parseWire eagerQuery)
    let eagerRaw ← lowerPlan m eagerPlan
    let eagerOpt ← compileChosen ⟨eagerPlan, m⟩
    let eagerSql ← Sql.renderPostgres m eagerOpt
    let innerPart := (eagerSql.splitOn ") AS \"t0_0\"").getD 0 ""
    require ((innerPart.splitOn "\"follows\"").length >= 2 &&
      (innerPart.splitOn "\"people\"").length == 1 &&
      (innerPart.splitOn "GROUP BY").length >= 2)
      s!"eager aggregation did not aggregate follows before joining people:\n{eagerSql}"
    require ((rowsOf eagerOpt).Perm (rowsOf eagerRaw))
      "eager aggregation changed result rows"

def main : IO Unit := do
  let parser ← fixtures "tests/golden/parser.jsonl"
  for fixture in parser do
    IO.ofExcept (checkParser fixture)
  let compiler ← fixtures "tests/golden/compile.jsonl"
  let mut compiled := 0
  for fixture in compiler do
    if ← checkCompile fixture then compiled := compiled + 1
  sqliteRegressions
  regressions
  reachRegressions
  shapeRegressions
  statisticsRegressions
  optimizationRegressions
  derivedFlattenRegressions
  columnPruneRegressions
  IO.println s!"Passed {parser.length} parser fixtures and {compiled} compilation fixtures"
