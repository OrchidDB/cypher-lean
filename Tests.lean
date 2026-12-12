import CypherLean
import CypherLean.MappedResults
import CypherLean.TemporalResults
import CypherLean.Sparql.Eval

open CypherLean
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

private partial def skipWs : List Char → List Char
  | c :: cs => if c == ' ' || c == '\t' || c == '\n' || c == '\r' then skipWs cs else c :: cs
  | [] => []

private partial def parseJsonStr (cs : List Char) (acc : String := "") :
    Except String (String × List Char) :=
  match cs with
  | '"' :: rest => .ok (acc, rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: rest =>
    match do surrogatePair (← hexCode [a,b,c,d]) (← hexCode [e,f,g,h]) with
    | some ch => parseJsonStr rest (acc.push ch)
    | none =>
      match hexCode [a,b,c,d] with
      | some n => parseJsonStr ('\\' :: 'u' :: e :: f :: g :: h :: rest) (acc.push (Char.ofNat n))
      | none => .error "invalid \\u escape"
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    match hexCode [a,b,c,d] with
    | some n => parseJsonStr rest (acc.push (Char.ofNat n))
    | none => .error "invalid \\u escape"
  | '\\' :: '"' :: rest => parseJsonStr rest (acc.push '"')
  | '\\' :: '\\' :: rest => parseJsonStr rest (acc.push '\\')
  | '\\' :: '/' :: rest => parseJsonStr rest (acc.push '/')
  | '\\' :: 'b' :: rest => parseJsonStr rest (acc.push (Char.ofNat 8))
  | '\\' :: 'f' :: rest => parseJsonStr rest (acc.push (Char.ofNat 12))
  | '\\' :: 'n' :: rest => parseJsonStr rest (acc.push '\n')
  | '\\' :: 'r' :: rest => parseJsonStr rest (acc.push '\r')
  | '\\' :: 't' :: rest => parseJsonStr rest (acc.push '\t')
  | c :: rest => parseJsonStr rest (acc.push c)
  | [] => .error "unterminated JSON string"

private def takeDigits : List Char → String × List Char
  | c :: cs =>
    if c.isDigit then
      let (s, rest) := takeDigits cs
      (String.mk (c :: s.toList), rest)
    else ("", c :: cs)
  | [] => ("", [])

private def parseJsonNum (cs : List Char) : Except String (WireNumber × List Char) := do
  let (neg, cs) := match cs with | '-' :: rest => (true, rest) | _ => (false, cs)
  let (intPart, cs) := takeDigits cs
  if intPart.isEmpty then throw "invalid JSON number"
  let (fracPart, cs) := match cs with
    | '.' :: rest => takeDigits rest
    | _ => ("", cs)
  let (expVal, cs) := match cs with
    | 'e' :: rest | 'E' :: rest =>
      let (eneg, rest) := match rest with
        | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
      let (ed, rest) := takeDigits rest
      let e := ed.toNat?.getD 0
      (if eneg then -(e : Int) else (e : Int), rest)
    | _ => (0, cs)
  let digits := intPart ++ fracPart
  let some m := digits.toNat? | throw s!"invalid JSON digits: {digits}"
  let mant : Int := if neg then -(m : Int) else (m : Int)
  let expInt : Int := expVal - (fracPart.length : Int)
  if expInt ≥ 0 then
    let factor : Int := (10 : Nat) ^ expInt.toNat
    .ok (⟨mant * factor, 0⟩, cs)
  else
    .ok (⟨mant, (-expInt).toNat⟩, cs)

mutual
private partial def parseJsonVal (cs : List Char) : Except String (WireValue × List Char) :=
  match skipWs cs with
  | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.null, rest)
  | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.bool true, rest)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.bool false, rest)
  | '"' :: rest => do let (s, r) ← parseJsonStr rest; .ok (.str s, r)
  | '[' :: rest => parseJsonArr (skipWs rest) #[]
  | '{' :: rest => parseJsonObj (skipWs rest) []
  | c :: rest =>
    if c == '-' || c.isDigit then do
      let (n, r) ← parseJsonNum (c :: rest)
      .ok (.num n, r)
    else .error s!"unexpected JSON char '{c}'"
  | [] => .error "unexpected end of JSON"

private partial def parseJsonArr (cs : List Char) (acc : Array WireValue) :
    Except String (WireValue × List Char) :=
  match cs with
  | ']' :: rest => .ok (.arr acc, rest)
  | _ => do
    let (v, rest) ← parseJsonVal cs
    let acc := acc.push v
    match skipWs rest with
    | ',' :: r => parseJsonArr (skipWs r) acc
    | ']' :: r => .ok (.arr acc, r)
    | _ => .error "expected ',' or ']' in JSON array"

private partial def parseJsonObj (cs : List Char) (acc : List (String × WireValue)) :
    Except String (WireValue × List Char) :=
  match cs with
  | '}' :: rest => .ok (WireValue.mkObj acc.reverse, rest)
  | '"' :: rest => do
    let (k, r1) ← parseJsonStr rest
    let ':' :: r2 := skipWs r1 | throw "expected ':' in JSON object"
    let (v, r3) ← parseJsonVal r2
    let acc := (k, v) :: acc
    match skipWs r3 with
    | ',' :: r4 => parseJsonObj (skipWs r4) acc
    | '}' :: r4 => .ok (WireValue.mkObj acc.reverse, r4)
    | _ => .error "expected ',' or '}' in JSON object"
  | _ => .error "expected string key or '}' in JSON object"
end

private def parseFixtureJson (text : String) : Except String WireValue := do
  let (v, rest) ← parseJsonVal text.toList
  if (skipWs rest).isEmpty then .ok v else .error "trailing characters in JSON"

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
      tables := [{ name := "f", columns := [⟨"arg", .int64, false, none⟩] }]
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
    do
      let pwPlan ← elaborateCypher mapping (← parseWire "MATCH (p:Person) WHERE p.id = 1 AND p.name CONTAINS 'a' RETURN p.name AS n")
      let pwSql ← Sql.renderPortable .clickhouse mapping (← compileOptimized ⟨pwPlan, mapping⟩) false
      require ((pwSql.splitOn "PREWHERE ").length > 1)
        s!"expected ClickHouse PREWHERE staging for single-table filter: {pwSql}"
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
    let sql ← mysql "MATCH (p:Person) RETURN p.id = 1 OR p.id = 2 AS b, CASE WHEN p.id = 1 THEN 1 ELSE 2 END AS c"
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

def partialMaterializationRegressions : IO Unit := do
  IO.ofExcept do
    let m : Mapping := {
      nodes := [], edges := [], computed := []
      tables := [
        { name := "orders"
          columns := [
            ⟨"order_id", .int64, false, none⟩,
            ⟨"user_id", .int64, false, none⟩,
            ⟨"amount", .int64, false, none⟩,
            ⟨"event_time", .timestamp, false, none⟩
          ]
          stream := some {
            kind := .appendStream
            primaryKey := ["order_id"]
            watermark := some { column := "event_time", outOfOrdernessMs := 5000 }
          } },
        { name := "users"
          columns := [
            ⟨"id", .int64, false, none⟩,
            ⟨"name", .text, false, none⟩,
            ⟨"updated_at", .timestamp, false, none⟩
          ]
          stream := some {
            kind := .versionedTable
            primaryKey := ["id"]
            watermark := some { column := "updated_at", outOfOrdernessMs := 0 }
          } },
        { name := "clicks"
          columns := [
            ⟨"click_id", .int64, false, none⟩,
            ⟨"user_id", .int64, false, none⟩,
            ⟨"click_time", .timestamp, false, none⟩
          ]
          stream := some {
            kind := .appendStream
            primaryKey := ["click_id"]
            watermark := some { column := "click_time", outOfOrdernessMs := 1000 }
          } },
        { name := "regions"
          columns := [
            ⟨"user_id", .int64, false, none⟩,
            ⟨"region", .text, false, none⟩
          ]
          stream := some { kind := .static } },
        { name := "user_updates"
          columns := [
            ⟨"id", .int64, false, none⟩,
            ⟨"name", .text, false, none⟩,
            ⟨"updated_at", .timestamp, false, none⟩
          ]
          stream := some {
            kind := .appendStream
            primaryKey := ["id"]
            watermark := some { column := "updated_at", outOfOrdernessMs := 0 }
          } }
      ]
    }
    let row (cols : List (String × Elaborate.CypherScalar)) : Row Elaborate.CypherScalar :=
      fun c => cols.lookup c
    let tsOf : Option Elaborate.CypherScalar → Option Int
      | some (.int i) => some i
      | _ => none
    let db : Tables Elaborate.CypherScalar := fun tbl =>
      match tbl with
      | "orders" => [
          row [("order_id", .int 101), ("user_id", .int 1), ("amount", .int 50), ("event_time", .int 10000)],
          row [("order_id", .int 102), ("user_id", .int 1), ("amount", .int 70), ("event_time", .int 20000)],
          row [("order_id", .int 103), ("user_id", .int 2), ("amount", .int 40), ("event_time", .int 70000)],
          row [("order_id", .int 104), ("user_id", .int 1), ("amount", .int 30), ("event_time", .int 80000)]
        ]
      | "users" => [
          row [("id", .int 1), ("name", .string "Alice"), ("updated_at", .int 0)],
          row [("id", .int 2), ("name", .string "Bob"), ("updated_at", .int 0)]
        ]
      | "clicks" => [
          row [("click_id", .int 1), ("user_id", .int 1), ("click_time", .int 15000)],
          row [("click_id", .int 2), ("user_id", .int 2), ("click_time", .int 75000)]
        ]
      | "regions" => [
          row [("user_id", .int 1), ("region", .string "US")],
          row [("user_id", .int 2), ("region", .string "EU")]
        ]
      | "user_updates" => [
          row [("id", .int 1), ("name", .string "Alice_v1"), ("updated_at", .int 0)],
          row [("id", .int 2), ("name", .string "Bob_v1"), ("updated_at", .int 0)],
          row [("id", .int 1), ("name", .string "Alice_v2"), ("updated_at", .int 50000)]
        ]
      | _ => []

    -- 1) Stream × Versioned Table → Event-Time Temporal Join (FOR SYSTEM_TIME AS OF)
    --    User only selects `users.name` and `orders.amount`, but Flink sink also carries
    --    `order_id` (PK) and `event_time` (ROWTIME)!
    let qTemporal : Sql.Select :=
      .mk false
        [(.col 0 1 "name", "user_name"), (.col 0 0 "amount", "amount")]
        [.item (.table "orders"), .item (.table "users")]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "id"),
         .cmp .gt (.col 0 0 "amount") (.lit (.int 35))]
        none [] 0 none
    let spTemporal := Materialize.splitSelect { sinkTable := "mat_order_users" } m qTemporal
    let rendTemporal ← Materialize.renderSplitPlan m spTemporal
    let flinkIns1 := rendTemporal.flinkInsertSQL.getD ""
    let flinkDdl1 := rendTemporal.flinkSinkDDL.getD ""
    require ((flinkIns1.splitOn "FOR SYSTEM_TIME AS OF `p`.`event_time`").length >= 2)
      s!"expected event-time temporal join in Flink SQL:\n{flinkIns1}"
    require ((flinkDdl1.splitOn "`order_id`").length >= 2 &&
      (flinkDdl1.splitOn "`event_time`").length >= 2 &&
      (flinkDdl1.splitOn "PRIMARY KEY (`order_id`) NOT ENFORCED").length >= 2)
      s!"expected synthesized PK & event_time in Flink sink DDL:\n{flinkDdl1}"
    let resTemporal := Materialize.evalSplitAt m db tsOf none spTemporal
    let batchTemporal := Sql.evalQuery db qTemporal
    require (resTemporal == batchTemporal)
      s!"temporal join split mismatch: got {resTemporal.length} rows vs batch {batchTemporal.length}"

    -- 2) Stream × Stream Join (`orders` × `clicks`) → Avoided in Flink, pushed to Postgres!
    let qStreamStream : Sql.Select :=
      .mk false
        [(.col 0 0 "order_id", "oid"), (.col 0 1 "click_id", "cid")]
        [.item (.table "orders"), .item (.table "clicks")]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "user_id"),
         .cmp .ge (.col 0 0 "amount") (.lit (.int 50))]
        none [] 0 none
    let spSS := Materialize.splitSelect { sinkTable := "mat_orders_only" } m qStreamStream
    let rendSS ← Materialize.renderSplitPlan m spSS
    let flinkIns2 := rendSS.flinkInsertSQL.getD ""
    require ((flinkIns2.splitOn "clicks").length == 1)
      s!"stream-to-stream join should NOT appear in Flink SQL:\n{flinkIns2}"
    require ((rendSS.postgresQuerySQL.splitOn "\"clicks\"").length >= 2 &&
      (rendSS.postgresQuerySQL.splitOn "\"mat_orders_only\"").length >= 2)
      s!"residual Postgres query should join mat_orders_only with clicks:\n{rendSS.postgresQuerySQL}"
    require (Materialize.evalSplitAt m db tsOf none spSS == Sql.evalQuery db qStreamStream)
      "stream-to-stream pushdown split did not match batch result"

    -- 3) Tumbling-Window Pre-Aggregation (`TABLE(TUMBLE(...))`) + Postgres Rollup + Watermark Lag!
    --    Windows of 60_000 ms: [0, 60000) has orders 101, 102 (user 1: 2 orders, sum 120);
    --    [60000, 120000) has orders 103 (user 2: 1 order, sum 40) and 104 (user 1: 1 order, sum 30).
    let qTumble : Sql.Select :=
      .mk false
        [(.col 0 0 "user_id", "uid"), (.countStar, "cnt"), (.agg .sum (.col 0 0 "amount"), "total")]
        [.item (.table "orders")]
        []
        (some [.col 0 0 "user_id"])
        [(0, .asc, .last)] 0 none
    let spTumble := Materialize.splitSelect
      { sinkTable := "mat_orders_tumble", tumbleWindowMs := some 60000 } m qTumble
    let rendTumble ← Materialize.renderSplitPlan m spTumble
    let flinkIns3 := rendTumble.flinkInsertSQL.getD ""
    let flinkDdl3 := rendTumble.flinkSinkDDL.getD ""
    require ((flinkIns3.splitOn "TABLE(TUMBLE(").length >= 2 &&
      (flinkIns3.splitOn "DESCRIPTOR(`event_time`)").length >= 2)
      s!"expected TUMBLE window TVF in Flink SQL:\n{flinkIns3}"
    require ((flinkDdl3.splitOn "PRIMARY KEY (`window_start`, `window_end`, `__g_0`) NOT ENFORCED").length >= 2)
      s!"expected window PK in tumble sink DDL:\n{flinkDdl3}"
    -- At finite watermark w = 60000: only window [0, 60000) has closed, NOT yet equal to batch!
    let atW60 := Materialize.evalSplitAt m db tsOf (some 60000) spTumble
    let batchTumble := Sql.evalQuery db qTumble
    require (atW60 != batchTumble)
      "expected tumble window at watermark 60000 to lag behind batch (second window still open)"
    -- Once watermark advances to w = 120000 (past all window ends), matches quiescent & batch!
    let atW120 := Materialize.evalSplitAt m db tsOf (some 120000) spTumble
    let atQuiescent := Materialize.evalSplitAt m db tsOf none spTumble
    require (atW120 == atQuiescent && atW120 == batchTumble)
      "expected tumble window + Postgres rollup to equal batch once watermark reaches 120000"

    -- 4) Static Flink validator rejects stream-to-stream temporal join!
    let badSSJoin : Materialize.FlinkPlan :=
      .temporalJoin false (.scan "orders") "clicks" "event_time"
        [.col 0 0 "user_id"] ["click_id"] [] [("order_id", "order_id")] [("click_id", "click_id")]
    require (!(badSSJoin.inferMeta m).isOk)
      "Flink inferMeta should reject temporalJoin against an appendStream (stream-to-stream join)"

    -- 5) Multi-Query Optimization: 4 queries → 1 unified Flink DAG!
    --    Q1 & Q2: filtered `orders ⋈ users` with different predicates (`> 35` vs `>= 60`) & projections
    --             → merged into ONE disjunctive-filter sink (`> 35 OR >= 60`) + per-query Postgres WHERE!
    --    Q3 & Q4: 60s tumble-window `COUNT(*)` and `SUM(amount)` over `orders ⋈ users`
    --             → merged into ONE tumble-window sink computing both aggregates!
    --    Shared `orders ⋈ users` temporal join has fan-out ≥ 2 → emitted as `CREATE TEMPORARY VIEW`!
    let qMq1 : Sql.Select := qTemporal
    let qMq2 : Sql.Select :=
      .mk false
        [(.col 0 0 "order_id", "oid"), (.col 0 1 "name", "user_name")]
        [.item (.table "orders"), .item (.table "users")]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "id"),
         .cmp .ge (.col 0 0 "amount") (.lit (.int 60))]
        none [] 0 none
    let qMq3 : Sql.Select :=
      .mk false
        [(.col 0 0 "user_id", "uid"), (.countStar, "cnt")]
        [.item (.table "orders"), .item (.table "users")]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "id")]
        (some [.col 0 0 "user_id"])
        [(0, .asc, .last)] 0 none
    let qMq4 : Sql.Select :=
      .mk false
        [(.col 0 0 "user_id", "uid"), (.agg .sum (.col 0 0 "amount"), "total")]
        [.item (.table "orders"), .item (.table "users")]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "id")]
        (some [.col 0 0 "user_id"])
        [(0, .asc, .last)] 0 none
    let multiQueries := [qMq1, qMq2, qMq3, qMq4]
    let mp := Materialize.compileMultiQuery
      { sinkPrefix := "mat_mq_", tumbleWindowMs := some 60000, mergeDisjunctiveFilters := true }
      m multiQueries
    require (mp.dag.sinks.length == 2)
      s!"expected 4 queries to coalesce into 2 shared Flink sinks, got {mp.dag.sinks.length}"
    let rendMq ← Materialize.renderMultiSplitPlan m mp
    require (!rendMq.flinkViewDDLs.isEmpty)
      "expected at least one shared CREATE TEMPORARY VIEW for the common temporal-join subplan"
    let stmtSet := rendMq.flinkStatementSet.getD ""
    require ((stmtSet.splitOn "BEGIN STATEMENT SET;").length >= 2 &&
      (stmtSet.splitOn "END;").length >= 2)
      s!"expected unified BEGIN STATEMENT SET ... END; block:\n{stmtSet}"
    -- At watermark w = 60000: Q1 & Q2 match batch immediately, Q3 & Q4 lag (2nd window open).
    let resAt60 := Materialize.evalMultiSplitAt m db tsOf (some 60000) mp
    let batchAll := multiQueries.map (Sql.evalQuery db)
    require (resAt60[0]? == batchAll[0]? && resAt60[1]? == batchAll[1]?)
      "expected non-windowed multi-query results Q1 & Q2 to match batch at watermark 60000"
    require (resAt60[2]? != batchAll[2]? && resAt60[3]? != batchAll[3]?)
      "expected tumble-window multi-query results Q3 & Q4 to lag at watermark 60000"
    -- At watermark w = 120000 (and quiescent): ALL 4 queries match batch exactly!
    let resAt120 := Materialize.evalMultiSplitAt m db tsOf (some 120000) mp
    let resQuiescent := Materialize.evalMultiSplitAt m db tsOf none mp
    require (resAt120 == resQuiescent && resAt120 == batchAll)
      "expected all 4 queries in the unified Flink DAG to match batch once watermark reaches 120000"

    -- 6) DISTINCT on append-only stream (`user_updates`) → Flink Deduplicated Versioned View
    --    → Event-Time Temporal Join (`FOR SYSTEM_TIME AS OF`):
    --    Order 101 (t=10000) must get Alice_v1 (t=0); Order 104 (t=80000) must get Alice_v2 (t=50000)!
    let distinctUsersSub : Sql.Select :=
      .mk true
        [(.col 0 0 "id", "id"), (.col 0 0 "name", "name"), (.col 0 0 "updated_at", "updated_at")]
        [.item (.table "user_updates")] [] none [] 0 none
    let qDedupTemporal : Sql.Select :=
      .mk false
        [(.col 0 0 "order_id", "oid"), (.col 0 1 "name", "user_name")]
        [.item (.table "orders"), .item (.derived distinctUsersSub)]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "id")]
        none [(0, .asc, .last)] 0 none
    let mpDedup := Materialize.compileMultiQuery { sinkPrefix := "mat_dedup_" } m [qDedupTemporal]
    let rendDedup ← Materialize.renderMultiSplitPlan m mpDedup
    let allDedupViews := String.intercalate "\n" rendDedup.flinkViewDDLs
    let dedupStmt := rendDedup.flinkStatementSet.getD ""
    require ((allDedupViews.splitOn "ROW_NUMBER() OVER (PARTITION BY `id` ORDER BY `updated_at` DESC)").length >= 2)
      s!"expected deduplicated versioned view DDL:\n{allDedupViews}"
    require ((dedupStmt.splitOn "FOR SYSTEM_TIME AS OF `p`.`event_time`").length >= 2)
      s!"expected temporal join against deduplicated versioned view:\n{dedupStmt}"
    let dedupRows := (Materialize.evalMultiSplitAt m db tsOf none mpDedup).headD []
    let expectedDedup : List (Sql.OutRow Elaborate.CypherScalar) := [
      [("oid", some (.int 101)), ("user_name", some (.string "Alice_v1"))],
      [("oid", some (.int 102)), ("user_name", some (.string "Alice_v1"))],
      [("oid", some (.int 103)), ("user_name", some (.string "Bob_v1"))],
      [("oid", some (.int 104)), ("user_name", some (.string "Alice_v2"))]
    ]
    require (dedupRows == expectedDedup)
      "dedup versioned-view temporal join did not pick point-in-time versions (Alice_v1 at t=10000, Alice_v2 at t=80000)"

    -- 7) Event-Time Interval Join (`orders` × `clicks` within [-5000ms, +10000ms]):
    --    Bounded state, preserves ROWTIME & appendOnly, matches batch SQL!
    let qInterval : Sql.Select :=
      .mk false
        [(.col 0 0 "order_id", "oid"), (.col 0 1 "click_id", "cid")]
        [.item (.table "orders"), .item (.table "clicks")]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "user_id"),
         .cmp .ge (.col 0 1 "click_time") (.arith .sub (.col 0 0 "event_time") (.lit (.int 5000))),
         .cmp .le (.col 0 1 "click_time") (.arith .add (.col 0 0 "event_time") (.lit (.int 10000)))]
        none [(0, .asc, .last)] 0 none
    let spInterval := Materialize.splitSelect
      { sinkTable := "mat_interval", allowStreamToStreamJoin := true } m qInterval
    let rendInterval ← Materialize.renderSplitPlan m spInterval
    let insInterval := rendInterval.flinkInsertSQL.getD ""
    require ((insInterval.splitOn "BETWEEN `l`.`event_time` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3) AND `l`.`event_time` + INTERVAL '0 00:00:10.000' DAY TO SECOND(3)").length >= 2)
      s!"expected event-time interval join BETWEEN clause:\n{insInterval}"
    require (Materialize.evalSplitAt m db tsOf none spInterval == Sql.evalQuery db qInterval)
      "interval join split did not match batch SQL"

    -- Plain PostgreSQL residuals: levels are absolute (0 = outermost), so a correlated
    -- reference inside a subquery names the outer alias and the subquery's own column its own.
    let qCorr : Sql.Select := .mk false [(.col 0 0 "id", "id")] [.item (.table "task")]
      [.cmp .eq (.col 0 0 "v")
        (.sub (.mk false [(.agg .max (.col 1 0 "version"), "m")] [.item (.table "task_version")]
          [.cmp .eq (.col 1 0 "task_id") (.col 0 0 "id")] none [] 0 none))] none [] 0 none
    match Materialize.PlainPg.render qCorr with
    | .ok sql =>
      require ((sql.splitOn "max(t1_0.version)").length >= 2 && (sql.splitOn "(t1_0.task_id = t0_0.id)").length >= 2)
        s!"correlated subquery bound to the wrong scope:\n{sql}"
    | .error e => require false s!"plain PG render failed: {e}"

    -- 8) Regular Stream-to-Stream Join (`orders` × `clicks`, allowStreamToStreamJoin := true).
    --    Without a declared retention it would keep every event of both tables: refused.
    let spNoRetention := Materialize.splitSelect
      { sinkTable := "mat_ss_flink", allowStreamToStreamJoin := true } m qStreamStream
    let rendNR ← Materialize.renderSplitPlan m spNoRetention
    require (((rendNR.flinkInsertSQL.getD "").splitOn "`clicks`").length < 2)
      s!"expected no unbounded event x event regular join:\n{rendNR.flinkInsertSQL.getD ""}"
    require (Materialize.evalSplitAt m db tsOf none spNoRetention == Sql.evalQuery db qStreamStream)
      "event x event join left to PostgreSQL did not match batch SQL"
    --    With a retention on both event tables the join is kept in Flink (STATE_TTL bounded).
    let mRet : Mapping := { m with tables := m.tables.map fun t =>
      if t.name == "orders" || t.name == "clicks" then
        { t with stream := t.stream.map fun sm => { sm with retentionMs := some 86400000 } }
      else t }
    let hintSJ := Materialize.stateTtlHint mRet (.scan "orders") (.scan "clicks")
    require ((hintSJ.splitOn "STATE_TTL('l'='86400000 ms', 'r'='86400000 ms')").length >= 2)
      s!"expected STATE_TTL hint on both event sides: {Materialize.stateTtlHint mRet (.scan "orders") (.scan "clicks")}"
    let m := mRet
    let spStreamJoin := Materialize.splitSelect
      { sinkTable := "mat_ss_flink", allowStreamToStreamJoin := true } m qStreamStream
    let rendSJ ← Materialize.renderSplitPlan m spStreamJoin
    let insSJ := rendSJ.flinkInsertSQL.getD ""
    let ddlSJ := rendSJ.flinkSinkDDL.getD ""
    require ((insSJ.splitOn "`clicks`").length >= 2)
      s!"expected stream-to-stream join inside Flink when enabled:\n{insSJ}"
    require ((ddlSJ.splitOn "PRIMARY KEY (`order_id`, `__t1_click_id`) NOT ENFORCED").length >= 2)
      s!"expected composite PK on stream-to-stream join sink:\n{ddlSJ}"
    require (Materialize.evalSplitAt m db tsOf none spStreamJoin == Sql.evalQuery db qStreamStream)
      "Flink stream-to-stream join did not match batch SQL"

    let budgetCfg : Materialize.SplitConfig :=
      { sinkTable := "mat_budget", allowStreamToStreamJoin := true, maxRegularJoinStateRows := 8 }
    let estimated := { m with tables := m.tables.map fun t =>
      if t.name == "orders" || t.name == "clicks" then
        { t with stream := t.stream.map fun sm =>
          { sm with estimatedRows := some (if t.name == "orders" then 5 else 3) } }
      else t }
    let admitted := Materialize.splitSelect { budgetCfg with maxRegularJoinStateRows := 15 } estimated qStreamStream
    require ((admitted.flink.bind fun (p, _) => p.regularJoinStateRows estimated) == some 8)
      "expected known join inputs under the budget to remain in Flink"
    for (mapping, config) in [(m, budgetCfg), (estimated, budgetCfg)] do
      let rejected := Materialize.splitSelect config mapping qStreamStream
      require ((rejected.flink.map fun (p, _) => p.joinStateTables.isEmpty).getD true)
        "expected unknown join size or excessive fan-out to stay in PostgreSQL"
      require (Materialize.evalSplitAt mapping db tsOf none rejected == Sql.evalQuery db qStreamStream)
        "regular join budget changed the query result"

    let counts : Sql.Select := .mk false [(.col 0 0 "user_id", "uid"), (.countStar, "cnt")]
      [.item (.table "orders")] [] (some [.col 0 0 "user_id"]) [] 0 none
    let qCounts : Sql.Select := .mk false [(.col 0 0 "id", "uid"), (.col 0 1 "cnt", "cnt")]
      [.item (.table "users"), .leftJoin [.derived counts] (.cmp .eq (.col 0 0 "id") (.col 0 1 "uid"))]
      [] none [(0, .asc, .last)] 0 none
    let countPlan := Materialize.compileMultiQuery
      { allowUpsertAgg := true, allowMutableDrive := true, skipSingleTableProject := true,
        maxRegularJoinStateRows := 1, materializeResidualCounts := true } m [qCounts, qCounts]
    require (countPlan.dag.sinks.length == 1)
      "expected both residual queries to share the same Flink count sink"
    require (Materialize.evalMultiSplitAt m db tsOf none countPlan == [Sql.evalQuery db qCounts, Sql.evalQuery db qCounts])
      "replacing the residual grouped count with a Flink sink changed the query result"

    -- 9) HOP (Sliding) and CUMULATE Windowing TVFs:
    let spHop := Materialize.splitSelect
      { sinkTable := "mat_hop", windowSpec := some (.hop 30000 60000) } m qTumble
    let rendHop ← Materialize.renderSplitPlan m spHop
    require (((rendHop.flinkInsertSQL.getD "").splitOn "TABLE(HOP(").length >= 2)
      s!"expected HOP Windowing TVF:\n{rendHop.flinkInsertSQL.getD ""}"
    let spCumulate := Materialize.splitSelect
      { sinkTable := "mat_cumulate", windowSpec := some (.cumulate 30000 60000) } m qTumble
    let rendCum ← Materialize.renderSplitPlan m spCumulate
    require (((rendCum.flinkInsertSQL.getD "").splitOn "TABLE(CUMULATE(").length >= 2)
      s!"expected CUMULATE Windowing TVF:\n{rendCum.flinkInsertSQL.getD ""}"

    -- 10) Flink Top-N (`ROW_NUMBER() OVER (PARTITION BY user_id ORDER BY amount DESC) <= 2`):
    let topNPlan : Materialize.FlinkPlan :=
      .topN (.scan "orders") ["user_id"] [("amount", .desc)] 2
    let topNMeta ← topNPlan.inferMeta m
    require (topNMeta.changelog == .upsert ["user_id", "__rn"] && topNMeta.eventTime == .absent)
      "Top-N should yield upsert (partitionKeys ++ [__rn]) and drop ROWTIME"
    let topNSql ← Materialize.renderFlinkSelect topNPlan
    require ((topNSql.splitOn "ROW_NUMBER() OVER (PARTITION BY `user_id` ORDER BY `amount` DESC) AS `__rn`").length >= 2 &&
      (topNSql.splitOn "WHERE `__rn` <= 2").length >= 2)
      s!"unexpected Top-N SQL:\n{topNSql}"
    let topNRows := Materialize.evalFlinkAt m db tsOf none topNPlan
    -- User 1 has amounts 50, 70, 30 → top 2 are 70 (__rn=1) and 50 (__rn=2); User 2 has 40 (__rn=1) → 3 rows total!
    require (topNRows.length == 3)
      s!"expected 3 rows from Top-2 per user, got {topNRows.length}"

    -- 11) Plan Analyzer: Flink Dedup vs. Stateless PostgreSQL Upsert Sink!
    --     (a) Current-state semantics + in-order `user_updates` (outOfOrdernessMs=0)
    --         → chooses `postgresUpsertSink` (ZERO Flink RocksDB state: 2 stateless sinks, join in Postgres!)
    let (mpPgUpsert, analysesPg) := Materialize.compileWithTradeoffs
      { requirePointInTime := false, preferStatelessFlink := true } {}
      { sinkPrefix := "mat_tr_" } m [qDedupTemporal]
    require (analysesPg.length == 1 &&
      match analysesPg[0]?.map (·.strategy) with | some (Materialize.DistinctStrategy.postgresUpsertSink _) => true | _ => false)
      "expected analyzer to pick postgresUpsertSink for in-order current-state distinct stream"
    let rendPgUpsert ← Materialize.renderMultiSplitPlan m mpPgUpsert
    let upsertStmt := rendPgUpsert.flinkStatementSet.getD ""
    require ((upsertStmt.splitOn "ROW_NUMBER()").length == 1 &&
      (upsertStmt.splitOn "mat_tr_upsert_user_updates").length >= 2)
      s!"expected stateless Flink pass-through into Postgres upsert sink:\n{upsertStmt}"
    require (((rendPgUpsert.postgresQuerySQLs.headD "").splitOn "\"mat_tr_upsert_user_updates\"").length >= 2)
      s!"expected residual Postgres query to join against upserted table:\n{rendPgUpsert.postgresQuerySQLs.headD ""}"
    --     (b) Point-in-time semantics (`requirePointInTime := true`)
    --         → forces `flinkDedupTemporal` (FOR SYSTEM_TIME AS OF)!
    let (mpFlinkDedup, analysesFlink) := Materialize.compileWithTradeoffs
      { requirePointInTime := true, preferStatelessFlink := true } {}
      { sinkPrefix := "mat_tr_" } m [qDedupTemporal]
    require (analysesFlink.length == 1 &&
      match analysesFlink[0]?.map (·.strategy) with | some (Materialize.DistinctStrategy.flinkDedupTemporal _) => true | _ => false)
      "expected analyzer to force flinkDedupTemporal when requirePointInTime=true"
    let rendFlinkDedup ← Materialize.renderMultiSplitPlan m mpFlinkDedup
    require (((rendFlinkDedup.flinkStatementSet.getD "").splitOn "FOR SYSTEM_TIME AS OF").length >= 2)
      "expected FOR SYSTEM_TIME AS OF when analyzer chooses flinkDedupTemporal"
    --     (c) Ordered-stream Postgres upsert matches Flink dedup (`keepLast = true`)!
    let pgUpserted := Materialize.evalPostgresUpsert ["id"] (db "user_updates")
    let flinkDeduped := Materialize.evalFlinkAt m db tsOf none
      (.dedup (.scan "user_updates") ["id"] "updated_at" true)
    require (pgUpserted.length == flinkDeduped.length && pgUpserted.length == 2)
      s!"expected ordered Postgres upsert (len={pgUpserted.length}) to match Flink dedup (len={flinkDeduped.length})"

    -- 12) Multi-Target Sinks & Residual Query Engines:
    --     (a) Flink → Apache Iceberg v2 → DuckDB (`iceberg_scan`, append-only `write.upsert.enabled = false`, `PARTITIONED BY`)
    let rendDuck ← Materialize.renderMultiSplitPlanFor (.icebergDuckdb "lake" "s3://bucket/wh") m mp
    let duckFlinkDdl := String.intercalate "\n" rendDuck.flinkSinkDDLs
    let duckTargetDdl := String.intercalate "\n" rendDuck.postgresSinkDDLs
    require ((duckFlinkDdl.splitOn "'connector' = 'iceberg'").length >= 2 &&
      (duckFlinkDdl.splitOn "'format-version' = '2'").length >= 2 &&
      (duckFlinkDdl.splitOn "'write.upsert.enabled' = 'false'").length >= 2 &&
      (duckFlinkDdl.splitOn "PARTITIONED BY").length >= 2)
      s!"expected append-only Iceberg v2 partitioned sink DDL for DuckDB:\n{duckFlinkDdl}"
    require ((duckTargetDdl.splitOn "iceberg_scan('s3://bucket/wh/").length >= 2)
      s!"expected DuckDB iceberg_scan view DDL:\n{duckTargetDdl}"
    --     (b) Flink → Apache Iceberg v2 → Trino
    let rendTrino ← Materialize.renderMultiSplitPlanFor (.icebergTrino "iceberg" "analytics" "s3://bucket/wh") m mp
    let trinoFlinkDdl := String.intercalate "\n" rendTrino.flinkSinkDDLs
    let trinoTargetDdl := String.intercalate "\n" rendTrino.postgresSinkDDLs
    require ((trinoFlinkDdl.splitOn "'catalog-database' = 'analytics'").length >= 2 &&
      (trinoTargetDdl.splitOn "\"iceberg\".\"analytics\"").length >= 2)
      s!"expected Trino Iceberg catalog DDL:\n{trinoFlinkDdl}\n{trinoTargetDdl}"
    --     (c) Flink → Kafka / Upsert-Kafka → ksqlDB (`CREATE STREAM` + `CREATE TABLE` + `EMIT CHANGES` + Avro)
    let rendKsql ← Materialize.renderMultiSplitPlanFor (.kafkaKsql "kafka:9092" "mat_" .avro) m mp
    let ksqlFlinkDdl := String.intercalate "\n" rendKsql.flinkSinkDDLs
    let ksqlTargetDdl := String.intercalate "\n" rendKsql.postgresSinkDDLs
    let ksqlQuery0 := rendKsql.postgresQuerySQLs.headD ""
    require ((ksqlFlinkDdl.splitOn "'connector' = 'kafka'").length >= 2 &&
      (ksqlFlinkDdl.splitOn "'format' = 'avro-confluent'").length >= 2 &&
      (ksqlTargetDdl.splitOn "CREATE STREAM").length >= 2 &&
      (ksqlTargetDdl.splitOn "VALUE_FORMAT = 'AVRO'").length >= 2 &&
      (ksqlQuery0.splitOn "EMIT CHANGES").length >= 2)
      s!"expected Kafka Avro + ksqlDB STREAM DDL & EMIT CHANGES query:\n{ksqlFlinkDdl}\n{ksqlTargetDdl}\n{ksqlQuery0}"
    --     Upsert aggregation sink → `'connector' = 'upsert-kafka'` + ksqlDB `CREATE TABLE` + NO redundant GROUP BY!
    let spUpsertKsql := Materialize.splitSelect
      { sinkTable := "mat_upsert_ksql", allowUpsertAgg := true } m qTumble
    let rendUpsertKsql ← Materialize.renderSplitPlanFor (.kafkaKsql "kafka:9092" "up_") m spUpsertKsql
    require (((rendUpsertKsql.flinkSinkDDL.getD "").splitOn "'connector' = 'upsert-kafka'").length >= 2 &&
      ((rendUpsertKsql.postgresSinkDDL.getD "").splitOn "CREATE TABLE").length >= 2 &&
      (rendUpsertKsql.postgresQuerySQL.splitOn "GROUP BY").length == 1)
      s!"expected upsert-kafka + ksqlDB CREATE TABLE with NO redundant GROUP BY:\n{rendUpsertKsql.flinkSinkDDL.getD ""}\n{rendUpsertKsql.postgresQuerySQL}"

    -- 13) Efficiency Optimizations Verification:
    --     (a) Range subsumption: `(amount > 35) OR (amount >= 60)` simplified to `amount > 35`,
    --         and Q1 drops its redundant residual `WHERE` in Postgres!
    require ((stmtSet.splitOn " OR ").length == 1)
      s!"expected disjunctive range `(amount > 35) OR (amount >= 60)` to simplify without OR:\n{stmtSet}"
    require (((rendMq.postgresQuerySQLs[0]?.getD "").splitOn "WHERE").length == 1 &&
      ((rendMq.postgresQuerySQLs[1]?.getD "").splitOn "WHERE").length >= 2)
      s!"expected Q1 to drop redundant WHERE and Q2 to keep WHERE:\nQ1: {rendMq.postgresQuerySQLs[0]?.getD ""}\nQ2: {rendMq.postgresQuerySQLs[1]?.getD ""}"
    --     (b) Projection pushdown: unused `updated_at` pruned from `temporalJoin` output!
    require ((stmtSet.splitOn "__t1_updated_at").length == 1)
      s!"expected projection pushdown to prune unused __t1_updated_at from temporalJoin:\n{stmtSet}"
    --     (c) Flink SET runtime tuning hints + JDBC batching + Postgres auto-index!
    require ((stmtSet.splitOn "table.exec.mini-batch.enabled").length >= 2 &&
      (stmtSet.splitOn "TWO_PHASE").length >= 2 &&
      (stmtSet.splitOn "table.exec.source.idle-timeout").length >= 2)
      s!"expected Flink SET runtime hints in statement set:\n{stmtSet}"
    let pgSinkAll := String.intercalate "\n" rendMq.postgresSinkDDLs
    require ((pgSinkAll.splitOn "CREATE INDEX IF NOT EXISTS").length >= 2)
      s!"expected Postgres auto-index on residual filter/group column:\n{pgSinkAll}"
    let flinkSinkAll := String.intercalate "\n" rendMq.flinkSinkDDLs
    require ((flinkSinkAll.splitOn "sink.buffer-flush.max-rows").length >= 2)
      s!"expected JDBC buffer-flush batching options:\n{flinkSinkAll}"
    --     (d) Group-key subsumption: `GROUP BY user_id` + `GROUP BY user_id, users.name`
    --         coalesce into ONE shared tumble-window sink and BOTH match batch SQL!
    let qFine : Sql.Select :=
      .mk false
        [(.col 0 0 "user_id", "uid"), (.col 0 1 "name", "uname"), (.countStar, "cnt")]
        [.item (.table "orders"), .item (.table "users")]
        [.cmp .eq (.col 0 0 "user_id") (.col 0 1 "id")]
        (some [.col 0 0 "user_id", .col 0 1 "name"])
        [(0, .asc, .last)] 0 none
    let mpSub := Materialize.compileMultiQuery
      { sinkPrefix := "mat_sub_", tumbleWindowMs := some 60000 } m [qMq3, qFine]
    require (mpSub.dag.sinks.length == 1)
      s!"expected coarse + fine GROUP BY tumble queries to coalesce into 1 sink, got {mpSub.dag.sinks.length}"
    require (Materialize.evalMultiSplitAt m db tsOf none mpSub == [qMq3, qFine].map (Sql.evalQuery db))
      "group-key subsumption coalesced DAG did not match batch SQL for both queries"

    -- 14) Postgres-CDC Flink Source Connector (`pgoutput` + replication slot + PK + watermark):
    let rendCdc ← Materialize.renderMultiSplitPlanFor
      (.postgres) m mp (.postgresCdc "pg.internal" 5432 "app" "secret" "shop" "public" "cdc_")
    let cdcSrc := String.intercalate "\n" rendCdc.flinkSourceDDLs
    require ((cdcSrc.splitOn "'connector' = 'postgres-cdc'").length >= 2 &&
      (cdcSrc.splitOn "'decoding.plugin.name' = 'pgoutput'").length >= 2 &&
      (cdcSrc.splitOn "'slot.name' = 'cdc_orders'").length >= 2 &&
      (cdcSrc.splitOn "'hostname' = 'pg.internal'").length >= 2)
      s!"expected postgres-cdc source DDL:\n{cdcSrc}"

private def gremlinSparqlWriteRegressions : IO Unit := do
  let require (cond : Bool) (msg : String) : IO Unit :=
    if !cond then throw (IO.userError msg) else pure ()
  -- 1) SPARQL 1.1 Update reference evaluator: INSERT DATA, DELETE/INSERT WHERE, CLEAR
  let runU (ds : Sparql.Dataset) (src : String) : Except String Sparql.Dataset := do
    let req ← Sparql.Parser.parseUpdate src
    Sparql.runUpdate req ds
  let ds1 ← IO.ofExcept (runU {} "PREFIX ex: <http://ex.org/> INSERT DATA { ex:a ex:name 'Alice' ; ex:age 30 . ex:b ex:name 'Bob' }")
  require (ds1.dflt.size == 3)
    s!"expected 3 triples after SPARQL INSERT DATA, got {ds1.dflt.size}"
  let ds2 ← IO.ofExcept (runU ds1 "PREFIX ex: <http://ex.org/> DELETE { ?s ex:name 'Alice' } INSERT { ?s ex:name 'Alicia' } WHERE { ?s ex:name 'Alice' }")
  require (ds2.dflt.size == 3 && ds2.dflt.any fun (_, _, o) => o == .lit "Alicia" Sparql.xsdString "")
    "expected SPARQL DELETE/INSERT WHERE to replace Alice with Alicia"
  let ds3 ← IO.ofExcept (runU ds2 "PREFIX ex: <http://ex.org/> DELETE WHERE { ex:b ?p ?o }")
  require (ds3.dflt.size == 2)
    s!"expected 2 triples after SPARQL DELETE WHERE, got {ds3.dflt.size}"
  let ds4 ← IO.ofExcept (runU ds3 "CLEAR DEFAULT")
  require (ds4.dflt.size == 0)
    s!"expected 0 triples after SPARQL CLEAR DEFAULT, got {ds4.dflt.size}"

  -- 3) Mapping for Gremlin & SPARQL compilation + optimizer wiring + multi-dialect rendering
  let m : Mapping := {
    tables := [
      { name := "persons", columns := [
          { name := "id", type := .int64, nullable := false },
          { name := "name", type := .text, nullable := false }] },
      { name := "knows", columns := [
          { name := "src", type := .int64, nullable := false },
          { name := "dst", type := .int64, nullable := false }] }
    ]
    nodes := [
      { label := "Person", table := "persons", key := ["id"],
        properties := [("id", "id"), ("name", "name")] }
    ]
    edges := [
      { relationship := "KNOWS", table := "knows",
        sourceLabel := "Person", targetLabel := "Person",
        sourceKey := ["src"], targetKey := ["dst"], id := ["src", "dst"], properties := [] }
    ]
    computed := []
  }
  -- Gremlin read + writes through optimizer
  let gRead ← IO.ofExcept (compileGremlin m {} "g.V().hasLabel('Person').out('KNOWS').values('name')")
  let gReadPg ← IO.ofExcept (Sql.renderPostgresStatement m gRead)
  require ((gReadPg.splitOn "SELECT").length >= 2) s!"expected SELECT for Gremlin read:\n{gReadPg}"

  let gIns ← IO.ofExcept (compileGremlin m {} "g.addV('Person').property('id', 10).property('name', 'Dana')")
  let gInsPg ← IO.ofExcept (Sql.renderPostgresStatement m gIns)
  require ((gInsPg.splitOn "INSERT INTO").length >= 2 && (gInsPg.splitOn "'Dana'").length >= 2)
    s!"expected INSERT INTO for Gremlin addV:\n{gInsPg}"

  let gUpd ← IO.ofExcept (compileGremlin m {} "g.V().hasLabel('Person').has('name', 'Alice').property('name', 'Alicia')")
  let gDel ← IO.ofExcept (compileGremlin m {} "g.V().hasLabel('Person').out('KNOWS').has('name', 'Bob').drop()")
  let gAddE ← IO.ofExcept (compileGremlin m {} "g.V().hasLabel('Person').has('id', 1).addE('KNOWS').to(V().hasLabel('Person').has('id', 2))")
  let gAddEPg ← IO.ofExcept (Sql.renderPostgresStatement m gAddE)
  require ((gAddEPg.splitOn "INSERT INTO").length >= 2 && (gAddEPg.splitOn "SELECT").length >= 2)
    s!"expected INSERT INTO ... SELECT for Gremlin addE:\n{gAddEPg}"

  -- SPARQL read + writes through optimizer
  let sRead ← IO.ofExcept (compileSparql m {} "PREFIX ex: <http://ex.org/> SELECT ?n WHERE { ?p a ex:Person . ?p ex:KNOWS ?q . ?q ex:name ?n }")
  let sReadPg ← IO.ofExcept (Sql.renderPostgresStatement m sRead)
  require ((sReadPg.splitOn "SELECT").length >= 2) s!"expected SELECT for SPARQL read:\n{sReadPg}"

  let sIns ← IO.ofExcept (compileSparql m {} "PREFIX ex: <http://ex.org/> INSERT DATA { ex:p10 a ex:Person ; ex:id 10 ; ex:name 'Dana' }")
  let sInsPg ← IO.ofExcept (Sql.renderPostgresStatement m sIns)
  require ((sInsPg.splitOn "INSERT INTO").length >= 2) s!"expected INSERT INTO for SPARQL INSERT DATA:\n{sInsPg}"

  let sUpd ← IO.ofExcept (compileSparql m {} "PREFIX ex: <http://ex.org/> DELETE { ?p ex:name ?old } INSERT { ?p ex:name 'Alicia' } WHERE { ?p a ex:Person . ?p ex:name 'Alice' }")
  let sDel ← IO.ofExcept (compileSparql m {} "PREFIX ex: <http://ex.org/> DELETE WHERE { ?p a ex:Person . ?p ex:name 'Bob' }")
  let sClr ← IO.ofExcept (compileSparql m {} "CLEAR DEFAULT")
  let sClrPg ← IO.ofExcept (Sql.renderPostgresStatement m sClr)
  require ((sClrPg.splitOn "DELETE FROM").length >= 2) s!"expected DELETE FROM for SPARQL CLEAR:\n{sClrPg}"

  -- 4) Verify multi-dialect rendering across all 7 dialects for UPDATE FROM and DELETE USING
  let allDialects : List Sql.Dialect := [.postgres, .duckdb, .trino, .spark, .clickhouse, .mysql, .sqlite]
  for d in allDialects do
    let uSql ← IO.ofExcept (Sql.renderPortableStatement d m gUpd)
    let dSql ← IO.ofExcept (Sql.renderPortableStatement d m gDel)
    let suSql ← IO.ofExcept (Sql.renderPortableStatement d m sUpd)
    let sdSql ← IO.ofExcept (Sql.renderPortableStatement d m sDel)
    require (!uSql.isEmpty && !dSql.isEmpty && !suSql.isEmpty && !sdSql.isEmpty)
      s!"expected non-empty rendered DML for dialect {reprStr d}"
    -- Dialect-specific syntax sanity checks
    match d with
    | .clickhouse =>
      require ((uSql.splitOn "ALTER TABLE").length >= 2 && (dSql.splitOn "ALTER TABLE").length >= 2)
        s!"expected ClickHouse ALTER TABLE syntax:\n{uSql}\n{dSql}"
    | .trino | .spark =>
      require ((uSql.splitOn "MERGE INTO").length >= 2 && (dSql.splitOn "WHERE EXISTS").length >= 2)
        s!"expected {reprStr d} MERGE INTO / WHERE EXISTS syntax:\n{uSql}\n{dSql}"
    | .mysql =>
      require ((uSql.splitOn "INNER JOIN").length >= 2 && (dSql.splitOn "INNER JOIN").length >= 2)
        s!"expected MySQL INNER JOIN DML syntax:\n{uSql}\n{dSql}"
    | .sqlite =>
      require ((dSql.splitOn "WHERE EXISTS").length >= 2)
        s!"expected SQLite DELETE WHERE EXISTS syntax:\n{dSql}"
    | .postgres | .duckdb =>
      require ((uSql.splitOn "FROM (").length >= 2 && (dSql.splitOn "USING (").length >= 2)
        s!"expected {reprStr d} UPDATE FROM / DELETE USING syntax:\n{uSql}\n{dSql}"

private def batch1OptimizationRegressions : IO Unit := IO.ofExcept do
  let m : Mapping := {
    nodes := [{ label := "Person", table := "people", key := ["id"], properties := [("id", "id"), ("name", "name")] }]
    edges := [{ relationship := "KNOWS", table := "knows", id := ["eid"], sourceLabel := "Person", targetLabel := "Person", sourceKey := ["src"], targetKey := ["dst"], properties := [] }]
    computed := []
    tables := [
      { name := "people", columns := [⟨"id", .int64, false, none⟩, ⟨"name", .text, false, none⟩] },
      { name := "knows", columns := [⟨"eid", .int64, false, none⟩, ⟨"src", .int64, false, none⟩, ⟨"dst", .int64, false, none⟩] }
    ]
  }
  -- 1. agg.const-keys & agg.groupby-elim
  let qConstGrp : Sql.Query :=
    .mk false [(.col 0 0 "id", "id"), (.countStar, "n")]
      [.item (.table "people")] [] (some [.col 0 0 "id", .lit (.int 1)]) [] 0 none
  let qConstGrp' := Sql.dropConstGroupByKeys qConstGrp
  require (match qConstGrp' with | .mk _ _ _ _ (some [(.col 0 0 "id")]) _ _ _ => true | _ => false)
    "dropConstGroupByKeys should drop constant GROUP BY key"
  let qPkGrp : Sql.Query :=
    .mk false [(.col 0 0 "id", "id"), (.countStar, "n")]
      [.item (.table "people")] [] (some [.col 0 0 "id"]) [] 0 none
  let qPkGrp' := Sql.groupByElim m qPkGrp
  require (match qPkGrp' with | .mk _ [(_, "id"), (.lit (.int 1), "n")] _ _ none _ _ _ => true | _ => false)
    "groupByElim should eliminate PK GROUP BY and rewrite COUNT(*) to 1"
  -- 2. join.empty-prune & setop.union-distinct
  let qEmptyInner : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "people")] [.lit (.bool false)] none [] 0 none
  let qEmptyOuter : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.derived qEmptyInner), .item (.table "knows")] [] none [] 0 none
  let qEmptyPruned := Sql.emptyPrune qEmptyOuter
  require (match qEmptyPruned with | .mk _ _ [] [.lit (.bool false)] _ _ _ _ => true | _ => false)
    "emptyPrune should propagate empty inner relation bottom-up"
  let b1 : Sql.Select := .mk false [(.col 0 0 "id", "id"), (.lit (.bool true), "tag")]
    [.item (.table "people")] [] none [] 0 none
  let b2 : Sql.Select := .mk false [(.col 0 0 "id", "id"), (.lit (.bool false), "tag")]
    [.item (.table "people")] [] none [] 0 none
  let qUnion : Sql.Query :=
    .mk true [(.col 0 0 "id", "id"), (.col 0 0 "tag", "tag")]
      [.item (.derived (.unionAll ["id", "tag"] b1 b2))] [] none [] 0 none
  let qUnion' := Sql.unionDistinctElim m qUnion
  require (match qUnion' with | .mk false _ _ _ _ _ _ _ => true | _ => false)
    "unionDistinctElim should drop DISTINCT on disjoint unique UNION branches"
  -- 3. join.semi-reduce
  let qSemi : Sql.Query :=
    .mk true [(.col 0 0 "id", "id")]
      [.item (.table "people"), .item (.table "knows")]
      [.cmp .eq (.col 0 0 "id") (.col 0 1 "src")] none [] 0 none
  let qSemi' := Sql.semiJoinReduce qSemi
  require (match qSemi' with | .mk true _ [_] [.exists _] none _ _ _ => true | _ => false)
    "semiJoinReduce should rewrite unreferenced trailing inner join under DISTINCT to EXISTS"
  -- 4. expr.const-fold, expr.range-merge, pred.reorder
  let qFold : Sql.Query :=
    .mk false [(.or (.lit (.bool true)) (.lit (.bool false)), "b"),
               (.caseWhen [(.lit (.bool true), .lit (.int 1))] (.lit (.int 2)), "c")]
      [] [] none [] 0 none
  let qFold' := Sql.constFold qFold
  require (match qFold' with | .mk _ [(.lit (.bool true), "b"), (.lit (.int 1), "c")] _ _ _ _ _ _ => true | _ => false)
    "constFold should fold constant OR and CASE WHEN"
  let qRange : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "people")]
      [.cmp .lt (.col 0 0 "id") (.lit (.int 5)), .cmp .le (.col 0 0 "id") (.lit (.int 5))]
      none [] 0 none
  let qRange' := Sql.rangeMerge qRange
  require (match qRange' with | .mk _ _ _ [.cmp .lt _ _] _ _ _ _ => true | _ => false)
    "rangeMerge should drop subsumed <= when < is present"
  let qReorder : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "people")]
      [.exists (.mk false [(.lit (.int 1), "_")] [.item (.table "knows")] [] none [] 0 none),
       .cmp .eq (.col 0 0 "id") (.lit (.int 42))]
      none [] 0 none
  let qReorder' := Sql.reorderPredicates qReorder
  require (match qReorder' with | .mk _ _ _ [.cmp .eq _ _, .exists _] _ _ _ _ => true | _ => false)
    "reorderPredicates should order selective equality before EXISTS"
  -- 5. pred.pushdown-join
  let qLjp : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")]
      [.item (.table "people"), .leftJoin [.table "knows"] (.cmp .eq (.col 0 0 "id") (.col 0 1 "src"))]
      [.cmp .eq (.col 0 0 "id") (.lit (.int 7))] none [] 0 none
  let qLjp' := Sql.leftJoinPushdown qLjp
  require (match qLjp' with | .mk _ _ [_, .leftJoin _ (.and _ _)] _ _ _ _ _ => true | _ => false)
    "leftJoinPushdown should strengthen LEFT JOIN ON with preserved-side WHERE predicate"
  -- 6. rec.using-key & graph.shortest-path
  let qSp := Sql.shortestPathQuery "knows" ["src"] ["dst"] "people" ["id"] [.lit (.int 1)]
  let pgSp ← Sql.renderPortable .postgres m qSp
  require ((pgSp.splitOn "MIN(\"_depth\")").length >= 2)
    s!"expected PostgreSQL MIN(\"_depth\") in shortest-path SQL:\n{pgSp}"
  let duckSp ← Sql.renderPortable .duckdb m qSp
  require ((duckSp.splitOn "USING KEY").length >= 2)
    s!"expected DuckDB USING KEY in shortest-path SQL:\n{duckSp}"
  let qSpExists : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "people")]
      [.exists (.mk false [(.lit (.int 1), "_")]
        [.item (.minDepthReach "knows" ["src"] ["dst"] "people" ["id"] [.col 0 0 "id"])]
        [] none [] 0 none)] none [] 0 none
  let qSpExists' := Sql.minDepthToReach qSpExists
  require (match qSpExists' with
    | .mk _ _ _ [.exists (.mk _ _ [.item (.reach ..)] _ _ _ _ _)] _ _ _ _ => true | _ => false)
    "minDepthToReach should downgrade minDepthReach to reach inside EXISTS"

private def batch2OptimizationRegressions : IO Unit := IO.ofExcept do
  let m : Mapping := {
    nodes := [{ label := "Order", table := "orders", key := ["id"], properties := [("id", "id"), ("uid", "uid"), ("amt", "amt")] }]
    edges := []
    computed := []
    tables := [
      { name := "orders", columns := [⟨"id", .int64, false, none⟩, ⟨"uid", .int64, false, none⟩, ⟨"amt", .int64, false, none⟩] },
      { name := "users", columns := [⟨"id", .int64, false, none⟩, ⟨"tier", .text, false, none⟩] },
      { name := "items", columns := [⟨"id", .int64, false, none⟩, ⟨"oid", .int64, false, none⟩] }
    ]
  }
  -- 1. Optimizer hints (PostgreSQL pg_hint_plan + Flink SQL)
  let stats : Statistics := {
    tables := [
      { name := "orders", rows := some 100000, columns := [{ name := "uid", distinct := some 5000, nulls := some 0 }] },
      { name := "users", rows := some 50, columns := [{ name := "id", distinct := some 50, nulls := some 0 }] },
      { name := "items", rows := some 500000, columns := [{ name := "oid", distinct := some 100000, nulls := some 0 }] }
    ]
  }
  let qJoin : Sql.Query :=
    .mk false [(.col 0 0 "id", "id"), (.col 0 1 "tier", "tier")]
      [.item (.table "orders"), .item (.table "users")]
      [.cmp .eq (.col 0 0 "uid") (.col 0 1 "id")] none [] 0 none
  let hq := Optimize.Hints.attachPgHints stats m qJoin
  let pgHinted ← Optimize.Hints.renderPostgresHinted m hq
  require ((pgHinted.splitOn "/*+").length >= 2 && (pgHinted.splitOn "Leading(").length >= 2)
    s!"expected pg_hint_plan Leading/join hints:\n{pgHinted}"
  let flHints := Optimize.Hints.chooseFlinkHints stats m
    (.streamJoin false (.scan "orders") (.scan "users") [.cmp .eq (.col 0 0 "uid") (.col 0 1 "id")] [("id", "id")] [("tier", "tier")])
  let flHintStr := Optimize.Hints.renderFlinkHintBlock flHints
  require ((flHintStr.splitOn "BROADCAST").length >= 2)
    s!"expected Flink BROADCAST hint for small right-side table:\n{flHintStr}"
  -- 2. Multi-way streaming join + normal SQL re-expression + Feldera delta views
  let mw : Materialize.MultiWayJoin := {
    branches := [
      { alias := "o", table := "orders", filter := [.cmp .gt (.col 0 0 "amt") (.lit (.int 10))] },
      { alias := "u", table := "users", filter := [] },
      { alias := "i", table := "items", filter := [] }
    ]
    joinPreds := [
      .cmp .eq (.col 0 0 "uid") (.col 0 1 "id"),
      .cmp .eq (.col 0 0 "id") (.col 0 2 "oid")
    ]
    outItems := [(.col 0 0 "id", "oid"), (.col 0 1 "tier", "tier"), (.col 0 2 "id", "iid")]
    hints := ["BROADCAST(u)"]
  }
  let mwSql ← Materialize.renderMultiWaySql m mw
  require ((mwSql.splitOn "BROADCAST(u)").length >= 2 && (mwSql.splitOn "SELECT").length >= 2)
    s!"expected standard SQL re-expression of MultiWayJoin:\n{mwSql}"
  let felderaSql ← Materialize.renderFelderaViews m "v_order_items" mw
  require ((felderaSql.splitOn "CREATE VIEW").length >= 2 && (felderaSql.splitOn "__delta_orders").length >= 2)
    s!"expected Feldera/DBSP delta views:\n{felderaSql}"
  -- 3. expr.case-simplify
  let qCase : Sql.Query :=
    .mk false [(.caseWhen [(.lit (.bool false), .lit (.int 99)), (.cmp .eq (.col 0 0 "id") (.lit (.int 1)), .col 0 0 "amt")] (.col 0 0 "amt"), "v")]
      [.item (.table "orders")] [] none [] 0 none
  let qCase' := Sql.caseSimplify qCase
  require (match qCase' with | .mk _ [(.col 0 0 "amt", "v")] _ _ _ _ _ _ => true | _ => false)
    "caseSimplify should collapse FALSE arm and uniform-result CASE WHEN"
  -- 4. sort.elim & sort.key-reduce
  let qSortDup : Sql.Query :=
    .mk false [(.col 0 0 "id", "id"), (.col 0 0 "amt", "amt")]
      [.item (.table "orders")] [] none [(0, .asc, .last), (0, .asc, .first), (1, .desc, .last)] 0 none
  let qSortDup' := Sql.sortKeyReduce qSortDup
  require (match qSortDup' with | .mk _ _ _ _ _ [_, _] _ _ => true | _ => false)
    "sortKeyReduce should drop duplicate sort key ordinal"
  let qSortExists : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")]
      [.exists (.mk false [(.col 1 0 "id", "id")] [.item (.table "users")] [] none [(0, .asc, .last)] 0 none)]
      none [] 0 none
  let qSortExists' := Sql.sortElim qSortExists
  require (match qSortExists' with
    | .mk _ _ _ [.exists (.mk _ _ _ _ _ [] _ _)] _ _ _ _ => true | _ => false)
    "sortElim should drop ORDER BY inside EXISTS"
  -- 5. merge.setop-flatten
  let sEmpty : Sql.Select := .mk false [(.col 0 0 "id", "id")] [] [.lit (.bool false)] none [] 0 none
  let sNonEmpty : Sql.Select := .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")] [] none [] 0 none
  let qUnionFlat := Sql.setOpFlatten (.unionAll ["id"] sEmpty sNonEmpty)
  require (match qUnionFlat with | .mk _ _ [.item (.table "orders")] _ _ _ _ _ => true | _ => false)
    "setOpFlatten should drop provably empty UNION ALL branch"
  -- 6. order.dp (bitmask DP join ordering)
  let dpOrd := Statistics.dpJoinOrder 3 [500000.0, 50.0, 100000.0] [([1, 2], 0.001), ([0, 2], 0.01)]
  require (dpOrd.length == 3 && dpOrd.head? == some 1)
    s!"expected dpJoinOrder to start with smallest table 1, got {dpOrd}"
  -- 7. Subquery-to-window rewrite (self-join grouped agg AND correlated scalar agg)
  let gSub : Sql.Select :=
    .mk false [(.col 0 0 "uid", "uid"), (.agg .max (.col 0 0 "amt"), "max_amt")]
      [.item (.table "orders")] [] (some [.col 0 0 "uid"]) [] 0 none
  let qSelfWin : Sql.Query :=
    .mk false [(.col 0 0 "id", "id"), (.col 0 1 "max_amt", "max_amt")]
      [.item (.table "orders"), .item (.derived gSub)]
      [.cmp .eq (.col 0 0 "uid") (.col 0 1 "uid")] none [] 0 none
  let qSelfWin' := Sql.windowRewrite qSelfWin
  require (match qSelfWin' with | .mk _ _ [.item (.windowAgg "orders" ["uid"] (some (.max, "amt")) _)] _ _ _ _ _ => true | _ => false)
    "windowRewrite should rewrite self-join grouped MAX subquery to Item.windowAgg"
  let winSql ← Sql.renderPortable .postgres m qSelfWin'
  require ((winSql.splitOn "OVER (PARTITION BY").length >= 2)
    s!"expected OVER (PARTITION BY ...) in rendered window SQL:\n{winSql}"
  let corrSub : Sql.Select :=
    .mk false [(.countStar, "c")] [.item (.table "orders")]
      [.cmp .eq (.col 1 0 "uid") (.col 0 0 "uid")] (some []) [] 0 none
  let qCorrWin : Sql.Query :=
    .mk false [(.col 0 0 "id", "id"), (.sub corrSub, "cnt")]
      [.item (.table "orders")] [.isNotNull (.col 0 0 "uid")] none [] 0 none
  let qCorrWin' := Sql.windowRewrite qCorrWin
  require (match qCorrWin' with | .mk _ [_, (.col 0 0 _, "cnt")] [.item (.windowAgg "orders" ["uid"] none _)] _ _ _ _ _ => true | _ => false)
    "windowRewrite should rewrite correlated COUNT(*) subquery to Item.windowAgg"

private def casePredicateInvertRegressions : IO Unit := IO.ofExcept do
  let m : Mapping := {
    nodes := [
      { label := "OffloadItem", table := "offload_item", key := ["id"],
        properties := [("id", "id"), ("kind", "kind"), ("episode_id", "episode_id")] },
      { label := "Episode", table := "episode", key := ["episode_id"],
        properties := [("episode_id", "episode_id"), ("status", "status"), ("error_msg", "error_msg")] }
    ]
    edges := []
    computed := []
    tables := [
      { name := "offload_item", columns := [
          ⟨"id", .int64, false, none⟩, ⟨"kind", .text, true, none⟩, ⟨"episode_id", .text, true, none⟩] },
      { name := "episode", columns := [
          ⟨"episode_id", .text, false, none⟩, ⟨"status", .text, true, none⟩, ⟨"error_msg", .text, true, none⟩] }
    ]
  }
  -- Exact shape of factory_os `ListOffloadRejectedItems`:
  -- derived table with LEFT JOIN + 5-arm CASE, outer filter `WHERE i.status = 'rejected'`
  let statusCase : Sql.Expr :=
    .caseWhen [
      (.or (.cmp .eq (.col 0 0 "kind") (.lit (.string "test")))
           (.cmp .eq (.col 0 0 "kind") (.lit (.string "broken"))), .lit (.string "not_uploaded")),
      (.isNull (.col 0 1 "episode_id"), .lit (.string "on_nas")),
      (.cmp .eq (.col 0 1 "status") (.lit (.string "completed")), .lit (.string "processed")),
      (.or (.cmp .eq (.col 0 1 "status") (.lit (.string "rejected")))
           (.cmp .eq (.col 0 1 "status") (.lit (.string "failed"))), .lit (.string "rejected"))
    ] (.lit (.string "processing"))
  let inner : Sql.Select :=
    .mk false
      [(.col 0 0 "id", "id"), (.col 0 1 "error_msg", "ep_error_msg"), (statusCase, "status")]
      [.item (.table "offload_item"),
       .leftJoin [.table "episode"] (.cmp .eq (.col 0 1 "episode_id") (.col 0 0 "episode_id"))]
      [] none [] 0 none
  let outer : Sql.Query :=
    .mk false
      [(.col 0 0 "id", "id"), (.col 0 0 "ep_error_msg", "ep_error_msg"), (.col 0 0 "status", "status")]
      [.item (.derived inner)]
      [.cmp .eq (.col 0 0 "status") (.lit (.string "rejected"))]
      none [(0, .desc, .last)] 0 (some 50)
  let opt := Sql.optimizeFor m outer
  -- Must have flattened the derived table, inverted the CASE, simplified SELECT status to 'rejected',
  -- and converted LEFT JOIN episode to INNER JOIN episode!
  match opt with
  | .mk _ items froms _ _ _ _ _ =>
    require (froms.all fun | .item (.table _) => true | _ => false)
      "expected CasePredicateInvert + OuterToInner to convert LEFT JOIN to base-table INNER JOIN"
    require (items.any fun (e, n) => n == "status" && (e matches .lit (.string "rejected")))
      "expected CasePredicateInvert to simplify SELECT status CASE to literal 'rejected'"
  | _ => throw "expected flat Select"
  let pg ← Sql.renderPostgres m opt
  require ((pg.splitOn "LEFT JOIN").length == 1 && (pg.splitOn "CASE").length == 1)
    s!"expected no LEFT JOIN and no CASE in optimized PostgreSQL SQL:\n{pg}"

private def batch3OptimizationRegressions : IO Unit := IO.ofExcept do
  let m : Mapping := {
    nodes := [
      { label := "User", table := "users", key := ["id"], properties := [("id", "id"), ("name", "name")] },
      { label := "Order", table := "orders", key := ["id"], properties := [("id", "id"), ("uid", "uid"), ("region", "region"), ("amt", "amt")] }
    ]
    edges := [{ relationship := "KNOWS", table := "knows", id := ["eid"], sourceLabel := "User", targetLabel := "User", sourceKey := ["src"], targetKey := ["dst"], properties := [] }]
    computed := []
    tables := [
      { name := "users", columns := [⟨"id", .int64, false, none⟩, ⟨"name", .text, false, none⟩] },
      { name := "orders", columns := [⟨"id", .int64, false, none⟩, ⟨"uid", .int64, false, none⟩, ⟨"region", .text, false, none⟩, ⟨"amt", .int64, false, none⟩] },
      { name := "knows", columns := [⟨"eid", .int64, false, none⟩, ⟨"src", .int64, false, none⟩, ⟨"dst", .int64, false, none⟩] }
    ]
  }
  -- 1. WindowRewrite: composite partition keys & NOT EXISTS top-1 -> MAX() OVER
  let gComp : Sql.Select :=
    .mk false [(.col 0 0 "uid", "uid"), (.col 0 0 "region", "region"), (.agg .max (.col 0 0 "amt"), "m")]
      [.item (.table "orders")] [] (some [.col 0 0 "uid", .col 0 0 "region"]) [] 0 none
  let qCompWin := Sql.windowRewrite
    (.mk false [(.col 0 0 "id", "id"), (.col 0 1 "m", "m")]
      [.item (.table "orders"), .item (.derived gComp)]
      [.cmp .eq (.col 0 0 "uid") (.col 0 1 "uid"), .cmp .eq (.col 0 0 "region") (.col 0 1 "region")]
      none [] 0 none)
  require (match qCompWin with | .mk _ _ [.item (.windowAgg "orders" ["uid", "region"] (some (.max, "amt")) _)] _ _ _ _ _ => true | _ => false)
    "windowRewrite should handle composite partition keys"
  let qTop1NotExists : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")]
      [.isNotNull (.col 0 0 "uid"), .isNotNull (.col 0 0 "amt"),
       .not (.exists (.mk false [(.lit (.int 1), "_")] [.item (.table "orders")]
         [.cmp .eq (.col 1 0 "uid") (.col 0 0 "uid"), .cmp .gt (.col 1 0 "amt") (.col 0 0 "amt")]
         none [] 0 none))] none [] 0 none
  let qTop1Win := Sql.notExistsTop1ToWindow qTop1NotExists
  require (match qTop1Win with | .mk _ _ [.item (.windowAgg "orders" ["uid"] (some (.max, "amt")) _)] _ _ _ _ _ => true | _ => false)
    "notExistsTop1ToWindow should rewrite NOT EXISTS top-1 to MAX() OVER"
  -- 2. ArithCastCse: cseQuery, arithSimplify, castSimplify, likePrefixToRange
  let bigExpr : Sql.Expr := .arith .add (.col 0 0 "amt") (.lit (.int 10))
  let qCse := Sql.cseQuery (.mk false [(bigExpr, "a"), (.arith .mul bigExpr (.lit (.int 2)), "b")]
    [.item (.table "orders")] [] none [] 0 none)
  require (match qCse with | .mk _ _ [.item (.derived _)] _ _ _ _ _ => true | _ => false)
    "cseQuery should lift repeated subexpression into derived table"
  let qArith := Sql.arithSimplify (.mk false [(.arith .add (.col 0 0 "amt") (.lit (.int 0)), "a"),
    (.abs (.abs (.col 0 0 "amt")), "b")] [.item (.table "orders")] [] none [] 0 none)
  require (match qArith with | .mk _ [(.col 0 0 "amt", "a"), (.abs (.col 0 0 "amt"), "b")] _ _ _ _ _ _ => true | _ => false)
    "arithSimplify should fold + 0 and abs(abs(x))"
  let qCast := Sql.castSimplify (.mk false [(.fn "__pg_cast" [.fn "__pg_cast" [.col 0 0 "amt", .lit (.string "bigint")], .lit (.string "bigint")], "a")]
    [.item (.table "orders")] [] none [] 0 none)
  require (match qCast with | .mk _ [(.fn "__pg_cast" [.col 0 0 "amt", .lit (.string "bigint")], "a")] _ _ _ _ _ _ => true | _ => false)
    "castSimplify should eliminate redundant nested cast"
  require (Sql.nextPrefix "abc" == some "abd") "nextPrefix should increment last ASCII byte"
  let qLike := Sql.likePrefixToRange (.mk false [(.col 0 0 "name", "name")] [.item (.table "users")]
    [.strPred .startsWith (.col 0 0 "name") (.lit (.string "abc"))] none [] 0 none)
  require (match qLike with | .mk _ _ _ [.and (.cmp .ge _ _) (.cmp .lt _ _)] _ _ _ _ => true | _ => false)
    "likePrefixToRange should rewrite STARTS WITH prefix to >= AND < range"
  -- 3. AggPullupOrExpand: orExpand, setOpFilterPush
  let qOr := Sql.orExpand (.mk false [(.col 0 0 "id", "id")] [.item (.table "orders")]
    [.or (.cmp .eq (.col 0 0 "uid") (.lit (.int 1))) (.cmp .eq (.col 0 0 "amt") (.lit (.int 5)))]
    none [] 0 none)
  require (match qOr with | .unionAll _ _ _ => true | _ => false)
    "orExpand should split OR into disjoint UNION ALL"
  let uBranch : Sql.Select := .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")] [] none [] 0 none
  let qSetPush := Sql.setOpFilterPush (.mk false [(.col 0 0 "id", "id")]
    [.item (.derived (.unionAll ["id"] uBranch uBranch))]
    [.cmp .eq (.col 0 0 "id") (.lit (.int 1))] none [] 0 none)
  require (match qSetPush with
    | .mk _ _ [.item (.derived (.unionAll _ (.mk _ _ _ [_] _ _ _ _) (.mk _ _ _ [_] _ _ _ _)))] [] _ _ _ _ => true
    | _ => false)
    "setOpFilterPush should push outer WHERE into both UNION ALL branches"
  -- 4. OuterReorder, Bushy DP, Bushy Leading hints
  let qOuter := Sql.outerReorderTop (.mk false [(.col 0 0 "id", "id")]
    [.item (.table "users"),
     .leftJoin [.table "orders"] (.cmp .eq (.col 0 0 "id") (.col 0 1 "uid")),
     .item (.table "knows")]
    [.cmp .eq (.col 0 2 "src") (.lit (.int 1))] none [] 0 none)
  require (match qOuter with | .mk _ _ [.item (.table "users"), .item (.table "knows"), .leftJoin _ _] _ _ _ _ _ => true | _ => false)
    "outerReorderTop should commute selective inner table before LEFT JOIN"
  let bTree := Statistics.bushyDpJoinTree 4 [100.0, 200.0, 150.0, 250.0]
    [([0, 1], 0.01), ([2, 3], 0.01), ([1, 2], 0.1)]
  require (bTree.leaves.length == 4) "bushyDpJoinTree should cover all 4 tables"
  let bHint := Optimize.Hints.renderPgHint (.leadingTree bTree ["t0", "t1", "t2", "t3"])
  require ((bHint.splitOn "Leading(").length >= 2) s!"expected bushy Leading hint: {bHint}"
  -- 5. MultiWay full DBSP multilinear delta + async lookup hints
  let mw2 : Materialize.MultiWayJoin := {
    branches := [
      { alias := "o", table := "orders", isStream := true },
      { alias := "u", table := "users", isStream := false }
    ]
    joinPreds := [.cmp .eq (.col 0 0 "uid") (.col 0 1 "id")]
    outItems := [(.col 0 0 "id", "oid"), (.col 0 1 "name", "uname")]
  }
  require ((Materialize.multiWayFullDeltaTerms mw2).length == 3)
    "2-way DBSP full delta should have 2^2 - 1 = 3 bilinear terms"
  let fullDeltaSql ← Materialize.renderFelderaFullDeltaViews m "v_ou" mw2
  require ((fullDeltaSql.splitOn "__delta_orders").length >= 2 && (fullDeltaSql.splitOn "__delta_users").length >= 2)
    s!"expected full DBSP delta SQL:\n{fullDeltaSql}"
  let mwAsync := Materialize.attachAsyncLookupHints m mw2
  require (mwAsync.hints.any fun h => (h.splitOn "LOOKUP").length >= 2)
    "attachAsyncLookupHints should attach Flink LOOKUP hint for non-stream branch"
  -- 6. GraphOpt: countStoreRewrite, detectTriangle, chooseAnchor
  let qCnt : Sql.Query := .mk false [(.countStar, "n")] [.item (.table "users")] [] (some []) [] 0 none
  let qCnt' := Sql.countStoreRewrite [("users", 42)] qCnt
  require (match qCnt' with | .mk _ [(.lit (.int 42), "n")] [] [] none _ _ _ => true | _ => false)
    "countStoreRewrite should replace COUNT(*) with literal from count store"
  let qTri : Sql.Query := .mk true [(.col 0 0 "src", "a"), (.col 0 1 "dst", "c")]
    [.item (.table "knows"), .item (.table "knows"), .item (.table "knows")]
    [.cmp .eq (.col 0 0 "dst") (.col 0 1 "src"),
     .cmp .eq (.col 0 2 "src") (.col 0 0 "src"),
     .cmp .eq (.col 0 2 "dst") (.col 0 1 "dst")] none [] 0 none
  require ((Sql.detectTriangle qTri).isSome) "detectTriangle should detect 3-edge triangle"
  let qTri' := Sql.triadicProbe qTri
  require (match qTri' with | .mk true _ [_, _] _ none _ _ _ => true | _ => false)
    "triadicProbe should convert closing triangle edge to EXISTS probe"

private def batch4OptimizationRegressions : IO Unit := IO.ofExcept do
  let m : Mapping := {
    nodes := [
      { label := "User", table := "users", key := ["id"], properties := [("id", "id"), ("name", "name")] },
      { label := "Order", table := "orders", key := ["id"], properties := [("id", "id"), ("uid", "uid"), ("amt", "amt")] }
    ]
    edges := []
    computed := []
    tables := [
      { name := "users", columns := [⟨"id", .int64, false, none⟩, ⟨"name", .text, false, none⟩] },
      { name := "orders", columns := [⟨"id", .int64, false, none⟩, ⟨"uid", .int64, false, none⟩, ⟨"amt", .int64, false, none⟩] }
    ]
  }
  -- 1. subq.sj-table-pullout
  let qSj : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")]
      [.exists (.mk false [(.lit (.int 1), "_")] [.item (.table "users")]
        [.cmp .eq (.col 1 0 "id") (.col 0 0 "uid"), .cmp .eq (.col 1 0 "name") (.lit (.string "Alice"))]
        none [] 0 none)] none [] 0 none
  let qSj' := Sql.sjTablePullout m qSj
  require (match qSj' with | .mk _ _ [.item (.table "orders"), .item (.table "users")] _ _ _ _ _ => true | _ => false)
    "sjTablePullout should pull unique-PK EXISTS table into INNER JOIN"
  -- 2. subq.in-to-exists & subq.correlate-topn-to-rank
  let qIn : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")]
      [.fn "__pg_quant" [.col 0 0 "uid",
        .sub (.mk false [(.col 1 0 "id", "id")] [.item (.table "users")] [] none [] 0 none),
        .lit (.string "= ANY")]] none [] 0 none
  let qIn' := Sql.inToExists qIn
  require (match qIn' with | .mk _ _ _ [.exists _] _ _ _ _ => true | _ => false)
    "inToExists should rewrite = ANY(subquery) to EXISTS"
  let topKSql := Sql.renderTopKWindowSql "orders" ["uid"] "amt" true 3
  require ((topKSql.splitOn "ROW_NUMBER() OVER (PARTITION BY").length >= 2 && (topKSql.splitOn "<= 3").length >= 2)
    s!"expected ROW_NUMBER() OVER Top-K SQL:\n{topKSql}"
  -- 3. pred.join-derive & expr.monotonic
  let qJd : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "orders"), .item (.table "users")]
      [.cmp .eq (.col 0 0 "uid") (.col 0 1 "id"), .cmp .gt (.col 0 0 "uid") (.lit (.int 10))]
      none [] 0 none
  let qJd' := Sql.joinPredDerive qJd
  require (match qJd' with | .mk _ _ _ fs _ _ _ _ => fs.length >= 3 | _ => false)
    "joinPredDerive should derive transitive literal comparison on joined column"
  let qMono : Sql.Query :=
    .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")]
      [.cmp .lt (.abs (.col 0 0 "amt")) (.lit (.int 0)),
       .cmp .gt (.arith .add (.col 0 0 "amt") (.lit (.int 5))) (.lit (.int 12))]
      none [] 0 none
  let qMono' := Sql.monotonicSimplify qMono
  require (match qMono' with
    | .mk _ _ _ [.lit (.bool false), .cmp .gt (.col 0 0 "amt") (.lit (.int 7))] _ _ _ _ => true
    | _ => false)
    "monotonicSimplify should fold abs(x) < 0 -> FALSE and x + 5 > 12 -> x > 7"
  -- 4. setop.join-distribute, setop.to-filter, proj.expr-pushdown
  let bA : Sql.Select := .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")] [.cmp .eq (.col 0 0 "amt") (.lit (.int 1))] none [] 0 none
  let bB : Sql.Select := .mk false [(.col 0 0 "id", "id")] [.item (.table "orders")] [.cmp .eq (.col 0 0 "amt") (.lit (.int 2))] none [] 0 none
  let qDist := Sql.setOpJoinDistribute
    (.mk false [(.col 0 0 "id", "id")]
      [.item (.derived (.unionAll ["id"] bA bB)), .item (.table "users")]
      [.cmp .eq (.col 0 0 "id") (.col 0 1 "id")] none [] 0 none)
  require (match qDist with | .unionAll _ _ _ => true | _ => false)
    "setOpJoinDistribute should distribute inner join across UNION ALL"
  let qToFilt := Sql.setOpToFilter (.unionAll ["id"] bA bB)
  require (match qToFilt with | .mk _ _ [.item (.table "orders")] [.or _ _] _ _ _ _ => true | _ => false)
    "setOpToFilter should collapse disjoint same-table UNION ALL to OR"
  let qProj := Sql.projExprPushdown
    (.mk false [(.arith .add (.col 0 0 "a") (.lit (.int 1)), "res")]
      [.item (.derived (.mk false [(.col 0 0 "amt", "a")] [.item (.table "orders")] [] none [] 0 none))]
      [] none [] 0 none)
  require (match qProj with | .mk _ [(.arith .add (.col 0 0 "amt") (.lit (.int 1)), "res")] [.item (.table "orders")] _ _ _ _ _ => true | _ => false)
    "projExprPushdown should push outer expression into derived table"
  -- 5. StreamOpt: pushFilterBelowDedup, fuseWindowTvfs, EmitConfig
  let dedupPlan : Materialize.FlinkPlan :=
    .filter (.cmp .eq (.col 0 0 "id") (.lit (.int 5))) (.dedup (.scan "orders") ["id"] "ts" true)
  let pushed := Materialize.pushFilterBelowDedup dedupPlan
  require (match pushed with | .dedup (.filter _ (.scan "orders")) ["id"] "ts" true => true | _ => false)
    "pushFilterBelowDedup should push PK-only filter below dedup"
  let t1 : Materialize.FlinkPlan := .tumbleAgg (.scan "orders") "ts" 60000 [(.col 0 0 "uid", "uid")] [(.countStar, "cnt")]
  let t2 : Materialize.FlinkPlan := .tumbleAgg (.scan "orders") "ts" 60000 [(.col 0 0 "uid", "uid")] [(.sum (.col 0 0 "amt"), "tot")]
  require ((Materialize.fuseWindowTvfs t1 t2).isSome)
    "fuseWindowTvfs should fuse two tumbleAggs on same input/window/keys"
  let emitSql := Materialize.renderFlinkEmitBlock { earlyFireMs := some 1000, lateFireMs := some 5000 }
  require ((emitSql.splitOn "early-fire.enabled").length >= 2 && (emitSql.splitOn "late-fire.enabled").length >= 2)
    s!"expected Flink early/late fire SET options:\n{emitSql}"

private def batch5OptimizationRegressions : IO Unit := IO.ofExcept do
  let m : Mapping := {
    nodes := [
      { label := "User", table := "users", key := ["id"], properties := [("id", "id"), ("name", "name")] },
      { label := "Order", table := "orders", key := ["id"], properties := [("id", "id"), ("uid", "uid"), ("amt", "amt")] }
    ]
    edges := []
    computed := []
    tables := [
      { name := "users", columns := [⟨"id", .int64, false, none⟩, ⟨"name", .text, false, none⟩],
        stream := some { kind := .versionedTable, primaryKey := ["id"] } },
      { name := "orders", columns := [⟨"id", .int64, false, none⟩, ⟨"uid", .int64, false, none⟩, ⟨"amt", .int64, false, none⟩],
        stream := some { kind := .appendStream, primaryKey := ["id"], watermark := some { column := "id" } } }
    ]
  }
  -- 1. AggSimplify: aggReduceFunctions, aggScalarMerge, aggMergeStacked
  let qRed := Sql.aggReduceFunctions m
    (.mk false [(.agg .count (.col 0 0 "id"), "c1"), (.agg .countDistinct (.col 0 0 "id"), "c2")]
      [.item (.table "users")] [] (some []) [] 0 none)
  require (match qRed with | .mk _ [(.countStar, "c1"), (.countStar, "c2")] _ _ _ _ _ _ => true | _ => false)
    "aggReduceFunctions should rewrite COUNT(nonNull) and COUNT(DISTINCT pk) to COUNT(*)"
  let sMin : Sql.Select := .mk false [(.agg .min (.col 1 0 "amt"), "m")] [.item (.table "orders")] [] (some []) [] 0 none
  let sMax : Sql.Select := .mk false [(.agg .max (.col 1 0 "amt"), "x")] [.item (.table "orders")] [] (some []) [] 0 none
  let qSm := Sql.aggScalarMerge (.mk false [(.sub sMin, "lo"), (.sub sMax, "hi")] [] [] none [] 0 none)
  require (match qSm with | .mk _ [(.agg .min _, "lo"), (.agg .max _, "hi")] [.item (.table "orders")] [] (some []) _ _ _ => true | _ => false)
    "aggScalarMerge should fuse identical-scan scalar aggregate subqueries"
  let qStackInner : Sql.Select := .mk false [(.col 0 0 "uid", "uid"), (.countStar, "cnt")]
    [.item (.table "orders")] [] (some [.col 0 0 "uid"]) [] 0 none
  let qStack := Sql.aggMergeStacked (.mk false [(.agg .sum (.col 0 0 "cnt"), "tot")]
    [.item (.derived qStackInner)] [] (some []) [] 0 none)
  require (match qStack with | .mk _ [(.countStar, "tot")] [.item (.table "orders")] [] (some []) _ _ _ => true | _ => false)
    "aggMergeStacked should collapse SUM(COUNT(*)) over grouped derived table to COUNT(*)"
  -- 2. JoinSimplify: singleRowValuesInline, constTableDistinctElim, selfJoinToAggregate
  let constDerived : Sql.Select := .mk false [(.lit (.int 42), "v")] [] [] none [] 0 none
  let qSrv := Sql.singleRowValuesInline (.mk false [(.col 0 0 "id", "id"), (.col 0 1 "v", "v")]
    [.item (.table "orders"), .item (.derived constDerived)] [] none [] 0 none)
  require (match qSrv with | .mk _ [(.col 0 0 "id", "id"), (.lit (.int 42), "v")] [.item (.table "orders")] _ _ _ _ _ => true | _ => false)
    "singleRowValuesInline should inline single-row constant derived table"
  let qConstDist := Sql.constTableDistinctElim m
    (.mk true [(.col 0 0 "name", "name")] [.item (.table "users")]
      [.cmp .eq (.col 0 0 "id") (.lit (.int 1))] none [] 0 none)
  require (match qConstDist with | .mk false _ _ _ _ _ _ _ => true | _ => false)
    "constTableDistinctElim should drop DISTINCT on PK-equated constant table"
  let qSelfAgg := Sql.selfJoinToAggregate
    (.mk true [(.col 0 0 "uid", "uid")] [.item (.table "orders"), .item (.table "orders")]
      [.cmp .eq (.col 0 0 "uid") (.col 0 1 "uid"),
       .cmp .eq (.col 0 0 "amt") (.lit (.int 10)),
       .cmp .eq (.col 0 1 "amt") (.lit (.int 20))] none [] 0 none)
  require (match qSelfAgg with | .mk false _ [.item (.derived _)] _ none _ _ _ => true | _ => false)
    "selfJoinToAggregate should rewrite conditional self-join to grouped single scan"
  -- 3. WinSubqGraph: winCountNonNull, limitBeforeCount, edgeBindElide
  let qWinCnt := Sql.winCountNonNull m
    (.mk false [(.col 0 0 "id", "id")] [.item (.windowAgg "orders" ["uid"] (some (.count, "amt")) "__w")] [] none [] 0 none)
  require (match qWinCnt with | .mk _ _ [.item (.windowAgg "orders" ["uid"] none "__w")] _ _ _ _ _ => true | _ => false)
    "winCountNonNull should rewrite COUNT(nonNull) OVER to COUNT(*) OVER"
  let qLimCnt := Sql.limitBeforeCount
    (.mk false [(.countStar, "n")]
      [.item (.derived (.mk false [(.col 0 0 "id", "id")] [.item (.table "orders")] [] none [(0, .asc, .last)] 0 none))]
      [] (some []) [] 0 none)
  require (match qLimCnt with | .mk _ _ [.item (.derived (.mk _ _ _ _ _ [] _ _))] _ _ _ _ _ => true | _ => false)
    "limitBeforeCount should drop ORDER BY inside derived COUNT(*)"
  -- 4. NduStateLayout: checkNduSafe & classifyJoinSideLayout
  let badNdu : Materialize.FlinkPlan :=
    .filter (.cmp .gt (.fn "now" []) (.lit (.int 0))) (.scan "users")
  require (!(Materialize.checkNduSafe m badNdu).isOk)
    "checkNduSafe should reject non-deterministic filter on updating versionedTable"
  require (Materialize.classifyJoinSideLayout m "users" ["id"] == .pkState ["id"])
    "classifyJoinSideLayout should classify full PK join key as pkState"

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
  partialMaterializationRegressions
  gremlinSparqlWriteRegressions
  batch1OptimizationRegressions
  batch2OptimizationRegressions
  batch3OptimizationRegressions
  batch4OptimizationRegressions
  batch5OptimizationRegressions
  casePredicateInvertRegressions
  IO.println s!"Passed {parser.length} parser fixtures and {compiled} compilation fixtures"
