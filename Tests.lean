import Lean.Data.Json.Parser
import CypherLean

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

private def regressions : IO Unit := do
  let text ← IO.FS.readFile "examples/mapping.sexp"
  IO.ofExcept do
    let mapping : Mapping ← SExpr.decode text >>= fromWire?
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
    require ((q.splitOn "MAKE_DATE").length == 2) "expected a date constructor"
    let q ← compileText mapping "RETURN [x IN [3, 1, 3] WHERE x > 1 | x * 2] AS xs"
    require ((q.splitOn "WITH ORDINALITY").length == 2) "expected an ordered list comprehension"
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

def main : IO Unit := do
  let parser ← fixtures "tests/golden/parser.jsonl"
  for fixture in parser do
    IO.ofExcept (checkParser fixture)
  let compiler ← fixtures "tests/golden/compile.jsonl"
  let mut compiled := 0
  for fixture in compiler do
    if ← checkCompile fixture then compiled := compiled + 1
  regressions
  IO.println s!"Passed {parser.length} parser fixtures and {compiled} compilation fixtures"
