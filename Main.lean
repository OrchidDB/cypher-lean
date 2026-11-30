import CypherLean.Frontend
import CypherLean.Render
import CypherLean.Cypher.Parser
import CypherLean.SExpr

open Lean CypherLean
open CypherLean.Cypher

private def readInput : IO String := do
  let stdin ← IO.getStdin
  let mut input := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    input := input ++ line
  pure input

private def errorWire (key msg : String) : WireValue := WireValue.mkObj [(key, toWire msg)]

private def scenario (msg : WireValue) : WireValue := Id.run do
  let parse := fun j => j.getStr? >>= Cypher.parseWire
  let setup ← match ((Wire.arr msg "setup").toOption.getD #[]).mapM parse with
    | .ok setup => pure setup
    | .error e => return errorWire "setup_error" e
  let query := Wire.field msg "query" >>= parse
  match query with
  | .error e => return errorWire "parse_error" e
  | .ok query =>
    match Cypher.specRun (WireValue.mkObj [("setup", .arr setup), ("query", query),
        ("params", (Wire.opt msg "params").getD .null),
        ("procedures", (Wire.opt msg "procedures").getD .null)]) with
    | .ok result => return result
    | .error e => return errorWire "error" e

private def specReply (msg : WireValue) : WireValue :=
  match Wire.str msg "op" with
  | .ok "scenario" => scenario msg
  | .ok "ast" =>
    match Wire.str msg "query" >>= Cypher.parseWire with
    | .ok ast => WireValue.mkObj [("ast", ast)]
    | .error e => errorWire "parse_error" e
  | _ => errorWire "error" "unknown op"

private def specServer : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    unless line.trim.isEmpty do
      let reply := match SExpr.decode line with
        | .ok msg => specReply msg
        | .error e => errorWire "error" e
      stdout.putStrLn (SExpr.encode reply)
      stdout.flush

private inductive Emit where
  | ast | explain | graph | ir | sql
  deriving BEq

private structure CliOptions where
  emit : Emit := .ir
  params : WireValue := WireValue.mkObj []

private def options : List String → CliOptions → Except String CliOptions
  | [], opts => pure opts
  | "--lean-frontend" :: rest, opts => options rest opts
  | "--emit" :: format :: rest, opts => do
    let emit ← match format with
      | "ast" => pure .ast | "graph" => pure .graph | "explain" => pure .explain
      | "ir" => pure .ir | "sql" => pure .sql
      | _ => throw s!"unknown output format {format}"
    options rest { opts with emit }
  | "--params" :: raw :: rest, opts => do
    let parsed ← SExpr.decode raw
    let .obj fields := parsed | throw "--params must be a (map ...) expression"
    let params := (WireValue.foldFields fields) (fun acc k v => acc.setObjVal! k v) opts.params
    options rest { opts with params }
  | ["--emit"], _ => throw "missing value for --emit"
  | ["--params"], _ => throw "missing value for --params"
  | arg :: _, _ => throw s!"unknown argument {arg}"

private def astTag (k : String) (fields : List (String × WireValue)) : WireValue :=
  WireValue.mkObj (("k", toWire k) :: fields)

private partial def paramExpr (j : WireValue) : WireValue := Id.run do
  let lit k v := astTag "lit" [("v", astTag k [("v", v)])]
  match j with
  | .null => return lit "null" .null
  | .bool _ => return lit "bool" j
  | .num n => return if n.exponent == 0 then lit "int" (toWire (toString n.mantissa)) else lit "float" j
  | .str _ => return lit "string" j
  | .arr xs => return astTag "list" [("items", .arr (xs.map paramExpr))]
  | .obj fields =>
    if let [(key, .str value)] := (WireValue.foldFields fields) (fun xs k v => (k,v) :: xs) [] then
      let temporal := ["$date", "$datetime", "$localdatetime", "$time", "$localtime", "$duration"]
      if temporal.contains key then
        let name := String.mk (key.toList.drop 1)
        let name := if key == "$datetime" && !value.endsWith "Z" && !value.contains '[' &&
            !(value.toList.drop 10).any (fun c => c == '+' || c == '-') then "localdatetime" else name
        return astTag "fn" [("name", toWire name), ("distinct", toWire false),
          ("args", .arr #[lit "string" (toWire value)])]
    let entries := (WireValue.foldFields fields) (fun acc k v => acc.push (WireValue.arr #[toWire k, paramExpr v])) #[]
    return astTag "map" [("entries", .arr entries)]

private partial def bindParams (params : WireValue) (j : WireValue) : Except String WireValue := do
  match j with
  | .arr xs => return .arr (← xs.mapM (bindParams params))
  | .obj fields =>
    if (Wire.str j "k").toOption == some "param" then
      let name ← Wire.str j "name"
      let .ok v := Wire.field params name | throw s!"unbound parameter ${name}"
      return paramExpr v
    (WireValue.foldFields fields) (fun acc k v => do
      let obj ← acc
      pure (obj.setObjVal! k (← bindParams params v))) (pure (WireValue.mkObj []))
  | _ => pure j

private def compileText (opts : CliOptions) (mapping source : String) : Except String String := do
  let ast ← Cypher.parseWire source
  if opts.emit == .ast then return SExpr.encode ast
  let m : Mapping ← SExpr.decode mapping >>= fromWire?
  let plan ← elaborateCypher m (← bindParams opts.params ast)
  if opts.emit == .graph then return SExpr.encode (toWire plan)
  if opts.emit == .explain then return reprStr plan.root
  let sql ← compileOptimized ⟨plan, m⟩
  if opts.emit == .sql then return ← Sql.renderPostgres m sql
  return SExpr.encode (sql.wireWithJoins ⟨Sql.planJoinPredicates, some m⟩ [])

private def usage := "usage: cypher-lean MAPPING.sexp [--emit ast|explain|graph|ir|sql] [--params SEXP] < query.cypher"

private def report (r : Except String String) : IO UInt32 := do
  match r with
  | .ok result => IO.println result; pure 0
  | .error error => IO.eprintln error; pure 1

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] => report (.ok usage)
    | ["--spec-server"] => specServer; pure 0
    | [] =>
      let input ← readInput
      report (SExpr.decode input >>= decode >>= compileResponse |>.map SExpr.encode)
    | mapping :: flags =>
      match options flags {} with
      | .error e => report (.error e)
      | .ok opts =>
        let mappingText ← if opts.emit == .ast then pure "" else IO.FS.readFile mapping
        report (compileText opts mappingText (← readInput))
  catch e =>
    report (.error e.toString)
