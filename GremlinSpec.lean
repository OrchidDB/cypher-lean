import CypherLean.SExpr
import CypherLean.Gremlin.Parser
import CypherLean.Gremlin.Semantics
import CypherLean.Gremlin.Wire

/-!
# `gremlin-spec`: the Gremlin reference evaluator as a line server

Reads one S-expression request per line on stdin and writes one reply line:

* `(map (op "load") (name "modern") (graph <graph>))` → `(map (ok true))`
  stores a named graph (wire format in `CypherLean.Gremlin.Wire`).
* `(map (op "init") (base "empty") (init (list "<traversal>" ..)) (as "__init"))`
  runs fixture traversals in setup mode (the only mode accepting `addV`/`addE`/
  `property`) on a copy of `base`, stores the result as `as`, and replies
  `(map (graph <graph>))` so the client can resolve element references.
* `(map (op "scenario") (graph "modern") (params (map (xx1 <value>) ..)) (traversal "<text>") (mode "list"|"next"))`
  evaluates a read-only traversal: `(map (results (list <value> ..)))`, or
  `(map (error ".."))` / `(map (parse_error ".."))`. With mode `next`, the first
  result is unrolled the way TinkerPop's feature runner does (collections into
  elements, maps into single-entry maps, paths into their objects).
* `(map (op "parse") (traversal "<text>"))` → `(map (ok true))` or a parse error.
-/

open CypherLean CypherLean.Gremlin

private def errorWire (k msg : String) : WireValue := WireValue.mkObj [(k, .str msg)]

private def str (msg : WireValue) (k : String) : Except String String := do
  (← msg.getObjVal? k).getStr?

private def opt (msg : WireValue) (k : String) : Option WireValue := (msg.getObjVal? k).toOption

/-- `iterated next`: unroll the first result like TinkerPop's feature runner. -/
private def unrollNext (rs : Array Value) : Array Value :=
  match rs[0]? with
  | none => #[]
  | some (Value.list xs) | some (Value.set xs) => xs
  | some (.map kvs) => kvs.map fun (k, v) => .map #[(k, v)]
  | some (.path os) => os.map (·.1)
  | some v => #[v]

private def runScenario (graphs : Array (String × Graph)) (msg : WireValue) :
    WireValue × Option Graph := Id.run do
  let gname := (str msg "graph").toOption.getD "empty"
  let some (_, g) := graphs.find? (·.1 == gname) | return (errorWire "error" s!"unknown graph {gname}", none)
  let text := (str msg "traversal").toOption.getD ""
  let mode := (str msg "mode").toOption.getD "list"
  let writable := match opt msg "writable" with
    | some (.bool b) => b
    | _ => true
  let params : Except String (Array (String × Value)) := match opt msg "params" with
    | some (.obj fs) => fs.toArray.mapM fun (k, v) => do return (k, ← Wire.decode v)
    | _ => pure #[]
  let params ← match params with
    | .ok p => p
    | .error e => return (errorWire "error" s!"bad parameters: {e}", none)
  let t ← match Parser.parse text with
    | .ok t => t
    | .error e => return (errorWire "parse_error" e, none)
  match (evalTraversal t).run { graph := g, params, writable } with
  | .ok (rs, st) =>
    let rs := if mode == "next" then unrollNext rs else rs
    (WireValue.mkObj [("results", .arr (rs.map Wire.encode))], some st.graph)
  | .error e => (errorWire "error" e, none)

private def runInit (graphs : Array (String × Graph)) (msg : WireValue) :
    Except String (Graph × WireValue) := do
  let base ← str msg "base"
  let some (_, g) := graphs.find? (·.1 == base) | throw s!"unknown graph {base}"
  let mut g := g
  for w in ← (← msg.getObjVal? "init").getArr? do
    let text ← w.getStr?
    let t ← Parser.parse text
    let ((_, st)) ← (evalTraversal t).run { graph := g, writable := true }
    g := st.graph
  return (g, Wire.encodeGraph g)

private def putGraph (graphs : Array (String × Graph)) (name : String) (g : Graph) : Array (String × Graph) :=
  (graphs.filter (·.1 != name)).push (name, g)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut graphs : Array (String × Graph) := #[("empty", {})]
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.trim.isEmpty then continue
    let reply ← match SExpr.decode line with
      | .error e => pure (errorWire "error" e)
      | .ok msg =>
        match str msg "op" with
        | .ok "load" =>
          match (do pure (← str msg "name", ← Wire.decodeGraph (← msg.getObjVal? "graph"))) with
          | .ok (n, g) =>
            graphs := putGraph graphs n g
            pure (WireValue.mkObj [("ok", .bool true)])
          | .error e => pure (errorWire "error" e)
        | .ok "init" =>
          match runInit graphs msg with
          | .ok (g, w) =>
            graphs := putGraph graphs ((str msg "as").toOption.getD "__init") g
            pure (WireValue.mkObj [("graph", w)])
          | .error e => pure (errorWire "error" e)
        | .ok "scenario" =>
          let (w, g?) := runScenario graphs msg
          if let (some saveAs, some g') := ((str msg "save_as").toOption, g?) then
            graphs := putGraph graphs saveAs g'
          pure w
        | .ok "parse" =>
          match str msg "traversal" >>= Parser.parse with
          | .ok _ => pure (WireValue.mkObj [("ok", .bool true)])
          | .error e => pure (errorWire "parse_error" e)
        | _ => pure (errorWire "error" "unknown op")
    stdout.putStrLn (SExpr.encode reply)
    stdout.flush
