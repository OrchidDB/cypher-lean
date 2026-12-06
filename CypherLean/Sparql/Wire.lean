import CypherLean.SExpr
import CypherLean.Sparql.Parser
import CypherLean.Sparql.Eval

/-!
# Wire protocol of the SPARQL spec server

One S-expression request per line, one reply per line.

Requests:
* `(map (op "parse") (query "...") (base "..."))` replies
  `(map (form "select") (from (list iri...)) (from_named (list iri...)))` or `(map (parse_error "..."))`.
* `(map (op "query") (query "...") (base "...") (default (list triple...))
   (named (list (list "iri" (list triple...)))) (graphs (list (list "iri" (list triple...))))
   (now "dateTime") (seed n))` evaluates the query. The dataset is `default`/`named`,
  unless the query has FROM / FROM NAMED, in which case its graphs are taken from
  `graphs` by IRI (a missing graph is empty).
  Replies `(map (kind "select") (vars (list ...)) (rows (list (map (var term) ...))))`,
  `(map (kind "ask") (boolean b))`, `(map (kind "graph") (triples (list triple...)))`,
  `(map (parse_error "..."))` or `(map (error "..."))`.

Terms: `(map (iri "..."))`, `(map (bnode "label"))`, `(map (lit "lex") (dt "iri") (lang "tag"))`
(`lang` omitted when empty). Triples: `(list s p o)`.
-/

namespace CypherLean.Sparql.Wire

open CypherLean

def termWire : Term → WireValue
  | .iri i => WireValue.mkObj [("iri", .str i)]
  | .bnode b => WireValue.mkObj [("bnode", .str b)]
  | .lit lex dt lang =>
    WireValue.mkObj ([("lit", .str lex), ("dt", .str (if lang.isEmpty then dt else rdfLangString))] ++
      (if lang.isEmpty then [] else [("lang", .str lang)]))

def field? (v : WireValue) (k : String) : Option WireValue := (v.getObjVal? k).toOption

def termOf (v : WireValue) : Except String Term := do
  if let some i := field? v "iri" then return .iri (← i.getStr?)
  if let some b := field? v "bnode" then return .bnode (← b.getStr?)
  if let some l := field? v "lit" then
    let lex ← l.getStr?
    let lang ← match field? v "lang" with | some x => x.getStr? | none => pure ""
    let dt ← match field? v "dt" with | some x => x.getStr? | none => pure xsdString
    return if lang.isEmpty then .lit lex dt "" else .lit lex rdfLangString lang
  throw "expected a term"

def tripleOf (v : WireValue) : Except String Triple := do
  let #[s, p, o] ← v.getArr? | throw "expected a triple"
  return (← termOf s, ← termOf p, ← termOf o)

def graphOf (v : WireValue) : Except String Graph := do
  (← v.getArr?).mapM tripleOf

def namedOf (v : Option WireValue) : Except String (List (String × Graph)) := do
  let some v := v | return []
  (← v.getArr?).toList.mapM fun e => do
    let #[n, g] ← e.getArr? | throw "expected (list iri graph)"
    return (← n.getStr?, ← graphOf g)

def tripleWire (t : Triple) : WireValue := .arr #[termWire t.1, termWire t.2.1, termWire t.2.2]

def errorWire (k msg : String) : WireValue := WireValue.mkObj [(k, .str msg)]

def formName : Form → String
  | .select .. => "select" | .ask => "ask" | .construct _ => "construct" | .describe .. => "describe"

def reply (msg : WireValue) : Except String WireValue := do
  let op ← (← msg.getObjVal? "op").getStr?
  let text ← (← msg.getObjVal? "query").getStr?
  let base ← match field? msg "base" with | some b => b.getStr? | none => pure ""
  if op == "parse_update" then
    match Parser.parseUpdate text base with
    | .error e => return errorWire "parse_error" e
    | .ok req =>
      return WireValue.mkObj [("ok", .bool true), ("ops", toWire req.ops.length)]
  if op == "update" then
    match Parser.parseUpdate text base with
    | .error e => return errorWire "parse_error" e
    | .ok req =>
      let dflt ← match field? msg "default" with | some g => graphOf g | none => pure #[]
      let named ← namedOf (field? msg "named")
      let pool ← namedOf (field? msg "graphs")
      let now ← match field? msg "now" with
        | some n => pure (Term.lit (← n.getStr?) xsdDateTime "")
        | none => pure (Term.lit "2000-01-01T00:00:00Z" xsdDateTime "")
      let seed ← match field? msg "seed" with | some s => s.getNat? | none => pure 1
      match runUpdate req { dflt, named } pool now (UInt64.ofNat seed) with
      | .error e => return errorWire "error" e
      | .ok ds' =>
        let namedWire := ds'.named.map fun (iri, g) =>
          WireValue.arr #[.str iri, .arr (g.map tripleWire)]
        return WireValue.mkObj [
          ("kind", .str "update"),
          ("default", .arr (ds'.dflt.map tripleWire)),
          ("named", .arr namedWire.toArray)]
  match Parser.parse text base with
  | .error e => return errorWire "parse_error" e
  | .ok q =>
    if op == "parse" then
      -- static checks belong to the syntax
      if let .error e := translate q then return errorWire "parse_error" e
      return WireValue.mkObj [("form", .str (formName q.form)),
        ("from", .arr (q.fromGraphs.map WireValue.str).toArray),
        ("from_named", .arr (q.fromNamed.map WireValue.str).toArray),
        ("order_vars", .arr ((q.orderBy.foldl (fun acc (_, e) => acc ++ e.freeVars) []).eraseDups.map WireValue.str).toArray)]
    if op != "query" then throw s!"unknown op {op}"
    if let .error e := translate q then return errorWire "parse_error" e
    let dflt ← match field? msg "default" with | some g => graphOf g | none => pure #[]
    let named ← namedOf (field? msg "named")
    let pool ← namedOf (field? msg "graphs")
    let ds : Dataset :=
      if q.fromGraphs.isEmpty && q.fromNamed.isEmpty then { dflt, named }
      else
        { dflt := q.fromGraphs.foldl (fun acc i => acc ++ (pool.lookup i).getD #[]) #[]
          named := q.fromNamed.eraseDups.map fun i => (i, (pool.lookup i).getD #[]) }
    let now ← match field? msg "now" with
      | some n => pure (Term.lit (← n.getStr?) xsdDateTime "")
      | none => pure (Term.lit "2000-01-01T00:00:00Z" xsdDateTime "")
    let seed ← match field? msg "seed" with | some s => s.getNat? | none => pure 1
    match runQuery q ds now (UInt64.ofNat seed) with
    | .error e => return errorWire "error" e
    | .ok (.select vars rows) =>
      return WireValue.mkObj [("kind", .str "select"), ("vars", .arr (vars.map WireValue.str).toArray),
        ("rows", .arr (rows.map fun μ => WireValue.mkObj (μ.eraseDups.filterMap fun (v, t) =>
            if vars.contains v then some (v, termWire t) else none)))]
    | .ok (.ask b) => return WireValue.mkObj [("kind", .str "ask"), ("boolean", .bool b)]
    | .ok (.graph ts) => return WireValue.mkObj [("kind", .str "graph"), ("triples", .arr (ts.map tripleWire))]

def handle (line : String) : String :=
  let r := match SExpr.decode line with
    | .ok msg => match reply msg with
      | .ok v => v
      | .error e => errorWire "error" e
    | .error e => errorWire "error" e
  SExpr.encode r

end CypherLean.Sparql.Wire
