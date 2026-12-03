import CypherLean.WireValue
import CypherLean.Cypher.Semantics

/-!
# Wire format of the Cypher AST, graphs and values

Every AST node is an object with a kind tag `"k"`. Optional fields may be
absent or `null`. This decoder is part of the trusted boundary, like the
Graph IR decoder. It accepts the wire format used by the parser and spec runner.
-/

namespace CypherLean.Cypher

open Lean

namespace Wire

def field (j : WireValue) (k : String) : Except String WireValue := j.getObjVal? k

def opt (j : WireValue) (k : String) : Option WireValue :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def str (j : WireValue) (k : String) : Except String String := do (← field j k).getStr?
def bool (j : WireValue) (k : String) : Except String Bool := do (← field j k).getBool?
def arr (j : WireValue) (k : String) : Except String (Array WireValue) := do (← field j k).getArr?
def optStr (j : WireValue) (k : String) : Except String (Option String) :=
  match opt j k with
  | some v => some <$> v.getStr?
  | none => pure none
def strs (j : WireValue) (k : String) : Except String (List String) := do
  (← arr j k).toList.mapM (·.getStr?)

def literal (j : WireValue) : Except String Literal := do
  match ← str j "k" with
  | "null" => pure .null
  | "bool" => pure (.bool (← bool j "v"))
  | "int" =>
    let s ← str j "v"
    match s.toInt? with
    | some i => pure (.int i)
    | none => throw s!"invalid integer literal {s}"
  | "float" =>
    match opt j "bits" with
    | some (.str b) => match b.toNat? with
      | some n => pure (.float (Float.ofBits n.toUInt64))
      | none => throw s!"invalid float bits {b}"
    | _ =>
    match ← field j "v" with
    | .str "NaN" => pure (.float (0.0 / 0.0))
    | .str "Infinity" => pure (.float Value.posInf)
    | .str "-Infinity" => pure (.float (-Value.posInf))
    | .num n => pure (.float n.toFloat)
    | v => throw s!"invalid float literal {reprStr v}"
  | "string" => pure (.string (← str j "v"))
  | k => throw s!"unknown literal kind {k}"

def cmpOp : String → Except String CmpOp
  | "eq" => pure .eq | "ne" => pure .ne | "lt" => pure .lt | "le" => pure .le
  | "gt" => pure .gt | "ge" => pure .ge | s => throw s!"unknown comparison {s}"

def arithOp : String → Except String ArithOp
  | "add" => pure .add | "sub" => pure .sub | "mul" => pure .mul | "div" => pure .div
  | "mod" => pure .mod | "pow" => pure .pow | s => throw s!"unknown arithmetic operator {s}"

def strOp : String → Except String StrOp
  | "startsWith" => pure .startsWith | "endsWith" => pure .endsWith
  | "contains" => pure .contains | "regex" => pure .regex | s => throw s!"unknown string operator {s}"

def quantifier : String → Except String Quantifier
  | "all" => pure .all | "any" => pure .any | "none" => pure .none | "single" => pure .single
  | s => throw s!"unknown quantifier {s}"

def direction : String → Except String Direction
  | "left" => pure .left | "right" => pure .right | "both" => pure .both
  | s => throw s!"unknown direction {s}"

def sortDir : String → Except String SortDir
  | "asc" => pure .asc | "desc" => pure .desc | s => throw s!"unknown sort direction {s}"

def pair (j : WireValue) : Except String (WireValue × WireValue) := do
  match ← j.getArr? with
  | #[a, b] => pure (a, b)
  | _ => throw "expected a pair"

mutual
partial def expr (j : WireValue) : Except String Expr := do
  let e (k : String) := do expr (← field j k)
  let oe (k : String) : Except String (Option Expr) := match opt j k with
    | some v => some <$> expr v
    | none => pure none
  let es (k : String) := do (← arr j k).toList.mapM expr
  let arms (k : String) := do
    (← arr j k).toList.mapM fun p => do let (a, b) ← pair p; pure (← expr a, ← expr b)
  match ← str j "k" with
  | "lit" => pure (.lit (← literal (← field j "v")))
  | "param" => pure (.param (← str j "name"))
  | "var" => pure (.var (← str j "name"))
  | "list" => pure (.list (← es "items"))
  | "map" => pure (.map (← (← arr j "entries").toList.mapM fun p => do
      let (k, v) ← pair p; pure (← k.getStr?, ← expr v)))
  | "prop" => pure (.prop (← e "target") (← str j "key"))
  | "labels" => pure (.hasLabels (← e "target") (← strs j "labels"))
  | "index" => pure (.index (← e "target") (← e "idx"))
  | "slice" => pure (.slice (← e "target") (← oe "lo") (← oe "hi"))
  | "not" => pure (.not (← e "e"))
  | "neg" => pure (.neg (← e "e"))
  | "pos" => pure (.pos (← e "e"))
  | "and" => pure (.and (← e "a") (← e "b"))
  | "or" => pure (.or (← e "a") (← e "b"))
  | "xor" => pure (.xor (← e "a") (← e "b"))
  | "cmp" => pure (.cmp (← e "first") (← (← arr j "rest").toList.mapM fun p => do
      let (o, v) ← pair p; pure (← cmpOp (← o.getStr?), ← expr v)))
  | "arith" => pure (.arith (← arithOp (← str j "op")) (← e "a") (← e "b"))
  | "in" => pure (.inList (← e "a") (← e "b"))
  | "str" => pure (.strPred (← strOp (← str j "op")) (← e "a") (← e "b"))
  | "isNull" => pure (.isNull (← e "e"))
  | "isNotNull" => pure (.isNotNull (← e "e"))
  | "caseSimple" => pure (.caseSimple (← e "scrutinee") (← arms "arms") (← oe "else"))
  | "caseGeneric" => pure (.caseGeneric (← arms "arms") (← oe "else"))
  | "countStar" => pure .countStar
  | "fn" => pure (.fn (← str j "name") (← bool j "distinct") (← es "args"))
  | "listComp" => pure (.listComp (← str j "v") (← e "coll") (← oe "pred") (← oe "proj"))
  | "quant" => pure (.quant (← quantifier (← str j "q")) (← str j "v") (← e "coll") (← e "pred"))
  | "patternComp" => pure (.patternComp (← optStr j "pathVar") (← elem (← field j "pattern"))
      (← oe "pred") (← e "proj"))
  | "patternPred" => pure (.patternPred (← elem (← field j "pattern")))
  | "exists" =>
    let b ← field j "body"
    match opt b "query" with
    | some q => pure (.exists (.query (← query q)))
    | none => pure (.exists (.pattern (← (← arr b "pattern").toList.mapM part)
        (← match opt b "pred" with | some p => some <$> expr p | none => pure none)))
  | "reduce" => pure (.reduce (← str j "acc") (← e "init") (← str j "v") (← e "coll") (← e "step"))
  | k => throw s!"unknown expression kind {k}"

partial def nodePat (j : WireValue) : Except String NodePat := do
  pure (.mk (← optStr j "var") (← strs j "labels")
    (← match opt j "props" with | some p => some <$> expr p | none => pure none))

partial def relPat (j : WireValue) : Except String RelPat := do
  let range ← match opt j "range" with
    | some r => do
      let n (k : String) : Except String (Option Nat) := match opt r k with
        | some v => do pure (some (← v.getNat?))
        | none => pure none
      pure (some ⟨← n "min", ← n "max"⟩)
    | none => pure none
  pure (.mk (← optStr j "var") (← strs j "types") range (← direction (← str j "dir"))
    (← match opt j "props" with | some p => some <$> expr p | none => pure none))

partial def elem (j : WireValue) : Except String PatternElem := do
  pure (.mk (← nodePat (← field j "start")) (← (← arr j "chain").toList.mapM fun p => do
    let (r, n) ← pair p; pure (← relPat r, ← nodePat n)))

partial def part (j : WireValue) : Except String PatternPart := do
  pure (.mk (← optStr j "pathVar") (← elem (← field j "elem")))

partial def projection (j : WireValue) : Except String Projection := do
  let items ← (← arr j "items").toList.mapM fun i => do
    pure (Item.mk (← expr (← field i "e")) (← str i "name") (← bool i "explicit"))
  let order ← (← arr j "order").toList.mapM fun p => do
    let (e, d) ← pair p; pure (← expr e, ← sortDir (← d.getStr?))
  let oe (k : String) : Except String (Option Expr) := match opt j k with
    | some v => some <$> expr v
    | none => pure none
  pure (.mk (← bool j "distinct") (← bool j "star") items order (← oe "skip") (← oe "limit"))

private partial def setItem (j : WireValue) : Except String SetItem := do
  let v ← str j "var"
  match ← str j "k" with
  | "setProperty" => pure (.property v (← str j "key") (← expr (← field j "value")))
  | "setProperties" => pure (.properties v (← bool j "replace") (← expr (← field j "value")))
  | "setLabels" => pure (.labels v (← strs j "labels"))
  | k => throw s!"unknown SET item kind {k}"

private partial def removeItem (j : WireValue) : Except String RemoveItem := do
  let v ← str j "var"
  match ← str j "k" with
  | "removeProperty" => pure (.property v (← str j "key"))
  | "removeLabels" => pure (.labels v (← strs j "labels"))
  | k => throw s!"unknown REMOVE item kind {k}"

partial def clause (j : WireValue) : Except String Clause := do
  let pred : Except String (Option Expr) := match opt j "pred" with
    | some p => some <$> expr p
    | none => pure none
  match ← str j "k" with
  | "match" => pure (.match (← bool j "optional") (← (← arr j "pattern").toList.mapM part) (← pred))
  | "unwind" => pure (.unwind (← expr (← field j "e")) (← str j "v"))
  | "call" =>
    let args ← match opt j "args" with
      | some a => do pure (some (← (← a.getArr?).toList.mapM expr))
      | none => pure none
    let yields ← match opt j "yields" with
      | some ys => do pure (some (← (← ys.getArr?).toList.mapM fun p => do
          let (f, a) ← pair p; pure (← f.getStr?, ← a.getStr?)))
      | none => pure none
    pure (.call (← str j "proc") args yields (← pred))
  | "with" => pure (.with (← projection (← field j "proj")) (← pred))
  | "return" => pure (.return (← projection (← field j "proj")))
  | "merge" => pure (.merge (← part (← field j "pattern"))
      (← (← arr j "onCreate").toList.mapM setItem) (← (← arr j "onMatch").toList.mapM setItem))
  | "set" => pure (.set (← (← arr j "items").toList.mapM setItem))
  | "remove" => pure (.remove (← (← arr j "items").toList.mapM removeItem))
  | "create" => pure (.create (← (← arr j "pattern").toList.mapM part))
  | "delete" => pure (.delete (← (← arr j "exprs").toList.mapM expr)
      (← (opt j "detach").elim (pure false) WireValue.getBool?))
  | k => throw s!"unknown clause kind {k}"

partial def query (j : WireValue) : Except String Query := do
  let first ← (← arr j "first").toList.mapM clause
  let rest ← (← arr j "rest").toList.mapM fun p => do
    let (all, cs) ← pair p
    pure (← all.getBool?, ← (← cs.getArr?).toList.mapM clause)
  pure (.mk first rest)
end

/-! ## Values -/

partial def value (j : WireValue) : Except String Value := do
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .num n =>
    if n.exponent == 0 then pure (.int n.mantissa) else pure (.float n.toFloat)
  | .str s => pure (.string s)
  | .arr xs => pure (.list (← xs.toList.mapM value))
  | .obj kvs =>
    match (WireValue.foldFields kvs) (fun acc k v => acc ++ [(k, v)]) ([] : List (String × WireValue)) with
    | [("$float", .str "NaN")] => pure (.float (0.0 / 0.0))
    | [("$float", .str "Infinity")] => pure (.float Value.posInf)
    | [("$float", .str "-Infinity")] => pure (.float (-Value.posInf))
    | [("$float", .num n)] => pure (.float n.toFloat)
    | [("$bits", .str b)] => match b.toNat? with
      | some n => pure (.float (Float.ofBits n.toUInt64))
      | none => throw s!"invalid float bits {b}"
    | entries => pure (mkMap (← entries.mapM fun (k, v) => do pure (k, ← value v)))

/-- Values in the conformance harness notation: nodes and relationships by
labels/type and properties, paths as segments, non-finite floats tagged. -/
partial def render (G : Graph) : Value → WireValue
  | .null => .null
  | .bool b => .bool b
  | .int i => .num (WireNumber.fromInt i)
  | .float f => WireValue.mkObj [("$bits", .str (toString f.toBits.toNat))]
  | .string s => .str s
  | .list xs => .arr (xs.map (render G)).toArray
  | .map es => WireValue.mkObj (es.map fun (k, v) => (k, render G v))
  | .node i => renderNode G i
  | .rel i => renderRel G i
  | .date d => WireValue.mkObj [("$date", .str (Temporal.formatDate d))]
  | .localTime t => WireValue.mkObj [("$localtime", .str (Temporal.formatLocalTime t))]
  | .time t => WireValue.mkObj [("$time", .str (Temporal.formatTime t))]
  | .localDateTime dt => WireValue.mkObj [("$localdatetime", .str (Temporal.formatLocalDateTime dt))]
  | .dateTime dt => WireValue.mkObj [("$datetime", .str (Temporal.formatDateTime dt))]
  | .duration d => WireValue.mkObj [("$duration", .str (Temporal.formatDuration d))]
  | .path s steps =>
    let segs := (steps.foldl (fun (acc : List WireValue × Nat) (rid, nxt) =>
      let dir := match G.rel? rid with
        | some r => if r.src == acc.2 then "forward" else "backward"
        | none => "forward"
      (acc.1 ++ [WireValue.mkObj [("direction", dir), ("relationship", renderRel G rid),
        ("node", renderNode G nxt)]], nxt)) ([], s)).1
    WireValue.mkObj [("$path", WireValue.mkObj [("start", renderNode G s), ("segments", .arr segs.toArray)])]
where
  props (ps : List (String × Value)) : WireValue :=
    WireValue.mkObj ((ps.filter (!·.2.isNull)).map fun (k, v) => (k, render G v))
  renderNode (G : Graph) (i : Nat) : WireValue :=
    match G.node? i with
    | some n => WireValue.mkObj [("$node", WireValue.mkObj [
        ("labels", .arr ((n.labels.mergeSort (fun a b => decide (a ≤ b))).map WireValue.str).toArray),
        ("properties", props n.props)])]
    | none => .null
  renderRel (G : Graph) (i : Nat) : WireValue :=
    match G.rel? i with
    | some r => WireValue.mkObj [("$relationship", WireValue.mkObj [("type", .str r.type),
        ("properties", props r.props)])]
    | none => .null

end Wire

end CypherLean.Cypher
