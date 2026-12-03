import CypherLean.WireValue
import CypherLean.Gremlin.Graph

/-!
# Wire encoding of Gremlin values and graphs

Values travel as S-expressions (see `CypherLean.SExpr`). Strings, booleans and
null are native; everything else is a single-entry tagged map, so Java numeric
types survive the trip:

| value | wire |
|---|---|
| Byte/Short/Integer/Long/BigInteger | `(map (b "1"))` `(s ..)` `(i ..)` `(l ..)` `(n ..)` |
| Float / Double | `(map (f "<IEEE single bits>"))` `(map (d "<IEEE double bits>"))` |
| BigDecimal | `(map (m (list "<unscaled>" "<scale>")))` |
| List / Set / Map | `(list ..)` `(map (set (list ..)))` `(map (map (list (list k v) ..)))` |
| Vertex / Edge | `(map (v <id>))` `(map (e <id>))` |
| VertexProperty / Property | `(map (vp (list <id> "key" <value>)))` `(map (p (list "key" <value>)))` |
| Path | `(map (path (list ..)))` |
| T / Direction / Merge / other enums | `(map (t "label"))` `(map (D "OUT"))` `(map (M "onCreate"))` `(map (enum "Order.asc"))` |
| Date | `(map (dt "<epoch millis>"))` |
| P (parameters only) | `(map (P (list "within" <value>)))` |

A graph is `(map (vertices (list V ..)) (edges (list E ..)))` with
`V = (map (id <v>) (label "..") (props (list (map (id <v>) (key "..") (value <v>) (meta (list (list "k" <v>) ..))) ..)))`
and `E = (map (id <v>) (label "..") (out <v>) (in <v>) (props (list (list "k" <v>) ..)))`.
-/

namespace CypherLean.Gremlin.Wire

open CypherLean

def tag (name : String) (v : WireValue) : WireValue := .obj [(name, v)]

private def intOf (w : WireValue) : Except String Int := do
  match w with
  | .str s => match s.toInt? with
    | some i => pure i
    | none => throw s!"expected an integer string, got {s}"
  | .num ⟨i, 0⟩ => pure i
  | _ => throw "expected an integer"

partial def encode : Value → WireValue
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | .num (.int k v) => tag k.tag (.str (toString v))
  | .num (.double v) => tag "d" (.str (toString v.toBits.toNat))
  | .num (.float v) => tag "f" (.str (toString v.toFloat32.toBits.toNat))
  | .num (.dec u s) => tag "m" (.arr #[.str (toString u), .str (toString s)])
  | .list xs => .arr (xs.map encode)
  | .set xs => tag "set" (.arr (xs.map encode))
  | .map kvs => tag "map" (.arr (kvs.map fun (k, v) => .arr #[encode k, encode v]))
  | .entry k v => tag "map" (.arr #[.arr #[encode k, encode v]])
  | .vertex i => tag "v" (encode i)
  | .edge i => tag "e" (encode i)
  | .vprop i k v _ => tag "vp" (.arr #[encode i, .str k, encode v])
  | .prop k v _ => tag "p" (.arr #[.str k, encode v])
  | .path os => tag "path" (.arr (os.map (encode ·.1)))
  | .token "T" n => tag "t" (.str n)
  | .token "Direction" n => tag "D" (.str n)
  | .token "Merge" n => tag "M" (.str n)
  | .token k n => tag "enum" (.str (k ++ "." ++ n))
  | .date ms => tag "dt" (.str (toString ms))
  | .pred _ => tag "enum" (.str "P")

mutual
partial def decode (w : WireValue) : Except String Value := do
  match w with
  | .null => return .null
  | .bool b => return .bool b
  | .str s => return .str s
  | .num ⟨i, 0⟩ => return .num (.int (if -2147483648 ≤ i && i ≤ 2147483647 then .int else .long) i)
  | .num n => return .num (.double n.toFloat)
  | .arr xs => return .list (← xs.mapM decode)
  | .obj [(t, v)] => decodeTagged t v
  | .obj _ => throw "expected a tagged value"

partial def decodeTagged (t : String) (v : WireValue) : Except String Value := do
  match t with
  | "b" => return .num (.int .byte (← intOf v))
  | "s" => return .num (.int .short (← intOf v))
  | "i" => return .num (.int .int (← intOf v))
  | "l" => return .num (.int .long (← intOf v))
  | "n" => return .num (.int .big (← intOf v))
  | "d" => return .num (.double (Float.ofBits (UInt64.ofNat ((← intOf v) % (2 ^ 64 : Int)).toNat)))
  | "f" => return .num (.float (Float32.ofBits (UInt32.ofNat ((← intOf v) % (2 ^ 32 : Int)).toNat)).toFloat)
  | "m" =>
    let #[u, s] ← v.getArr? | throw "bad BigDecimal"
    return .num (.dec (← intOf u) (← intOf s))
  | "set" => return .set (← (← v.getArr?).mapM decode)
  | "map" =>
    let kvs ← (← v.getArr?).mapM fun kv => do
      let #[k, x] ← kv.getArr? | throw "bad map entry"
      return (← decode k, ← decode x)
    return .map kvs
  | "v" => return .vertex (← decode v)
  | "e" => return .edge (← decode v)
  | "vp" =>
    let #[i, k, x] ← v.getArr? | throw "bad vertex property"
    return .vprop (← decode i) (← k.getStr?) (← decode x) .null
  | "p" =>
    let #[k, x] ← v.getArr? | throw "bad property"
    return .prop (← k.getStr?) (← decode x) .null
  | "path" => return .path ((← (← v.getArr?).mapM decode).map (·, #[]))
  | "t" => return .token "T" (← v.getStr?)
  | "D" => return .token "Direction" (← v.getStr?)
  | "M" => return .token "Merge" (← v.getStr?)
  | "dt" => return .date (← intOf v)
  | "P" =>
    let #[op, x] ← v.getArr? | throw "bad predicate"
    let op ← op.getStr?
    let x ← decode x
    let p : Pred := match op, x with
      | "within", .list xs => .within xs
      | "within", x => .within #[x]
      | "without", .list xs => .without xs
      | "without", x => .without #[x]
      | op, x => .cmp op x
    return .pred p
  | _ => throw s!"unknown value tag {t}"
end

private def field (w : WireValue) (k : String) : Except String WireValue := w.getObjVal? k

def decodeGraph (w : WireValue) : Except String Graph := do
  let mut g : Graph := {}
  for v in ← (← field w "vertices").getArr? do
    let id ← decode (← field v "id")
    g ← g.addVertex id (← (← field v "label").getStr?)
    let vi := g.vertices.size - 1
    for p in ← (← field v "props").getArr? do
      let meta ← (← (← field p "meta").getArr?).mapM fun kv => do
        let #[k, x] ← kv.getArr? | throw "bad meta-property"
        return (← k.getStr?, ← decode x)
      g := g.addVProp vi { id := ← decode (← field p "id"), key := ← (← field p "key").getStr?,
                           value := ← decode (← field p "value"), meta }
  for e in ← (← field w "edges").getArr? do
    let id ← decode (← field e "id")
    let some o := g.vertexIdx? (← decode (← field e "out")) | throw "edge with unknown out vertex"
    let some i := g.vertexIdx? (← decode (← field e "in")) | throw "edge with unknown in vertex"
    g ← g.addEdge id (← (← field e "label").getStr?) o i
    let ei := g.edges.size - 1
    for kv in ← (← field e "props").getArr? do
      let #[k, x] ← kv.getArr? | throw "bad edge property"
      g := g.setEdgeProp ei (← k.getStr?) (← decode x)
  return g

def encodeGraph (g : Graph) : WireValue :=
  let vs := g.vertices.map fun v => WireValue.mkObj [
    ("id", encode v.id), ("label", .str v.label),
    ("props", .arr (v.props.map fun p => WireValue.mkObj [
      ("id", encode p.id), ("key", .str p.key), ("value", encode p.value),
      ("meta", .arr (p.meta.map fun (k, x) => .arr #[.str k, encode x]))]))]
  let es := g.edges.map fun e => WireValue.mkObj [
    ("id", encode e.id), ("label", .str e.label),
    ("out", encode (g.vertices[e.outV]!).id), ("in", encode (g.vertices[e.inV]!).id),
    ("props", .arr (e.props.map fun (k, x) => .arr #[.str k, encode x]))]
  WireValue.mkObj [("vertices", .arr vs), ("edges", .arr es)]

end CypherLean.Gremlin.Wire
