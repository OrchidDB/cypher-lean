import CypherLean.Lower

/-!
# The compiler pipeline and its wire format
-/

namespace CypherLean

open Lean

structure Request where
  plan : GraphIR.Plan
  mapping : Mapping


instance : FromWire Request where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "plan", ← value.getObjValAs? _ "mapping"⟩

namespace Sql

/-- Annotate FROM entries with physical join predicates, returning the remaining WHERE filters. -/
abbrev JoinLayout := Nat → List From → List Expr → List (From × List Expr) × List Expr

structure WireOptions where
  joins : JoinLayout
  mapping : Option Mapping

mutual
partial def Expr.wireWithJoins (opts : WireOptions) (stack : TypeStack) : Expr → WireValue
  | .col l p c => WireValue.mkObj [("col", WireValue.mkObj [("lvl", l), ("pos", p), ("column", c)])]
  | .lit v => WireValue.mkObj [("lit", toWire v)]
  | .cmp op a b => WireValue.mkObj [("cmp", WireValue.mkObj [("op", toWire op), ("a", a.wireWithJoins opts stack), ("b", b.wireWithJoins opts stack)])]
  | .arith op a b => WireValue.mkObj [("arith", WireValue.mkObj [("op", toWire op), ("a", a.wireWithJoins opts stack), ("b", b.wireWithJoins opts stack)])]
  | .and a b => WireValue.mkObj [("and", WireValue.mkObj [("a", a.wireWithJoins opts stack), ("b", b.wireWithJoins opts stack)])]
  | .or a b => WireValue.mkObj [("or", WireValue.mkObj [("a", a.wireWithJoins opts stack), ("b", b.wireWithJoins opts stack)])]
  | .not a => WireValue.mkObj [("not", a.wireWithJoins opts stack)]
  | .isNull a => WireValue.mkObj [("isNull", a.wireWithJoins opts stack)]
  | .isNotNull a => WireValue.mkObj [("isNotNull", a.wireWithJoins opts stack)]
  | .caseWhen arms d => WireValue.mkObj [("case", WireValue.mkObj [
      ("arms", WireValue.arr (arms.map fun p => WireValue.arr #[p.1.wireWithJoins opts stack, p.2.wireWithJoins opts stack]).toArray), ("else", d.wireWithJoins opts stack)])]
  | .array xs => WireValue.mkObj [("array", WireValue.arr (xs.map (Expr.wireWithJoins opts stack)).toArray)]
  | .size a => WireValue.mkObj [("size", a.wireWithJoins opts stack)]
  | .abs a => WireValue.mkObj [("abs", a.wireWithJoins opts stack)]
  | .strPred op a b => WireValue.mkObj [("strPred", WireValue.mkObj [("op", toWire op), ("a", a.wireWithJoins opts stack), ("b", b.wireWithJoins opts stack)])]
  | .fn "cypher_in" [x, xs] =>
    match opts.mapping.bind (fun m => membershipType m stack x xs) with
    | some ty => WireValue.mkObj [("arrayContains", WireValue.mkObj [
        ("elementType", toWire ty), ("value", x.wireWithJoins opts stack),
        ("array", xs.wireWithJoins opts stack)])]
    | none => WireValue.mkObj [("fn", WireValue.mkObj [("name", "cypher_in"),
        ("args", WireValue.arr #[(x.wireWithJoins opts stack), (xs.wireWithJoins opts stack)])])]
  | .fn name xs => WireValue.mkObj [("fn", WireValue.mkObj [("name", toWire name), ("args", WireValue.arr (xs.map (Expr.wireWithJoins opts stack)).toArray)])]
  | .countStar => "countStar"
  | .agg fn a => WireValue.mkObj [("agg", WireValue.mkObj [("fn", toWire fn), ("arg", a.wireWithJoins opts stack)])]
  | .exists q => WireValue.mkObj [("exists", q.wireWithJoins opts stack)]
  | .sub q => WireValue.mkObj [("sub", q.wireWithJoins opts stack)]

partial def Item.wireWithJoins (opts : WireOptions) (stack : TypeStack) : Item → WireValue
  | .table n => WireValue.mkObj [("table", n)]
  | .derived q => WireValue.mkObj [("derived", q.wireWithJoins opts stack.dropLast)]
  | .unnest e =>
    let input := ("unnest", e.wireWithJoins opts stack)
    match opts.mapping.bind (fun m => e.outputType m stack) with
    | some .jsonb => WireValue.mkObj [input, ("jsonbInput", toWire true)]
    | _ => WireValue.mkObj [input]
  | .lateral q => WireValue.mkObj [("lateral", q.wireWithJoins opts stack)]
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
    WireValue.mkObj [("recTrail", WireValue.mkObj [
      ("edgeTable", toWire et),
      ("near", toWire near),
      ("far", toWire far),
      ("edgeId", toWire eid),
      ("targetTable", toWire tt),
      ("targetKey", toWire tk),
      ("targetCols", toWire tc),
      ("minDepth", toWire minD),
      ("srcKey", WireValue.arr (sk.map (Expr.wireWithJoins opts stack)).toArray),
      ("srcCols", WireValue.arr (sc.map fun p => WireValue.mkObj [("name", toWire p.1), ("expr", p.2.wireWithJoins opts stack)]).toArray),
      ("priorIds", WireValue.arr (prior.map fun xs => WireValue.arr (xs.map (Expr.wireWithJoins opts stack)).toArray).toArray),
      ("keyFilters", WireValue.arr (kf.map fun p => WireValue.mkObj [("index", toWire p.1), ("expr", p.2.wireWithJoins opts stack)]).toArray)
    ])]
  | .magicRecTrail seed et near far eid tt tk tc minD kf =>
    WireValue.mkObj [("magicRecTrail", WireValue.mkObj [
      ("seed", seed.wireWithJoins opts stack.dropLast),
      ("edgeTable", toWire et),
      ("near", toWire near),
      ("far", toWire far),
      ("edgeId", toWire eid),
      ("targetTable", toWire tt),
      ("targetKey", toWire tk),
      ("targetCols", toWire tc),
      ("minDepth", toWire minD),
      ("keyFilters", WireValue.arr (kf.map fun p => WireValue.mkObj [("index", toWire p.1), ("expr", p.2.wireWithJoins opts stack)]).toArray)
    ])]
  | .reach et near far tt tk sk =>
    WireValue.mkObj [("reach", WireValue.mkObj [
      ("edgeTable", toWire et),
      ("near", toWire near),
      ("far", toWire far),
      ("targetTable", toWire tt),
      ("targetKey", toWire tk),
      ("srcKey", WireValue.arr (sk.map (Expr.wireWithJoins opts stack)).toArray)
    ])]
  | .minDepthReach et near far tt tk sk =>
    WireValue.mkObj [("minDepthReach", WireValue.mkObj [
      ("edgeTable", toWire et),
      ("near", toWire near),
      ("far", toWire far),
      ("targetTable", toWire tt),
      ("targetKey", toWire tk),
      ("srcKey", WireValue.arr (sk.map (Expr.wireWithJoins opts stack)).toArray)
    ])]
  | .windowAgg tbl partCols winFn winAlias =>
    WireValue.mkObj [("windowAgg", WireValue.mkObj [
      ("tableName", toWire tbl),
      ("partCols", toWire partCols),
      ("winFn", match winFn with
        | none => WireValue.null
        | some (fn, argCol) => WireValue.mkObj [("fn", toWire fn), ("argCol", toWire argCol)]),
      ("winAlias", toWire winAlias)
    ])]

partial def From.wireWithJoins (opts : WireOptions) (stack : TypeStack) : From → WireValue
  | .item i => WireValue.mkObj [("item", i.wireWithJoins opts stack)]
  | .leftJoin is on => WireValue.mkObj [("leftJoin", WireValue.mkObj [
      ("items", WireValue.arr (is.map (Item.wireWithJoins opts stack)).toArray), ("on", on.wireWithJoins opts stack)])]

partial def Select.wireWithJoins (opts : WireOptions) (outer : TypeStack) : Select → WireValue
  | .mk d items froms filter grp ord off lim =>
    let level := (opts.mapping.bind (fun m => fromColumns m outer [] froms)).getD []
    let stack := outer ++ [level]
    let (joins, where_) := opts.joins outer.length froms filter
    let renderedFrom := joins.map fun
      | (.item i, on@(_ :: _)) => WireValue.mkObj [("innerJoin", WireValue.mkObj [
          ("item", i.wireWithJoins opts stack),
          ("on", WireValue.arr (on.map (Expr.wireWithJoins opts stack)).toArray)])]
      | (f, _) => f.wireWithJoins opts stack
    WireValue.mkObj [
      ("distinct", d),
      ("items", WireValue.arr (items.map fun p => WireValue.mkObj [("expr", p.1.wireWithJoins opts stack), ("name", p.2)]).toArray),
      ("from", WireValue.arr renderedFrom.toArray),
      ("filter", WireValue.arr (where_.map (Expr.wireWithJoins opts stack)).toArray),
      ("groupBy", match grp with
        | some ks => WireValue.arr (ks.map (Expr.wireWithJoins opts stack)).toArray
        | none => WireValue.null),
      ("orderBy", WireValue.arr (ord.map fun k => WireValue.mkObj [("ordinal", k.1), ("dir", toWire k.2.1),
        ("nulls", toWire k.2.2)]).toArray),
      ("offset", off), ("limit", toWire lim)]
  | .unionAll names a b => WireValue.mkObj [("unionAll", WireValue.mkObj [("names", toWire names),
      ("left", a.wireWithJoins opts outer), ("right", b.wireWithJoins opts outer)])]
end

private def logicalWire : WireOptions :=
  ⟨fun _ froms filter => (froms.map (·, []), filter), none⟩

/-- Serialize the logical SQL IR without physical join annotations. -/
def Select.wire : Select → WireValue := Select.wireWithJoins logicalWire []

def Expr.wire : Expr → WireValue := Expr.wireWithJoins logicalWire []

def Item.wire : Item → WireValue := Item.wireWithJoins logicalWire []

def From.wire : From → WireValue := From.wireWithJoins logicalWire []

end Sql

/-- Decode a request, refusing a plan whose JSON carries anything the mirror
does not read: the decoded plan must re-encode to exactly the JSON received. -/
def decode (value : WireValue) : Except String Request := do
  let req : Request ← fromWire? value
  let sent ← value.getObjVal? "plan"
  unless toWire req.plan == sent do
    throw "internal: the Graph IR has fields or values that the Lean mirror does not read"
  pure req

def compile (req : Request) : Except String Sql.Query :=
  lowerPlan req.mapping req.plan

end CypherLean
