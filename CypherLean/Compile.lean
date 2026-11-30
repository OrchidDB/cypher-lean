import CypherLean.Lower

/-!
# The compiler pipeline and its wire format
-/

namespace CypherLean

open Lean

structure Request where
  plan : GraphIR.Plan
  mapping : Mapping
  deriving FromJson

namespace Sql

/-- Annotate FROM entries with physical join predicates, returning the remaining WHERE filters. -/
abbrev JoinLayout := Nat → List From → List Expr → List (From × List Expr) × List Expr

structure WireOptions where
  joins : JoinLayout
  mapping : Option Mapping

mutual
partial def Expr.jsonWithJoins (opts : WireOptions) (stack : TypeStack) : Expr → Json
  | .col l p c => Json.mkObj [("col", Json.mkObj [("lvl", l), ("pos", p), ("column", c)])]
  | .lit v => Json.mkObj [("lit", toJson v)]
  | .cmp op a b => Json.mkObj [("cmp", Json.mkObj [("op", toJson op), ("a", a.jsonWithJoins opts stack), ("b", b.jsonWithJoins opts stack)])]
  | .arith op a b => Json.mkObj [("arith", Json.mkObj [("op", toJson op), ("a", a.jsonWithJoins opts stack), ("b", b.jsonWithJoins opts stack)])]
  | .and a b => Json.mkObj [("and", Json.mkObj [("a", a.jsonWithJoins opts stack), ("b", b.jsonWithJoins opts stack)])]
  | .or a b => Json.mkObj [("or", Json.mkObj [("a", a.jsonWithJoins opts stack), ("b", b.jsonWithJoins opts stack)])]
  | .not a => Json.mkObj [("not", a.jsonWithJoins opts stack)]
  | .isNull a => Json.mkObj [("isNull", a.jsonWithJoins opts stack)]
  | .isNotNull a => Json.mkObj [("isNotNull", a.jsonWithJoins opts stack)]
  | .caseWhen arms d => Json.mkObj [("case", Json.mkObj [
      ("arms", Json.arr (arms.map fun p => Json.arr #[p.1.jsonWithJoins opts stack, p.2.jsonWithJoins opts stack]).toArray), ("else", d.jsonWithJoins opts stack)])]
  | .array xs => Json.mkObj [("array", Json.arr (xs.map (Expr.jsonWithJoins opts stack)).toArray)]
  | .size a => Json.mkObj [("size", a.jsonWithJoins opts stack)]
  | .abs a => Json.mkObj [("abs", a.jsonWithJoins opts stack)]
  | .strPred op a b => Json.mkObj [("strPred", Json.mkObj [("op", toJson op), ("a", a.jsonWithJoins opts stack), ("b", b.jsonWithJoins opts stack)])]
  | .fn "cypher_in" [x, xs] =>
    match opts.mapping.bind (fun m => membershipType m stack x xs) with
    | some ty => Json.mkObj [("arrayContains", Json.mkObj [
        ("elementType", toJson ty), ("value", x.jsonWithJoins opts stack),
        ("array", xs.jsonWithJoins opts stack)])]
    | none => Json.mkObj [("fn", Json.mkObj [("name", "cypher_in"),
        ("args", Json.arr #[(x.jsonWithJoins opts stack), (xs.jsonWithJoins opts stack)])])]
  | .fn name xs => Json.mkObj [("fn", Json.mkObj [("name", toJson name), ("args", Json.arr (xs.map (Expr.jsonWithJoins opts stack)).toArray)])]
  | .countStar => "countStar"
  | .agg fn a => Json.mkObj [("agg", Json.mkObj [("fn", toJson fn), ("arg", a.jsonWithJoins opts stack)])]
  | .exists q => Json.mkObj [("exists", q.jsonWithJoins opts stack)]
  | .sub q => Json.mkObj [("sub", q.jsonWithJoins opts stack)]

partial def Item.jsonWithJoins (opts : WireOptions) (stack : TypeStack) : Item → Json
  | .table n => Json.mkObj [("table", n)]
  | .derived q => Json.mkObj [("derived", q.jsonWithJoins opts stack.dropLast)]
  | .unnest e =>
    let input := ("unnest", e.jsonWithJoins opts stack)
    match opts.mapping.bind (fun m => e.outputType m stack) with
    | some .jsonb => Json.mkObj [input, ("jsonbInput", toJson true)]
    | _ => Json.mkObj [input]
  | .lateral q => Json.mkObj [("lateral", q.jsonWithJoins opts stack)]
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
    Json.mkObj [("recTrail", Json.mkObj [
      ("edgeTable", toJson et),
      ("near", toJson near),
      ("far", toJson far),
      ("edgeId", toJson eid),
      ("targetTable", toJson tt),
      ("targetKey", toJson tk),
      ("targetCols", toJson tc),
      ("minDepth", toJson minD),
      ("srcKey", Json.arr (sk.map (Expr.jsonWithJoins opts stack)).toArray),
      ("srcCols", Json.arr (sc.map fun p => Json.mkObj [("name", toJson p.1), ("expr", p.2.jsonWithJoins opts stack)]).toArray),
      ("priorIds", Json.arr (prior.map fun xs => Json.arr (xs.map (Expr.jsonWithJoins opts stack)).toArray).toArray),
      ("keyFilters", Json.arr (kf.map fun p => Json.mkObj [("index", toJson p.1), ("expr", p.2.jsonWithJoins opts stack)]).toArray)
    ])]
  | .magicRecTrail seed et near far eid tt tk tc minD kf =>
    Json.mkObj [("magicRecTrail", Json.mkObj [
      ("seed", seed.jsonWithJoins opts stack.dropLast),
      ("edgeTable", toJson et),
      ("near", toJson near),
      ("far", toJson far),
      ("edgeId", toJson eid),
      ("targetTable", toJson tt),
      ("targetKey", toJson tk),
      ("targetCols", toJson tc),
      ("minDepth", toJson minD),
      ("keyFilters", Json.arr (kf.map fun p => Json.mkObj [("index", toJson p.1), ("expr", p.2.jsonWithJoins opts stack)]).toArray)
    ])]

partial def From.jsonWithJoins (opts : WireOptions) (stack : TypeStack) : From → Json
  | .item i => Json.mkObj [("item", i.jsonWithJoins opts stack)]
  | .leftJoin is on => Json.mkObj [("leftJoin", Json.mkObj [
      ("items", Json.arr (is.map (Item.jsonWithJoins opts stack)).toArray), ("on", on.jsonWithJoins opts stack)])]

partial def Select.jsonWithJoins (opts : WireOptions) (outer : TypeStack) : Select → Json
  | .mk d items froms filter grp ord off lim =>
    let level := (opts.mapping.bind (fun m => fromColumns m outer [] froms)).getD []
    let stack := outer ++ [level]
    let (joins, where_) := opts.joins outer.length froms filter
    let renderedFrom := joins.map fun
      | (.item i, on@(_ :: _)) => Json.mkObj [("innerJoin", Json.mkObj [
          ("item", i.jsonWithJoins opts stack),
          ("on", Json.arr (on.map (Expr.jsonWithJoins opts stack)).toArray)])]
      | (f, _) => f.jsonWithJoins opts stack
    Json.mkObj [
      ("distinct", d),
      ("items", Json.arr (items.map fun p => Json.mkObj [("expr", p.1.jsonWithJoins opts stack), ("name", p.2)]).toArray),
      ("from", Json.arr renderedFrom.toArray),
      ("filter", Json.arr (where_.map (Expr.jsonWithJoins opts stack)).toArray),
      ("groupBy", match grp with
        | some ks => Json.arr (ks.map (Expr.jsonWithJoins opts stack)).toArray
        | none => Json.null),
      ("orderBy", Json.arr (ord.map fun k => Json.mkObj [("ordinal", k.1), ("dir", toJson k.2.1),
        ("nulls", toJson k.2.2)]).toArray),
      ("offset", off), ("limit", toJson lim)]
  | .unionAll names a b => Json.mkObj [("unionAll", Json.mkObj [("names", toJson names),
      ("left", a.jsonWithJoins opts outer), ("right", b.jsonWithJoins opts outer)])]
end

private def logicalWire : WireOptions :=
  ⟨fun _ froms filter => (froms.map (·, []), filter), none⟩

/-- Serialize the logical SQL IR without physical join annotations. -/
def Select.json : Select → Json := Select.jsonWithJoins logicalWire []

def Expr.json : Expr → Json := Expr.jsonWithJoins logicalWire []

def Item.json : Item → Json := Item.jsonWithJoins logicalWire []

def From.json : From → Json := From.jsonWithJoins logicalWire []

end Sql

/-- Decode a request, refusing a plan whose JSON carries anything the mirror
does not read: the decoded plan must re-encode to exactly the JSON received. -/
def decode (json : Json) : Except String Request := do
  let req : Request ← fromJson? json
  let sent ← json.getObjVal? "plan"
  unless toJson req.plan == sent do
    throw "internal: the Graph IR has fields or values that the Lean mirror does not read"
  pure req

def compile (req : Request) : Except String Sql.Query :=
  lowerPlan req.mapping req.plan

end CypherLean
