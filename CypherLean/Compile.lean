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

mutual
partial def Expr.json : Expr → Json
  | .col l p c => Json.mkObj [("col", Json.mkObj [("lvl", l), ("pos", p), ("column", c)])]
  | .lit v => Json.mkObj [("lit", toJson v)]
  | .cmp op a b => Json.mkObj [("cmp", Json.mkObj [("op", toJson op), ("a", a.json), ("b", b.json)])]
  | .arith op a b => Json.mkObj [("arith", Json.mkObj [("op", toJson op), ("a", a.json), ("b", b.json)])]
  | .and a b => Json.mkObj [("and", Json.mkObj [("a", a.json), ("b", b.json)])]
  | .or a b => Json.mkObj [("or", Json.mkObj [("a", a.json), ("b", b.json)])]
  | .not a => Json.mkObj [("not", a.json)]
  | .isNull a => Json.mkObj [("isNull", a.json)]
  | .isNotNull a => Json.mkObj [("isNotNull", a.json)]
  | .caseWhen arms d => Json.mkObj [("case", Json.mkObj [
      ("arms", Json.arr (arms.map fun p => Json.arr #[p.1.json, p.2.json]).toArray), ("else", d.json)])]
  | .array xs => Json.mkObj [("array", Json.arr (xs.map Expr.json).toArray)]
  | .size a => Json.mkObj [("size", a.json)]
  | .abs a => Json.mkObj [("abs", a.json)]
  | .strPred op a b => Json.mkObj [("strPred", Json.mkObj [("op", toJson op), ("a", a.json), ("b", b.json)])]
  | .fn name xs => Json.mkObj [("fn", Json.mkObj [("name", toJson name), ("args", Json.arr (xs.map Expr.json).toArray)])]
  | .countStar => "countStar"
  | .agg fn a => Json.mkObj [("agg", Json.mkObj [("fn", toJson fn), ("arg", a.json)])]
  | .exists q => Json.mkObj [("exists", q.json)]
  | .sub q => Json.mkObj [("sub", q.json)]

partial def Item.json : Item → Json
  | .table n => Json.mkObj [("table", n)]
  | .derived q => Json.mkObj [("derived", q.json)]
  | .unnest e => Json.mkObj [("unnest", e.json)]
  | .lateral q => Json.mkObj [("lateral", q.json)]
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
      ("srcKey", Json.arr (sk.map Expr.json).toArray),
      ("srcCols", Json.arr (sc.map fun p => Json.mkObj [("name", toJson p.1), ("expr", p.2.json)]).toArray),
      ("priorIds", Json.arr (prior.map fun xs => Json.arr (xs.map Expr.json).toArray).toArray),
      ("keyFilters", Json.arr (kf.map fun p => Json.mkObj [("index", toJson p.1), ("expr", p.2.json)]).toArray)
    ])]

partial def From.json : From → Json
  | .item i => Json.mkObj [("item", i.json)]
  | .leftJoin is on => Json.mkObj [("leftJoin", Json.mkObj [
      ("items", Json.arr (is.map Item.json).toArray), ("on", on.json)])]

partial def Select.json : Select → Json
  | .mk d items froms filter grp ord off lim => Json.mkObj [
      ("distinct", d),
      ("items", Json.arr (items.map fun p => Json.mkObj [("expr", p.1.json), ("name", p.2)]).toArray),
      ("from", Json.arr (froms.map From.json).toArray),
      ("filter", Json.arr (filter.map Expr.json).toArray),
      ("groupBy", match grp with
        | some ks => Json.arr (ks.map Expr.json).toArray
        | none => Json.null),
      ("orderBy", Json.arr (ord.map fun k => Json.mkObj [("ordinal", k.1), ("dir", toJson k.2.1),
        ("nulls", toJson k.2.2)]).toArray),
      ("offset", off), ("limit", toJson lim)]
  | .unionAll names a b => Json.mkObj [("unionAll", Json.mkObj [("names", toJson names),
      ("left", a.json), ("right", b.json)])]
end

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
