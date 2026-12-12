import CypherLean.Materialize.RenderDag
import CypherLean.Materialize.Analyze
import CypherLean.Materialize.Rules
import CypherLean.Optimize.Pipeline
import CypherLean.Sql.PgLower
import CypherLean.SExpr

/-!
# `flink-workload`: PostgreSQL SQL Workload → Unified Flink CDC DAG + Residual SQL CLI

Reads a JSON workload from stdin (produced e.g. by `tools/pg_workload_opt.py`
using `pglast` / `libpg_query` to parse arbitrary PostgreSQL SQL queries):

```json
{
  "mapping": { "nodes": [], "edges": [], "computed": [], "tables": [...] },
  "queries": [ <Sql.Select JSON>, ... ],
  "config": {
    "sinkPrefix": "mat_pg_",
    "tumbleWindowMs": 60000,
    "allowUpsertAgg": false,
    "allowStreamToStreamJoin": false,
    "mergeDisjunctiveFilters": true,
    "source": "postgres-cdc",
    "target": "postgres"
  }
}
```

Compiles all queries into one optimized Flink SQL DAG (`postgres-cdc` sources →
shared `CREATE TEMPORARY VIEW`s → `BEGIN STATEMENT SET` → PostgreSQL JDBC /
Iceberg / Kafka sinks) plus target DDLs, auto-indexes, residual SQL queries, and
PostgreSQL backfill SQL for live validation and benchmarking.
-/

open CypherLean Sql Materialize

private def readStdinAll : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    acc := acc ++ line
  pure acc

/-! ## JSON decoders for `Sql.Expr`, `Sql.Item`, `Sql.From`, `Sql.Select` -/

mutual
private partial def decodeSqlExpr (j : WireValue) : Except String Sql.Expr := do
  let (tag, f) ← j.tagged?
  match tag with
  | "col" =>
    pure (.col (← f.getObjValAs? Nat "lvl") (← f.getObjValAs? Nat "pos") (← f.getObjValAs? String "column"))
  | "lit" => pure (.lit (← f.getObjValAs? GraphIR.Lit "value"))
  | "cmp" =>
    pure (.cmp (← f.getObjValAs? CmpOp "op")
      (← decodeSqlExpr (← f.getObjVal? "a"))
      (← decodeSqlExpr (← f.getObjVal? "b")))
  | "arith" =>
    pure (.arith (← f.getObjValAs? ArithOp "op")
      (← decodeSqlExpr (← f.getObjVal? "a"))
      (← decodeSqlExpr (← f.getObjVal? "b")))
  | "and" =>
    pure (.and (← decodeSqlExpr (← f.getObjVal? "a")) (← decodeSqlExpr (← f.getObjVal? "b")))
  | "or" =>
    pure (.or (← decodeSqlExpr (← f.getObjVal? "a")) (← decodeSqlExpr (← f.getObjVal? "b")))
  | "not" => pure (.not (← decodeSqlExpr (← f.getObjVal? "a")))
  | "isNull" => pure (.isNull (← decodeSqlExpr (← f.getObjVal? "a")))
  | "isNotNull" => pure (.isNotNull (← decodeSqlExpr (← f.getObjVal? "a")))
  | "abs" => pure (.abs (← decodeSqlExpr (← f.getObjVal? "a")))
  | "caseWhen" =>
    let armsArr ← f.getObjVal? "arms"
    let arms ← (WireValue.decodeList (fun p => do
      pure (← decodeSqlExpr (← p.getObjVal? "when"), ← decodeSqlExpr (← p.getObjVal? "then")))) armsArr
    let els ← decodeSqlExpr (← f.getObjVal? "else")
    pure (.caseWhen arms els)
  | "strPred" =>
    let opStr ← f.getObjValAs? String "op"
    let op :=
      match opStr with
      | "startsWith" => .startsWith
      | "endsWith" => .endsWith
      | _ => .contains
    pure (.strPred op (← decodeSqlExpr (← f.getObjVal? "a")) (← decodeSqlExpr (← f.getObjVal? "b")))
  | "fn" =>
    let name ← f.getObjValAs? String "name"
    let argsArr ← f.getObjVal? "args"
    let args ← (WireValue.decodeList decodeSqlExpr) argsArr
    pure (.fn name args)
  | "exists" =>
    pure (.exists (← decodeSqlSelect (← f.getObjVal? "select")))
  | "sub" =>
    pure (.sub (← decodeSqlSelect (← f.getObjVal? "select")))
  | "countStar" => pure .countStar
  | "agg" =>
    pure (.agg (← f.getObjValAs? AggFn "fn") (← decodeSqlExpr (← f.getObjVal? "arg")))
  | "array" =>
    let xs ← (WireValue.decodeList decodeSqlExpr) (← f.getObjVal? "items")
    pure (.array xs)
  | other => throw s!"unsupported Sql.Expr tag '{other}'"

private partial def decodeSqlItem (j : WireValue) : Except String Sql.Item := do
  let (tag, f) ← j.tagged?
  match tag with
  | "table" => pure (.table (← f.getObjValAs? String "name"))
  | "derived" => pure (.derived (← decodeSqlSelect (← f.getObjVal? "select")))
  | "lateral" => pure (.lateral (← decodeSqlSelect (← f.getObjVal? "select")))
  | "reach" => do
    let et ← f.getObjValAs? String "edgeTable"
    let near ← (WireValue.decodeList (fun v => fromWire? v)) (← f.getObjVal? "near")
    let far ← (WireValue.decodeList (fun v => fromWire? v)) (← f.getObjVal? "far")
    let tt ← f.getObjValAs? String "targetTable"
    let tk ← (WireValue.decodeList (fun v => fromWire? v)) (← f.getObjVal? "targetKey")
    let sk ← (WireValue.decodeList decodeSqlExpr) (← f.getObjVal? "startKey")
    pure (.reach et near far tt tk sk)
  | other => throw s!"unsupported Sql.Item tag '{other}'"

private partial def decodeSqlFrom (j : WireValue) : Except String Sql.From := do
  let (tag, f) ← j.tagged?
  match tag with
  | "item" => pure (.item (← decodeSqlItem (← f.getObjVal? "item")))
  | "leftJoin" =>
    let itemsJson ← f.getObjVal? "items"
    let items ← (WireValue.decodeList decodeSqlItem) itemsJson
    let onExpr ← decodeSqlExpr (← f.getObjVal? "on")
    pure (.leftJoin items onExpr)
  | other => throw s!"unsupported Sql.From tag '{other}'"

private partial def decodeSqlSelect (j : WireValue) : Except String Sql.Select := do
  if let .ok uObj := j.getObjVal? "unionAll" then
    let names ← (WireValue.decodeList (fun v => fromWire? v)) (← uObj.getObjVal? "names")
    let a ← decodeSqlSelect (← uObj.getObjVal? "a")
    let b ← decodeSqlSelect (← uObj.getObjVal? "b")
    return .unionAll names a b
  let distinct := (j.getObjValAs? Bool "distinct").toOption.getD false
  let itemsArr ← j.getObjVal? "items"
  let items ← (WireValue.decodeList (fun p => do
    pure (← decodeSqlExpr (← p.getObjVal? "expr"), ← p.getObjValAs? String "name"))) itemsArr
  let fromsArr ← j.getObjVal? "from"
  let froms ← (WireValue.decodeList decodeSqlFrom) fromsArr
  let filterArr := (j.getObjVal? "filter").toOption.getD (.arr #[])
  let filter ← (WireValue.decodeList decodeSqlExpr) filterArr
  let groupBy : Option (List Sql.Expr) ←
    match j.getObjVal? "groupBy" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> (WireValue.decodeList decodeSqlExpr) v
  let orderBy : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder) ←
    match j.getObjVal? "orderBy" with
    | .ok (.arr _) =>
      (WireValue.decodeList (fun o => do
        let ord ← o.getObjValAs? Nat "ordinal"
        let dirStr := (o.getObjValAs? String "dir").toOption.getD "asc"
        let dir : GraphIR.SortDir := if dirStr == "desc" then .desc else .asc
        let nulStr := (o.getObjValAs? String "nulls").toOption.getD "last"
        let nul : GraphIR.NullsOrder :=
          if nulStr == "first" then .first else .last
        pure (ord, dir, nul))) (← j.getObjVal? "orderBy")
    | _ => pure []
  let offset := (j.getObjValAs? Nat "offset").toOption.getD 0
  let limit : Option Nat := (j.getObjValAs? (Option Nat) "limit").toOption.join
  pure (.mk distinct items froms filter groupBy orderBy offset limit)
end

/-! ## PostgreSQL Backfill SQL Renderer (for live Postgres validation & benchmarking) -/

private def pgQ (s : String) : String := "\"" ++ (s.replace "\"" "\"\"") ++ "\""

private def pgLit : GraphIR.Lit → String
  | .null => "NULL"
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int i => toString i
  | .float bits => toString (Float.ofBits bits.toUInt64)
  | .string s => "'" ++ (s.replace "'" "''") ++ "'"

private def pgCmpOp : CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

private def pgArithOp : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "^"

private partial def renderPgExpr (colRef : Nat → String → String) : Sql.Expr → Except String String
  | .col 0 p c => pure (colRef p c)
  | .col l p c => throw s!"correlated col ({l},{p},{c}) in backfill"
  | .lit v => pure (pgLit v)
  | .cmp op a b => do pure s!"({← renderPgExpr colRef a} {pgCmpOp op} {← renderPgExpr colRef b})"
  | .arith op a b => do pure s!"({← renderPgExpr colRef a} {pgArithOp op} {← renderPgExpr colRef b})"
  | .and a b => do pure s!"({← renderPgExpr colRef a} AND {← renderPgExpr colRef b})"
  | .or a b => do pure s!"({← renderPgExpr colRef a} OR {← renderPgExpr colRef b})"
  | .not a => do pure s!"(NOT {← renderPgExpr colRef a})"
  | .isNull a => do pure s!"({← renderPgExpr colRef a} IS NULL)"
  | .isNotNull a => do pure s!"({← renderPgExpr colRef a} IS NOT NULL)"
  | .abs a => do pure s!"ABS({← renderPgExpr colRef a})"
  | .caseWhen arms els => do
    let armStrs ← arms.mapM fun (c, v) => do
      pure s!"WHEN {← renderPgExpr colRef c} THEN {← renderPgExpr colRef v}"
    let elsStr ← renderPgExpr colRef els
    pure s!"(CASE {String.intercalate " " armStrs} ELSE {elsStr} END)"
  | .strPred op a b => do
    let sa ← renderPgExpr colRef a
    let sb ← renderPgExpr colRef b
    match op with
    | .startsWith => pure s!"({sa} LIKE ({sb} || '%'))"
    | .endsWith => pure s!"({sa} LIKE ('%' || {sb}))"
    | .contains => pure s!"({sa} LIKE ('%' || {sb} || '%'))"
  | .fn name args => do
    let sArgs ← args.mapM (renderPgExpr colRef)
    match name.toLower, args, sArgs with
    | "tolower", _, [a] | "lower", _, [a] => pure s!"LOWER({a})"
    | "toupper", _, [a] | "upper", _, [a] => pure s!"UPPER({a})"
    | "length", _, [a] | "char_length", _, [a] => pure s!"CHAR_LENGTH({a})"
    | "__flink_cast_str", [_], [a] => pure s!"CAST({a} AS TEXT)"
    | "date_trunc", [.lit (.string u), _], [_, a] => pure s!"date_trunc('{u}', {a})"
    | "extract", [.lit (.string f), _], [_, a] => pure s!"EXTRACT({f} FROM {a})::BIGINT"
    | n, _, _ => pure s!"{n}({String.intercalate ", " sArgs})"
  | _ => throw "unsupported expr in Postgres backfill"

private def renderPgPartialAgg (colRef : Nat → String → String) : PartialAgg → Except String String
  | .countStar => pure "COUNT(*)"
  | .count e => do pure s!"COUNT({← renderPgExpr colRef e})"
  | .countDistinct e => do pure s!"COUNT(DISTINCT {← renderPgExpr colRef e})"
  | .sum e => do pure s!"SUM({← renderPgExpr colRef e})"
  | .min e => do pure s!"MIN({← renderPgExpr colRef e})"
  | .max e => do pure s!"MAX({← renderPgExpr colRef e})"
  | .jsonbObjAgg fields ordBy => do
    let pairs ← fields.mapM fun (k, e) => do
      let kEsc := k.replace "'" "''"
      pure s!"'{kEsc}', {← renderPgExpr colRef e}"
    let ordClause ←
      if ordBy.isEmpty then pure ""
      else do
        let os ← ordBy.mapM fun (oe, dir) => do
          let s ← renderPgExpr colRef oe
          pure s!"{s} {if dir == .desc then "DESC" else "ASC"}"
        pure s!" ORDER BY {String.intercalate ", " os}"
    pure s!"COALESCE(jsonb_agg(jsonb_build_object({String.intercalate ", " pairs}){ordClause}), '[]'::jsonb)"
  | .rowArrayAgg typeName fields ordBy => do
    let vals ← fields.mapM fun (_, _, e) => renderPgExpr colRef e
    let ordClause ←
      if ordBy.isEmpty then pure ""
      else do
        let os ← ordBy.mapM fun (oe, dir) => do
          let s ← renderPgExpr colRef oe
          pure s!"{s} {if dir == .desc then "DESC" else "ASC"}"
        pure s!" ORDER BY {String.intercalate ", " os}"
    pure s!"COALESCE(array_agg(ROW({String.intercalate ", " vals})::{pgQ typeName}{ordClause}), ARRAY[]::{pgQ typeName}[])"
  | .arrayAgg e => do
    pure s!"array_agg({← renderPgExpr colRef e})"
  | .filtered inner pred => do
    pure s!"{← renderPgPartialAgg colRef inner} FILTER (WHERE {← renderPgExpr colRef pred})"

/-- Render the equivalent quiescent PostgreSQL `SELECT` for a `FlinkPlan`, allowing
live PostgreSQL benchmarks to populate the materialized sink tables directly. -/
private def renderPgBackfillSelect : FlinkPlan → Except String String
  | .scan t => pure s!"SELECT * FROM {pgQ t}"
  | .filter pred input => do
    let sub ← renderPgBackfillSelect input
    let pStr ← renderPgExpr (fun _ c => pgQ c) pred
    pure s!"SELECT * FROM ({sub}) AS \"f_in\" WHERE {pStr}"
  | .project items input => do
    let sub ← renderPgBackfillSelect input
    let ps ← items.mapM fun (e, n) => do
      pure s!"{← renderPgExpr (fun _ c => pgQ c) e} AS {pgQ n}"
    pure s!"SELECT {String.intercalate ", " ps} FROM ({sub}) AS \"p_in\""
  | .temporalJoin isLeft probe bTbl _ pKeys bKeys extraOn pOut bOut => do
    let pSub ← renderPgBackfillSelect probe
    let kw := if isLeft then "LEFT JOIN" else "INNER JOIN"
    let pCols := pOut.map fun (s, d) => s!"\"p\".{pgQ s} AS {pgQ d}"
    let bCols := bOut.map fun (s, d) => s!"\"b\".{pgQ s} AS {pgQ d}"
    let pkPreds ← (pKeys.zip bKeys).mapM fun (pe, bk) => do
      let ps ← renderPgExpr (fun _ c => s!"\"p\".{pgQ c}") pe
      pure s!"{ps} = \"b\".{pgQ bk}"
    let exPreds ← extraOn.mapM fun oe =>
      renderPgExpr (fun pos c => if pos == 0 then s!"\"p\".{pgQ c}" else s!"\"b\".{pgQ c}") oe
    let onClause := String.intercalate " AND " (pkPreds ++ exPreds)
    pure s!"SELECT {String.intercalate ", " (pCols ++ bCols)} FROM ({pSub}) AS \"p\" {kw} {pgQ bTbl} AS \"b\" ON {onClause}"
  | .tumbleAgg input timeCol sz gks aggs => do
    let sub ← renderPgBackfillSelect input
    let sec := max 1 (sz / 1000)
    let wsExpr := s!"date_bin(INTERVAL '{sec} seconds', {pgQ timeCol}, TIMESTAMP '1970-01-01')"
    let weExpr := s!"({wsExpr} + INTERVAL '{sec} seconds')"
    let wtExpr := s!"({weExpr} - INTERVAL '1 millisecond')"
    let winSel := [s!"{wsExpr} AS \"window_start\"", s!"{weExpr} AS \"window_end\"", s!"{wtExpr} AS \"window_time\""]
    let kSel ← gks.mapM fun (e, n) => do pure s!"{← renderPgExpr (fun _ c => pgQ c) e} AS {pgQ n}"
    let aSel ← aggs.mapM fun (a, n) => do pure s!"{← renderPgPartialAgg (fun _ c => pgQ c) a} AS {pgQ n}"
    let kGrp ← gks.mapM fun (e, _) => renderPgExpr (fun _ c => pgQ c) e
    let grpCols := [wsExpr, weExpr, wtExpr] ++ kGrp
    pure s!"SELECT {String.intercalate ", " (winSel ++ kSel ++ aSel)} FROM ({sub}) AS \"w_in\" GROUP BY {String.intercalate ", " grpCols}"
  | .upsertAgg input gks aggs => do
    let sub ← renderPgBackfillSelect input
    let aSel ← aggs.mapM fun (a, n) => do pure s!"{← renderPgPartialAgg (fun _ c => pgQ c) a} AS {pgQ n}"
    if gks.isEmpty then
      pure s!"SELECT 1::BIGINT AS \"__pk\", {String.intercalate ", " aSel} FROM ({sub}) AS \"u_in\""
    else
      let kSel ← gks.mapM fun (e, n) => do pure s!"{← renderPgExpr (fun _ c => pgQ c) e} AS {pgQ n}"
      let kGrp ← gks.mapM fun (e, _) => renderPgExpr (fun _ c => pgQ c) e
      pure s!"SELECT {String.intercalate ", " (kSel ++ aSel)} FROM ({sub}) AS \"u_in\" GROUP BY {String.intercalate ", " kGrp}"
  | .intervalJoin isLeft left right ltc rtc loMs hiMs lKeys rKeys extraOn leftOut rightOut => do
    let lSub ← renderPgBackfillSelect left
    let rSub ← renderPgBackfillSelect right
    let kw := if isLeft then "LEFT JOIN" else "INNER JOIN"
    let lCols := leftOut.map fun (s, d) => s!"\"l\".{pgQ s} AS {pgQ d}"
    let rCols := rightOut.map fun (s, d) => s!"\"r\".{pgQ s} AS {pgQ d}"
    let eqPreds ← (lKeys.zip rKeys).mapM fun (le, re) => do
      let ls ← renderPgExpr (fun _ c => s!"\"l\".{pgQ c}") le
      let rs ← renderPgExpr (fun _ c => s!"\"r\".{pgQ c}") re
      pure s!"{ls} = {rs}"
    let boundPred := s!"\"r\".{pgQ rtc} BETWEEN \"l\".{pgQ ltc} + INTERVAL '{loMs} milliseconds' AND \"l\".{pgQ ltc} + INTERVAL '{hiMs} milliseconds'"
    let exPreds ← extraOn.mapM fun oe =>
      renderPgExpr (fun pos c => if pos == 0 then s!"\"l\".{pgQ c}" else s!"\"r\".{pgQ c}") oe
    let onClause := String.intercalate " AND " (eqPreds ++ [boundPred] ++ exPreds)
    pure s!"SELECT {String.intercalate ", " (lCols ++ rCols)} FROM ({lSub}) AS \"l\" {kw} ({rSub}) AS \"r\" ON {onClause}"
  | .streamJoin isLeft left right onPreds leftOut rightOut => do
    let lSub ← renderPgBackfillSelect left
    let rSub ← renderPgBackfillSelect right
    let kw := if isLeft then "LEFT JOIN" else "INNER JOIN"
    let lCols := leftOut.map fun (s, d) => s!"\"l\".{pgQ s} AS {pgQ d}"
    let rCols := rightOut.map fun (s, d) => s!"\"r\".{pgQ s} AS {pgQ d}"
    let preds ← onPreds.mapM fun oe =>
      renderPgExpr (fun pos c => if pos == 0 then s!"\"l\".{pgQ c}" else s!"\"r\".{pgQ c}") oe
    let onClause := if preds.isEmpty then "TRUE" else String.intercalate " AND " preds
    pure s!"SELECT {String.intercalate ", " (lCols ++ rCols)} FROM ({lSub}) AS \"l\" {kw} ({rSub}) AS \"r\" ON {onClause}"
  | .dedup input partKeys timeCol keepLast => do
    let sub ← renderPgBackfillSelect input
    let partStr := String.intercalate ", " (partKeys.map pgQ)
    let dir := if keepLast then "DESC" else "ASC"
    pure s!"SELECT DISTINCT ON ({partStr}) * FROM ({sub}) AS \"d_in\" ORDER BY {partStr}, {pgQ timeCol} {dir}"
  | .topN input partKeys orderBy lim => do
    let sub ← renderPgBackfillSelect input
    let partClause := if partKeys.isEmpty then "" else s!"PARTITION BY {String.intercalate ", " (partKeys.map pgQ)} "
    let ordClause := String.intercalate ", " (orderBy.map fun (c, d) =>
      let dir := match d with | .asc => "ASC NULLS LAST" | .desc => "DESC NULLS LAST"
      s!"{pgQ c} {dir}")
    pure s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {ordClause}) AS \"__rn\" FROM ({sub}) AS \"t_in\") AS \"t_rn\" WHERE \"__rn\" <= {lim}"
  | _ => throw "backfill SQL not supported for this FlinkPlan operator"

/-- String-valued entries of a wire object (`(map ("k" "v") ...)`); non-strings are skipped. -/
private def strPairs (v : WireValue) : List (String × String) :=
  match v with
  | .obj fs => fs.filterMap fun (k, x) => match x with
    | .str s => some (k, s)
    | .num n => some (k, SExpr.encode (.num n))
    | .bool b => some (k, if b then "true" else "false")
    | _ => none
  | _ => []

mutual
/-- Structural cost metrics of a `Sql.Select` used to detect when `Sql.optimizeFor`
performed a real optimization (decorrelation, join elimination, outer-to-inner,
derived flattening, or filter simplification) on a query that stays in PostgreSQL. -/
private partial def exprSubqueryCount : Sql.Expr → Nat
  | .exists q | .sub q => 1 + selectSubqueryCount q
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprSubqueryCount a + exprSubqueryCount b
  | .not a | .isNull a | .isNotNull a | .abs a | .size a | .agg _ a => exprSubqueryCount a
  | .caseWhen arms d =>
    arms.foldl (fun acc (c, v) => acc + exprSubqueryCount c + exprSubqueryCount v) (exprSubqueryCount d)
  | .fn _ args | .array args => args.foldl (fun acc a => acc + exprSubqueryCount a) 0
  | _ => 0

private partial def selectSubqueryCount : Sql.Select → Nat
  | .unionAll _ a b => selectSubqueryCount a + selectSubqueryCount b
  | .mk _ items froms filter grp _ _ _ =>
    items.foldl (fun acc (e, _) => acc + exprSubqueryCount e) 0 +
    froms.foldl (fun acc f => acc + match f with
      | .item (.derived q) | .item (.lateral q) => selectSubqueryCount q
      | .leftJoin is on => is.foldl (fun a i => a + match i with | .derived q | .lateral q => selectSubqueryCount q | _ => 0) (exprSubqueryCount on)
      | _ => 0) 0 +
    filter.foldl (fun acc e => acc + exprSubqueryCount e) 0 +
    (grp.getD []).foldl (fun acc e => acc + exprSubqueryCount e) 0
end

private partial def exprNodeCount : Sql.Expr → Nat
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    1 + exprNodeCount a + exprNodeCount b
  | .not a | .isNull a | .isNotNull a | .abs a | .size a | .agg _ a => 1 + exprNodeCount a
  | .caseWhen arms d =>
    arms.foldl (fun acc (c, v) => acc + exprNodeCount c + exprNodeCount v) (1 + exprNodeCount d)
  | .fn _ args | .array args => args.foldl (fun acc a => acc + exprNodeCount a) 1
  | _ => 1

private partial def selectStructureMetrics : Sql.Select → Nat × Nat × Nat × Nat × Nat × Nat
  | .unionAll _ a b =>
    let (f1, l1, d1, s1, w1, e1) := selectStructureMetrics a
    let (f2, l2, d2, s2, w2, e2) := selectStructureMetrics b
    (f1 + f2, l1 + l2, d1 + d2, s1 + s2, w1 + w2, e1 + e2)
  | q@(.mk _ _ froms filter _ _ _ _) =>
    let nFroms := froms.length
    let nLeft := froms.foldl (fun acc f => acc + match f with | .leftJoin _ _ => 1 | _ => 0) 0
    let nDerived := froms.foldl (fun acc f => acc + match f with
      | .item (.derived _) => 1
      | .leftJoin is _ => is.foldl (fun a i => a + match i with | .derived _ => 1 | _ => 0) 0
      | _ => 0) 0
    let nSubq := selectSubqueryCount q
    let nFilter := filter.length
    let nFilterNodes := filter.foldl (fun acc e => acc + exprNodeCount e) 0
    (nFroms, nLeft, nDerived, nSubq, nFilter, nFilterNodes)

/-- True when `after` is structurally simpler than `before` (fewer joins, fewer left joins,
fewer derived tables, fewer subqueries, or simplified filter expressions). -/
private def isStructurallyOptimized (before after : Sql.Select) : Bool :=
  let (f1, l1, d1, s1, w1, e1) := selectStructureMetrics before
  let (f2, l2, d2, s2, w2, e2) := selectStructureMetrics after
  f2 < f1 || l2 < l1 || d2 < d1 || s2 < s1 || w2 < w1 || e2 < e1

private def handleWorkload (raw : String) : Except String WireValue := do
  let wv ← SExpr.decode raw
  let m : Mapping ← fromWire? (← wv.getObjVal? "mapping")
  let queries ←
    match wv.getObjValAs? (List String) "sqlQueries" with
    | .ok sqls => sqls.mapM (Sql.PgLower.parseAndLowerPg m)
    | .error _ => (WireValue.decodeList decodeSqlSelect) (← wv.getObjVal? "queries")
  let cfgObj := (wv.getObjVal? "config").toOption.getD (WireValue.mkObj [])
  let sinkPrefix := (cfgObj.getObjValAs? String "sinkPrefix").toOption.getD "mat_pg_"
  let tumbleMs := (cfgObj.getObjValAs? (Option Nat) "tumbleWindowMs").toOption.join
  let allowUpsert := (cfgObj.getObjValAs? Bool "allowUpsertAgg").toOption.getD false
  let allowSS := (cfgObj.getObjValAs? Bool "allowStreamToStreamJoin").toOption.getD false
  let mergeDisj := (cfgObj.getObjValAs? Bool "mergeDisjunctiveFilters").toOption.getD true
  let allowMutable := (cfgObj.getObjValAs? Bool "allowMutableDrive").toOption.getD false
  let exactCurr := (cfgObj.getObjValAs? Bool "exactCurrentState").toOption.getD false
  let pushTopN := (cfgObj.getObjValAs? Bool "pushTopN").toOption.getD true
  let skipSingleTbl := (cfgObj.getObjValAs? Bool "skipSingleTableProject").toOption.getD true
  let maxSJDepth := (cfgObj.getObjValAs? Nat "maxStreamJoinDepth").toOption.getD 0
  let runSqlOpt := (cfgObj.getObjValAs? Bool "optimizeSql").toOption.getD true
  let srcStr := (cfgObj.getObjValAs? String "source").toOption.getD "postgres-cdc"
  let pgHost := (cfgObj.getObjValAs? String "pgHost").toOption.getD "localhost"
  let pgPort := (cfgObj.getObjValAs? Nat "pgPort").toOption.getD 5432
  let pgUser := (cfgObj.getObjValAs? String "pgUser").toOption.getD "postgres"
  let pgPass := (cfgObj.getObjValAs? String "pgPassword").toOption.getD "postgres"
  let pgDb := (cfgObj.getObjValAs? String "pgDatabase").toOption.getD "postgres"
  let pgSchema := (cfgObj.getObjValAs? String "pgSchema").toOption.getD "public"
  let kafkaObj := (cfgObj.getObjVal? "kafka").toOption.getD (WireValue.mkObj [])
  let kStr (k d : String) := (kafkaObj.getObjValAs? String k).toOption.getD d
  let source : SourceConnector :=
    if srcStr == "kafka" then .kafka
    else if srcStr == "kafka-debezium" then
      .kafkaDebezium (kStr "bootstrapServers" "localhost:9092") (kStr "topicPrefix" "")
        (kStr "groupId" "flink-materialize") (kStr "startupMode" "earliest-offset")
        (strPairs ((kafkaObj.getObjVal? "properties").toOption.getD .null))
    else
      let cdcObj := (cfgObj.getObjVal? "postgresCdc").toOption.getD (WireValue.mkObj [])
      let cStr (k d : String) := (cdcObj.getObjValAs? String k).toOption.getD d
      .postgresCdc pgHost pgPort pgUser pgPass pgDb pgSchema (cStr "slotPrefix" "flink_cdc_")
        (cStr "publication" "") (cStr "changelogMode" "")
        (strPairs ((cdcObj.getObjVal? "properties").toOption.getD .null))
  let jdbcObj := (cfgObj.getObjVal? "jdbc").toOption.getD (WireValue.mkObj [])
  let jdbcUrl := (jdbcObj.getObjValAs? String "url").toOption.getD s!"jdbc:postgresql://{pgHost}:{pgPort}/{pgDb}"
  let sinkProps := strPairs ((jdbcObj.getObjVal? "properties").toOption.getD .null)
  let plainResiduals := (cfgObj.getObjValAs? String "residualDialect").toOption == some "plain"
  let idleTimeout := (cfgObj.getObjValAs? String "sourceIdleTimeout").toOption.getD "10 s"
  let flinkSettings := strPairs ((cfgObj.getObjVal? "flinkSettings").toOption.getD .null)
  let tuning : FlinkTuningConfig := { sourceIdleTimeout := some idleTimeout }
  let tgtStr := (cfgObj.getObjValAs? String "target").toOption.getD "postgres"
  let target : MaterializeTarget :=
    match tgtStr with
    | "iceberg-duckdb" => .icebergDuckdb
    | "iceberg-trino" => .icebergTrino
    | "kafka-ksql" => .kafkaKsql
    | _ => .postgres jdbcUrl
  let mCfg : MultiSplitConfig := {
    sinkPrefix := sinkPrefix
    tumbleWindowMs := tumbleMs
    allowUpsertAgg := allowUpsert
    allowStreamToStreamJoin := allowSS
    mergeDisjunctiveFilters := mergeDisj
    allowMutableDrive := allowMutable
    exactCurrentState := exactCurr
    pushTopN := pushTopN
    skipSingleTableProject := skipSingleTbl
    maxStreamJoinDepth := maxSJDepth
    maxRegularJoinStateRows := (cfgObj.getObjValAs? Nat "maxRegularJoinStateRows").toOption.getD 0
    materializeResidualCounts := (cfgObj.getObjValAs? Bool "materializeResidualCounts").toOption.getD false
    rollupDependentEntities := (cfgObj.getObjValAs? Bool "rollupDependentEntities").toOption.getD false
    wireRollup := (cfgObj.getObjValAs? Bool "wireRollup").toOption.getD false
    compressBlobs := (cfgObj.getObjValAs? Bool "compressBlobs").toOption.getD false
    invertOrderIndex := (cfgObj.getObjValAs? Bool "invertOrderIndex").toOption.getD false
    maxCompositeInvertFanout := (cfgObj.getObjValAs? Nat "maxCompositeInvertFanout").toOption.getD 0
    exactTemporalJoins := (cfgObj.getObjValAs? Bool "exactTemporalJoins").toOption.getD false
    requireBenefit := (cfgObj.getObjValAs? Bool "requireBenefit").toOption.getD false
    minAggregateRows := (cfgObj.getObjValAs? Nat "minAggregateRows").toOption.getD 0
    minAggReductionRatio := (cfgObj.getObjValAs? Nat "minAggReductionRatio").toOption.getD 0
    maxJsonbFanout := (cfgObj.getObjValAs? Nat "maxJsonbFanout").toOption.getD 200
  }
  let stats : Statistics ←
    match wv.getObjVal? "statistics" with
    | .ok .null | .error _ => pure {}
    | .ok sv => fromWire? sv
  let rulesObj := (cfgObj.getObjVal? "rules").toOption.getD (WireValue.mkObj [])
  let rules : StreamingRules := {
    mode := RuleMode.ofString ((rulesObj.getObjValAs? String "mode").toOption.getD "warn")
    requirePrimaryKeyOnUpsert := (rulesObj.getObjValAs? Bool "requirePrimaryKeyOnUpsert").toOption.getD true
    requireWatermarkOnAppend := (rulesObj.getObjValAs? Bool "requireWatermarkOnAppend").toOption.getD true
    noUnboundedAppendStreamJoin := (rulesObj.getObjValAs? Bool "noUnboundedAppendStreamJoin").toOption.getD true
    maxStreamJoinDepth := (rulesObj.getObjValAs? Nat "maxStreamJoinDepth").toOption.getD 0
    noRetractMinMax := (rulesObj.getObjValAs? Bool "noRetractMinMax").toOption.getD true
    noRetractCountDistinct := (rulesObj.getObjValAs? Bool "noRetractCountDistinct").toOption.getD true
    noUnboundedJsonbRollup := (rulesObj.getObjValAs? Bool "noUnboundedJsonbRollup").toOption.getD true
    noMutableTopN := (rulesObj.getObjValAs? Bool "noMutableTopN").toOption.getD true
    maxCapturedTables := (rulesObj.getObjValAs? Nat "maxCapturedTables").toOption.getD 0
    maxSinks := (rulesObj.getObjValAs? Nat "maxSinks").toOption.getD 0
    maxJsonbFanout := (rulesObj.getObjValAs? Nat "maxJsonbFanout").toOption.getD 0
    maxJoinAmplification := (rulesObj.getObjValAs? Nat "maxJoinAmplification").toOption.getD 0
    minAggReductionRatio := (rulesObj.getObjValAs? Nat "minAggReductionRatio").toOption.getD 0
  }
  -- Run the certified SQL optimization pipeline (`decorrelateAll`, `outerToInner`, `constProp`,
  -- `joinElim`, `derivedFlatten`, `columnPrune`, `optimizeSql`) BEFORE Flink DAG splitting!
  let optQueries :=
    if !runSqlOpt then queries
    else if plainResiduals then
      let choice := if stats.tables.isEmpty then {} else stats.planChoice m
      queries.map fun q =>
        let opt := Sql.optimizeUnchecked m choice q
        match CypherLean.Materialize.PlainPg.render opt with
        | .ok _ => opt
        | .error _ => q
    else if stats.tables.isEmpty then queries.map (Sql.optimizeFor m)
    else queries.map (Sql.optimizeWith m (stats.planChoice m))
  let optimizedIndices : List Nat :=
    if !runSqlOpt then []
    else
      ((queries.zip optQueries).zip (List.range queries.length)).filterMap fun ((before, after), idx) =>
        if isStructurallyOptimized before after then some idx else none
  let sqlOnly := (cfgObj.getObjValAs? Bool "sqlOnly").toOption.getD false
  if sqlOnly then
    let renderedSqls : List String ← optQueries.mapM fun q =>
      if plainResiduals then CypherLean.Materialize.PlainPg.render q
      else CypherLean.Sql.renderPostgres m q
    let out := WireValue.mkObj [
      ("dagNodes", toWire (0 : Nat)),
      ("dagSinks", toWire (0 : Nat)),
      ("sinkSummaries", .arr #[]),
      ("flinkConfigStatements", .arr #[]),
      ("flinkSourceDDLs", .arr #[]),
      ("flinkViewDDLs", .arr #[]),
      ("flinkSinkDDLs", .arr #[]),
      ("flinkStatementSet", .null),
      ("targetSinkDDLs", .arr #[]),
      ("residualQueries", .arr (renderedSqls.map .str).toArray),
      ("optimizedIndices", .arr (optimizedIndices.map toWire).toArray),
      ("backfillSqls", .arr #[])
    ]
    return out
  let queryNames : List String :=
    (wv.getObjValAs? (List String) "queryNames").toOption.getD []
  let mp := compileMultiQuery mCfg m optQueries stats queryNames
  let ruleReport := checkStreamingRules rules m mp.dag stats
  let rendered ← renderMultiSplitPlanFor target m mp source sinkProps plainResiduals tuning
  let backfillSqls : List String ← mp.dag.sinks.mapM fun s => do
    let some fp := mp.dag.toPlan s.nodeId
      | throw s!"missing nodeId {s.nodeId}"
    let sel ← renderPgBackfillSelect fp
    let castCols := s.spec.columns.map fun c =>
      if c.sqlType == some "integer[]" then s!"{pgQ c.name}::integer[] AS {pgQ c.name}"
      else if c.sqlType == some "integer" then s!"{pgQ c.name}::integer AS {pgQ c.name}"
      else pgQ c.name
    let needsCast := s.spec.columns.any fun c => c.sqlType == some "integer[]" || c.sqlType == some "integer"
    if needsCast then
      pure s!"INSERT INTO {pgQ s.spec.tableName}\nSELECT {String.intercalate ", " castCols} FROM ({sel}) AS \"__bf\";"
    else
      pure s!"INSERT INTO {pgQ s.spec.tableName}\n{sel};"
  let sinkSummaries : List WireValue := mp.dag.sinks.map fun s =>
    let modeStr := match s.spec.changelog with
      | .appendOnly => "appendOnly"
      | .upsert _ => "upsert"
      | .retract => "retract"
    let opKind := match mp.dag.nodes[s.nodeId]? with
      | some (.tumbleAgg _ _ _ _ _) => "tumbleAgg"
      | some (.windowAgg _ _ _ _ _) => "windowAgg"
      | some (.upsertAgg _ _ _) => "upsertAgg"
      | some (.project _ _) => "project"
      | some (.streamJoin _ _ _ _ _ _) => "streamJoin"
      | some (.temporalJoin _ _ _ _ _ _ _ _ _) => "temporalJoin"
      | some (.topN _ _ _ _) => "topN"
      | _ => "other"
    let plan := mp.dag.toPlan s.nodeId
    let sp : StateProfile := match plan with
      | some fp => fp.stateProfile m
      | none => { stateClass := "unknown", bounded := true, streamJoinCount := 0, hasCountDistinct := false, note := "" }
    WireValue.mkObj [
      ("tableName", .str s.spec.tableName),
      ("changelog", .str modeStr),
      ("primaryKey", .arr (s.spec.primaryKey.map .str).toArray),
      ("rootOp", .str opKind),
      ("numCols", toWire s.spec.columns.length),
      ("stateClass", .str sp.stateClass),
      ("stateBounded", .bool sp.bounded),
      ("streamJoinCount", toWire sp.streamJoinCount),
      ("estimatedRegularJoinStateRows", ((plan.bind (fun fp => fp.regularJoinStateRows m)).map toWire).getD .null),
      ("hasCountDistinct", .bool sp.hasCountDistinct),
      ("stateNote", .str sp.note),
      ("temporalJoins", toWire (match mp.dag.toPlan s.nodeId with | some fp => fp.temporalJoinCount | none => 0)),
      ("intervalJoin", .bool (match mp.dag.toPlan s.nodeId with | some fp => fp.hasIntervalJoin | none => false)),
      ("sourceTables", .arr ((match mp.dag.toPlan s.nodeId with
          | some fp => (FlinkDag.insertPlan {} fp).1.sourceTables
          | none => []).map WireValue.str).toArray)
    ]
  let anyUnbounded := mp.dag.sinks.any fun s =>
    match mp.dag.toPlan s.nodeId with
    | some fp => !(fp.stateProfile m).bounded
    | none => false
  let anyCountDistinct := mp.dag.sinks.any fun s =>
    match mp.dag.toPlan s.nodeId with
    | some fp => (fp.stateProfile m).hasCountDistinct
    | none => false
  let flinkConfigStmts : List String :=
    [ "SET 'state.backend.type' = 'rocksdb';"
    , "SET 'state.backend.incremental' = 'true';"
    , "SET 'table.exec.mini-batch.enabled' = 'true';"
    , "SET 'table.exec.mini-batch.allow-latency' = '1 s';"
    , "SET 'table.exec.mini-batch.size' = '5000';"
    , "SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';"
    ] ++
    (if anyCountDistinct then ["SET 'table.optimizer.distinct-agg.split.enabled' = 'true';"] else []) ++
    flinkSettings.map (fun (k, v) => s!"SET {flinkOptLit k} = {flinkOptLit v};") ++
    (if anyUnbounded then
      ["-- WARNING: Some sinks contain stateful streamJoin or RetractableTopN operators. Do NOT apply a blanket state.ttl to slowly-changing dimension joins (it silently drops old dimension rows); prefer bounded temporalJoin, upsertAgg, or AppendOnlyTopN, or pass --state-ttl explicitly for ephemeral streams."]
     else [])
  let clientResiduals : List WireValue :=
    let rec tyToStr : Ty → String
      | .int64 => "bigint"
      | .double => "double"
      | .decimal12_2 => "numeric"
      | .boolean => "boolean"
      | .text => "text"
      | .date => "date"
      | .timestamp => "timestamp"
      | .jsonb => "jsonb"
      | .list e => s!"array<{tyToStr e}>"
    let allUdts : List (String × List (String × Ty)) :=
      mp.dag.sinks.flatMap fun s => s.spec.udtTypes
    let findUdtForCol (tbls : List String) (colName : String) : Option (String × List (String × Ty)) :=
      tbls.findSome? fun tbl =>
        (mp.dag.sinks.find? (·.spec.tableName == tbl)).bind fun s =>
          (s.spec.columns.find? (·.name == colName)).bind fun c =>
            c.sqlType.bind fun st =>
              allUdts.find? fun (uName, _) => st == s!"{uName}[]"
    let rec collectFromTables : List Sql.From → List String
      | [] => []
      | .item (.table t) :: rest => t :: collectFromTables rest
      | .leftJoin is _ :: rest =>
        (is.filterMap fun | .table t => some t | _ => none) ++ collectFromTables rest
      | _ :: rest => collectFromTables rest
    let rec collectFilterArrCols : Sql.Expr → List String
      | .col _ _ c => if c.startsWith "__arr_" then [c] else []
      | .cmp _ a b => collectFilterArrCols a ++ collectFilterArrCols b
      | .and a b | .or a b => collectFilterArrCols a ++ collectFilterArrCols b
      | .not a | .isNull a | .isNotNull a => collectFilterArrCols a
      | .fn _ args => args.flatMap collectFilterArrCols
      | _ => []
    (mp.postgresQueries.zipIdx).map fun (pq, qIdx) =>
      let (outNames, fromTbls, filterArrCols) : List String × List String × List String := match pq with
        | .mk _ items froms filters _ _ _ _ =>
          (items.map (·.2), collectFromTables froms, (filters.flatMap collectFilterArrCols).eraseDups)
        | .unionAll ns _ _ => (ns, [], [])
      let udtFieldsWire (fs : List (String × Ty)) : WireValue :=
        .arr (fs.map fun (fn, ft) => WireValue.mkObj [("name", .str fn), ("type", .str (tyToStr ft))]).toArray
      let scalarCols := outNames.filter fun n =>
        !(n.startsWith "__arr_") && !(n.startsWith "__udt_") && !(n.startsWith "__json_") && !(n.startsWith "__param_") && n != "__blob"
      let findBlobFields (tbls : List String) : List (String × Ty) :=
        (tbls.findSome? fun tbl =>
          (mp.dag.sinks.find? (·.spec.tableName == tbl)).bind fun s =>
            if s.spec.blobFields.isEmpty then none else some s.spec.blobFields).getD []
      let paramFilters : List WireValue := outNames.filterMap fun n =>
        if n.startsWith "__param_gt_" then
          some (WireValue.mkObj [
            ("field", .str (n.drop "__param_gt_".length)),
            ("op", .str ">"),
            ("paramCol", .str n)
          ])
        else none
      let baseFields : List (String × WireValue) :=
        if outNames.contains "__blob" then
          let bFields := findBlobFields fromTbls
          [("mode", .str "decompressRows"),
           ("encoding", .str "deflate"),
           ("blobCol", .str "__blob"),
           ("fields", udtFieldsWire bFields)]
        else if outNames.contains "__udt_b1" && outNames.contains "__udt_b2" then
          let (t1, f1) := (findUdtForCol fromTbls "__udt_b1").getD ("", [])
          let (t2, f2) := (findUdtForCol fromTbls "__udt_b2").getD ("", [])
          [("mode", .str "leftJoinProduct"),
           ("encoding", .str "pgCompositeArray"),
           ("b1", WireValue.mkObj [("col", .str "__udt_b1"), ("udtType", .str t1), ("fields", udtFieldsWire f1)]),
           ("b2", WireValue.mkObj [("col", .str "__udt_b2"), ("udtType", .str t2), ("fields", udtFieldsWire f2)]),
           ("filters", .arr paramFilters.toArray)]
        else if outNames.contains "__udt_items" then
          let (tn, fs) := (findUdtForCol fromTbls "__udt_items").getD ("", [])
          [("mode", .str "unnestComposite"),
           ("encoding", .str "pgCompositeArray"),
           ("col", .str "__udt_items"),
           ("udtType", .str tn),
           ("fields", udtFieldsWire fs)]
        else match outNames.find? (·.startsWith "__arr_") with
          | some arrCol =>
            [("mode", .str "unnestArray"),
             ("encoding", .str "pgArray"),
             ("arrayCol", .str arrCol)]
          | none =>
            [("mode", .str "direct")]
      let skewField : List (String × WireValue) :=
        if filterArrCols.length >= 2 then
          [("skewRouting", WireValue.mkObj [
            ("sinkTable", .str (fromTbls.headD "")),
            ("arrayCols", .arr (filterArrCols.map .str).toArray),
            ("strategies", .arr #[.str "bothGin", .str "typeFirst", .str "featFirst", .str "labelEarlyExit"])
          ])]
        else []
      WireValue.mkObj (
        [("queryIndex", toWire qIdx),
         ("scalarCols", .arr (scalarCols.map .str).toArray)] ++
        baseFields ++ skewField
      )
  pure (WireValue.mkObj [
    ("dagNodes", toWire mp.dag.nodes.size),
    ("dagSinks", toWire mp.dag.sinks.length),
    ("optimizedQueryIndices", .arr (optimizedIndices.map toWire).toArray),
    ("ruleReport", ruleReport.toWire),
    ("sinkSummaries", .arr sinkSummaries.toArray),
    ("flinkConfigStatements", .arr (flinkConfigStmts.map .str).toArray),
    ("flinkSourceDDLs", .arr (rendered.flinkSourceDDLs.map .str).toArray),
    ("flinkViewDDLs", .arr (rendered.flinkViewDDLs.map .str).toArray),
    ("flinkSinkDDLs", .arr (rendered.flinkSinkDDLs.map .str).toArray),
    ("flinkStatementSet", match rendered.flinkStatementSet with | some s => .str s | none => .null),
    ("targetSinkDDLs", .arr (rendered.postgresSinkDDLs.map .str).toArray),
    ("residualQueries", .arr (rendered.postgresQuerySQLs.map .str).toArray),
    ("clientResiduals", .arr clientResiduals.toArray),
    ("backfillSqls", .arr (backfillSqls.map .str).toArray)
  ])

def main : IO Unit := do
  let input ← readStdinAll
  match handleWorkload input with
  | .ok out => IO.println (SExpr.encode out)
  | .error e =>
    IO.eprintln s!"error: {e}"
    IO.Process.exit 1
