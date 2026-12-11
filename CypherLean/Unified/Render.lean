import CypherLean.GraphIR
import CypherLean.Render
import CypherLean.Sql.Portable
import CypherLean.Materialize.RenderFlink
import CypherLean.Unified.Bridge
import CypherLean.Unified.Lower

/-!
# Unified IR Renderers (Pretty Plan Tree, Cypher, Flink SQL, Spark Structured Streaming, Batch SQL)

Renders a unified `GraphIR.Plan` directly to any target paradigm:
- `renderUnifiedPlan`: human-readable algebraic operator tree
- `renderUnifiedCypher`: native Cypher query (for graph or SQL→Graph lifted plans)
- `renderUnifiedFlink`: native Flink SQL continuous query
- `renderUnifiedSparkStreaming`: native Spark Structured Streaming SQL
- `renderUnifiedBatchSql`: lowers to `Sql.Select`, runs `Optimize/Pipeline.lean`,
  and renders to PostgreSQL / Spark Batch / DuckDB / Trino.
-/

namespace CypherLean.Unified

open CypherLean GraphIR Materialize

/-! ## Expression Pretty-Printer (shared across Cypher, Flink, Spark, Plan Tree) -/

def renderLit : GraphIR.Lit → String
  | .null => "NULL"
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int n => toString n
  | .float bits => toString (Float.ofBits bits.toUInt64)
  | .string s => "'" ++ s.replace "'" "''" ++ "'"

def renderBinOp (sqlStyle : Bool) : GraphIR.BinaryOp → String
  | .eq => "="
  | .neq => "<>"
  | .lt => "<"
  | .lte => "<="
  | .gt => ">"
  | .gte => ">="
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .and => if sqlStyle then "AND" else "AND"
  | .or => if sqlStyle then "OR" else "OR"

partial def renderGraphExpr (sqlStyle : Bool := false) : GraphIR.Expr → String
  | .lit v => renderLit v
  | .binding name => name
  | .property b p _ => s!"{b}.{p}"
  | .binary op a b =>
    s!"({renderGraphExpr sqlStyle a} {renderBinOp sqlStyle op} {renderGraphExpr sqlStyle b})"
  | .stringPredicate .startsWith t p =>
    if sqlStyle then s!"{renderGraphExpr sqlStyle t} LIKE {renderGraphExpr sqlStyle p} || '%'"
    else s!"{renderGraphExpr sqlStyle t} STARTS WITH {renderGraphExpr sqlStyle p}"
  | .stringPredicate .endsWith t p =>
    if sqlStyle then s!"{renderGraphExpr sqlStyle t} LIKE '%' || {renderGraphExpr sqlStyle p}"
    else s!"{renderGraphExpr sqlStyle t} ENDS WITH {renderGraphExpr sqlStyle p}"
  | .stringPredicate .contains t p =>
    if sqlStyle then s!"{renderGraphExpr sqlStyle t} LIKE '%' || {renderGraphExpr sqlStyle p} || '%'"
    else s!"{renderGraphExpr sqlStyle t} CONTAINS {renderGraphExpr sqlStyle p}"
  | .not a => s!"NOT ({renderGraphExpr sqlStyle a})"
  | .isNull a => s!"{renderGraphExpr sqlStyle a} IS NULL"
  | .isNotNull a => s!"{renderGraphExpr sqlStyle a} IS NOT NULL"
  | .call "count_star" [] => "COUNT(*)"
  | .call "cast" [e, .lit (.string ty)] => s!"CAST({renderGraphExpr sqlStyle e} AS {ty})"
  | .call name args =>
    let argStr := String.intercalate ", " (args.map (renderGraphExpr sqlStyle))
    s!"{name}({argStr})"
  | .list xs => "[" ++ String.intercalate ", " (xs.map (renderGraphExpr sqlStyle)) ++ "]"
  | .caseWhen arms els? =>
    let armStr := String.intercalate " " (arms.map fun (c, v) =>
      s!"WHEN {renderGraphExpr sqlStyle c} THEN {renderGraphExpr sqlStyle v}")
    let elsStr := match els? with | some e => s!" ELSE {renderGraphExpr sqlStyle e}" | none => ""
    s!"CASE {armStr}{elsStr} END"

def renderAggCall (sqlStyle : Bool) (ac : GraphIR.AggCall) : String :=
  let dist := if ac.distinct then "DISTINCT " else ""
  let fnStr := match ac.kind, ac.arg with
    | .countRows, none => "COUNT(*)"
    | .countRows, some e => s!"COUNT({dist}{renderGraphExpr sqlStyle e})"
    | .countDistinct, some e => s!"COUNT(DISTINCT {renderGraphExpr sqlStyle e})"
    | .sum, some e | .sumOrZero, some e => s!"SUM({dist}{renderGraphExpr sqlStyle e})"
    | .avg, some e | .avgOrZero, some e | .avgOrNull, some e => s!"AVG({dist}{renderGraphExpr sqlStyle e})"
    | .min, some e | .minOrNull, some e => s!"MIN({renderGraphExpr sqlStyle e})"
    | .max, some e | .maxOrNull, some e => s!"MAX({renderGraphExpr sqlStyle e})"
    | .collectNonNull, some e | .collectList, some e | .collectRows, some e =>
      if sqlStyle then s!"COLLECT_LIST({renderGraphExpr sqlStyle e})"
      else s!"collect({dist}{renderGraphExpr sqlStyle e})"
    | _, some e => s!"COUNT({renderGraphExpr sqlStyle e})"
    | _, none => "COUNT(*)"
  s!"{fnStr} AS {ac.alias}"

private def formatDurationMs (ms : Nat) : String :=
  if ms % 86400000 == 0 && ms > 0 then s!"{ms / 86400000} DAYS"
  else if ms % 3600000 == 0 && ms > 0 then s!"{ms / 3600000} HOURS"
  else if ms % 60000 == 0 && ms > 0 then s!"{ms / 60000} MINUTES"
  else if ms % 1000 == 0 && ms > 0 then s!"{ms / 1000} SECONDS"
  else s!"{ms} MILLISECONDS"

private def formatFlinkInterval (ms : Nat) : String :=
  if ms % 86400000 == 0 && ms > 0 then s!"INTERVAL '{ms / 86400000}' DAY"
  else if ms % 3600000 == 0 && ms > 0 then s!"INTERVAL '{ms / 3600000}' HOUR"
  else if ms % 60000 == 0 && ms > 0 then s!"INTERVAL '{ms / 60000}' MINUTE"
  else if ms % 1000 == 0 && ms > 0 then s!"INTERVAL '{ms / 1000}' SECOND"
  else
    let secs := ms / 1000
    let rem := ms % 1000
    let pad := if rem < 10 then s!"00{rem}" else if rem < 100 then s!"0{rem}" else s!"{rem}"
    s!"INTERVAL '0 00:00:{secs}.{pad}' DAY TO SECOND(3)"

private def renderWindowSpec : StreamWindowSpec → String
  | .tumble sz => s!"TUMBLE({formatDurationMs sz})"
  | .hop sl sz => s!"HOP(slide={formatDurationMs sl}, size={formatDurationMs sz})"
  | .cumulate st sz => s!"CUMULATE(step={formatDurationMs st}, max={formatDurationMs sz})"
  | .session gap => s!"SESSION(gap={formatDurationMs gap})"

private def renderLabelExpr : LabelExpr → String
  | .any => ""
  | .anyOf ls => String.intercalate "|" ls
  | .allOf ls => String.intercalate ":" ls
  | .not inner => s!"!{renderLabelExpr inner}"

/-! ## 1. Pretty-Print Unified `GraphIR.Plan` Operator Tree -/

private def indentStr (n : Nat) : String := String.mk (List.replicate (n * 2) ' ')

partial def renderNodeTree (ind : Nat) : GraphIR.Node → String
  | .graphReturn fields _ inp =>
    s!"{indentStr ind}Return [{String.intercalate ", " fields}]\n{renderNodeTree (ind + 1) inp}"
  | .graphNodeScan _ b labels =>
    let l := renderLabelExpr labels
    s!"{indentStr ind}GraphNodeScan ({b}{if l.isEmpty then "" else ":" ++ l})"
  | .graphOneRow => s!"{indentStr ind}OneRow"
  | .graphCorrelate bs => s!"{indentStr ind}Correlate [{String.intercalate ", " bs}]"
  | .graphExpand s inp =>
    let rel := renderLabelExpr s.relTypes
    let tgt := renderLabelExpr s.targetLabels
    let lenStr := match s.length.min, s.length.max with
      | 1, some 1 => ""
      | lo, none => s!"*{lo}.."
      | lo, some hi => s!"*{lo}..{hi}"
    let arrow := match s.dir with
      | .out => s!"-[:{rel}{lenStr}]->"
      | .inbound => s!"<-[:{rel}{lenStr}]-"
      | .both => s!"-[:{rel}{lenStr}]-"
    s!"{indentStr ind}GraphExpand ({s.source}){arrow}({s.target}:{tgt}) [{reprStr s.pathMode}]\n{renderNodeTree (ind + 1) inp}"
  | .graphFilter cond inp =>
    s!"{indentStr ind}Filter ({renderGraphExpr false cond})\n{renderNodeTree (ind + 1) inp}"
  | .graphProject _ items _ inp =>
    let its := String.intercalate ", " (items.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}")
    s!"{indentStr ind}Project [{its}]\n{renderNodeTree (ind + 1) inp}"
  | .graphApply kind _ outs _ l r =>
    s!"{indentStr ind}Apply({reprStr kind}, outs=[{String.intercalate ", " outs}])\n{renderNodeTree (ind + 1) l}\n{renderNodeTree (ind + 1) r}"
  | .graphDistinct ks _ _ inp =>
    s!"{indentStr ind}Distinct [{String.intercalate ", " ks}]\n{renderNodeTree (ind + 1) inp}"
  | .graphSort ks inp =>
    let s := String.intercalate ", " (ks.map fun k => s!"{renderGraphExpr false k.expr} {if k.dir == .asc then "ASC" else "DESC"}")
    s!"{indentStr ind}Sort [{s}]\n{renderNodeTree (ind + 1) inp}"
  | .graphSlice off lim _ inp =>
    s!"{indentStr ind}Slice (offset={off}, limit={reprStr lim})\n{renderNodeTree (ind + 1) inp}"
  | .graphAggregate grp aggs _ inp =>
    let g := String.intercalate ", " (grp.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}")
    let a := String.intercalate ", " (aggs.map (renderAggCall false))
    s!"{indentStr ind}Aggregate (group=[{g}], aggs=[{a}])\n{renderNodeTree (ind + 1) inp}"
  | .graphCollect v _ _ a inp =>
    s!"{indentStr ind}Collect ({renderGraphExpr false v} AS {a})\n{renderNodeTree (ind + 1) inp}"
  | .graphUnwind e b outer inp =>
    s!"{indentStr ind}Unwind ({renderGraphExpr false e} AS {b}, outer={outer})\n{renderNodeTree (ind + 1) inp}"
  | .graphQuantifier k item e p out inp =>
    s!"{indentStr ind}Quantifier({reprStr k} {item} IN {renderGraphExpr false e} WHERE {renderGraphExpr false p} AS {out})\n{renderNodeTree (ind + 1) inp}"
  | .graphUnion all _ l r =>
    s!"{indentStr ind}Union(all={all})\n{renderNodeTree (ind + 1) l}\n{renderNodeTree (ind + 1) r}"
  | .tableScan tbl alias =>
    s!"{indentStr ind}TableScan ({tbl}{if alias == tbl then "" else " AS " ++ alias})"
  | .streamDedup inp pk tc keepLast =>
    s!"{indentStr ind}StreamDedup (pk=[{String.intercalate ", " pk}], time={tc}, keepLast={keepLast})\n{renderNodeTree (ind + 1) inp}"
  | .streamTemporalJoin isLeft p b pt pks bks _ _ _ =>
    let j := if isLeft then "LEFT TEMPORAL JOIN" else "TEMPORAL JOIN"
    let ks := String.intercalate ", " ((pks.zip bks).map fun (pe, bk) => s!"{renderGraphExpr true pe} = {bk}")
    s!"{indentStr ind}StreamTemporalJoin ({j}, AS OF {pt}, on=[{ks}])\n{renderNodeTree (ind + 1) p}\n{renderNodeTree (ind + 1) b}"
  | .streamIntervalJoin isLeft l r lt rt lo hi _ _ _ _ _ =>
    let j := if isLeft then "LEFT" else "INNER"
    s!"{indentStr ind}StreamIntervalJoin ({j}, {rt} BETWEEN {lt}+{lo}ms AND {lt}+{hi}ms)\n{renderNodeTree (ind + 1) l}\n{renderNodeTree (ind + 1) r}"
  | .streamJoin isLeft l r onPreds _ _ =>
    let j := if isLeft then "LEFT" else "INNER"
    let ps := String.intercalate " AND " (onPreds.map (renderGraphExpr true))
    s!"{indentStr ind}StreamJoin ({j}, on=[{ps}])\n{renderNodeTree (ind + 1) l}\n{renderNodeTree (ind + 1) r}"
  | .streamWindowAgg inp tc spec grp aggs =>
    let g := String.intercalate ", " (grp.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}")
    let a := String.intercalate ", " (aggs.map (renderAggCall true))
    s!"{indentStr ind}StreamWindowAgg ({renderWindowSpec spec} ON {tc}, group=[{g}], aggs=[{a}])\n{renderNodeTree (ind + 1) inp}"
  | .streamTopN inp pk ob lim =>
    let obs := String.intercalate ", " (ob.map fun k => s!"{renderGraphExpr true k.expr} {if k.dir == .asc then "ASC" else "DESC"}")
    s!"{indentStr ind}StreamTopN (partition=[{String.intercalate ", " pk}], order=[{obs}], limit={lim})\n{renderNodeTree (ind + 1) inp}"
  | .streamMatchRecognize inp _ _ measures pat withinMs _ =>
    let ms := String.intercalate ", " (measures.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}")
    s!"{indentStr ind}StreamMatchRecognize (pattern={pat}, within={reprStr withinMs}, measures=[{ms}])\n{renderNodeTree (ind + 1) inp}"

def renderUnifiedPlan (p : GraphIR.Plan) : String :=
  s!"UnifiedPlan(lang={reprStr p.policy.language}, graphOnly={p.root.isGraphOnly})\n{renderNodeTree 1 p.root}"

/-! ## 2. Render Unified `GraphIR.Plan` → Native Cypher -/

private structure CypherParts where
  matchPatterns : List String := []
  optionalMatches : List String := []
  unwinds : List String := []
  wheres : List String := []
  returnItems : List String := []
  distinct : Bool := false
  orderBy : List String := []
  offset : Nat := 0
  limit : Option Nat := none

private partial def collectCypherParts (n : GraphIR.Node) : Except String CypherParts := do
  match n with
  | .graphCorrelate _ => pure {}
  | .graphOneRow => pure {}
  | .graphNodeScan _ b labels =>
    let lbl := renderLabelExpr labels
    pure { matchPatterns := [s!"({b}{if lbl.isEmpty then "" else ":" ++ lbl})"] }
  | .graphExpand s inp =>
    let prev ← collectCypherParts inp
    let relLbl := renderLabelExpr s.relTypes
    let tgtLbl := renderLabelExpr s.targetLabels
    let rv := s.relBinding.getD ""
    let lenStr := match s.length.min, s.length.max with
      | 1, some 1 => ""
      | lo, none => s!"*{lo}.."
      | lo, some hi => s!"*{lo}..{hi}"
    let relSpec := s!"[{rv}{if relLbl.isEmpty then "" else ":" ++ relLbl}{lenStr}]"
    let tgtSpec :=
      if s.targetMode == .existing then s!"({s.target})"
      else s!"({s.target}{if tgtLbl.isEmpty then "" else ":" ++ tgtLbl})"
    let step := match s.dir with
      | .out => s!"-{relSpec}->{tgtSpec}"
      | .inbound => s!"<-{relSpec}-{tgtSpec}"
      | .both => s!"-{relSpec}-{tgtSpec}"
    let matchPatterns' :=
      if s.targetMode == .existing then
        prev.matchPatterns ++ [s!"({s.source})" ++ step]
      else
        match prev.matchPatterns.reverse with
        | last :: rest => (rest.reverse) ++ [last ++ step]
        | [] => [s!"({s.source})" ++ step]
    pure { prev with matchPatterns := matchPatterns' }
  | .graphApply .inner _ _ _ l r =>
    let pl ← collectCypherParts l
    let pr ← collectCypherParts r
    pure { pl with matchPatterns := pl.matchPatterns ++ pr.matchPatterns, wheres := pl.wheres ++ pr.wheres }
  | .graphApply .optional _ _ _ l r =>
    let pl ← collectCypherParts l
    let pr ← collectCypherParts r
    pure { pl with optionalMatches := pl.optionalMatches ++ pr.matchPatterns }
  | .graphApply .semi _ _ _ l r =>
    let pl ← collectCypherParts l
    let pr ← collectCypherParts r
    let exPat := String.intercalate ", " pr.matchPatterns
    pure { pl with wheres := pl.wheres ++ [s!"EXISTS \{ MATCH {exPat} }"] }
  | .graphApply .anti _ _ _ l r =>
    let pl ← collectCypherParts l
    let pr ← collectCypherParts r
    let exPat := String.intercalate ", " pr.matchPatterns
    pure { pl with wheres := pl.wheres ++ [s!"NOT EXISTS \{ MATCH {exPat} }"] }
  | .graphUnwind expr bind _ inp =>
    let prev ← collectCypherParts inp
    pure { prev with unwinds := prev.unwinds ++ [s!"UNWIND {renderGraphExpr false expr} AS {bind}"] }
  | .graphFilter cond inp =>
    let prev ← collectCypherParts inp
    pure { prev with wheres := prev.wheres ++ [renderGraphExpr false cond] }
  | .graphProject _ items _ inp =>
    let prev ← collectCypherParts inp
    let rits := items.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}"
    pure { prev with returnItems := rits }
  | .graphAggregate grp aggs _ inp =>
    let prev ← collectCypherParts inp
    let gits := grp.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}"
    let aits := aggs.map (renderAggCall false)
    pure { prev with returnItems := gits ++ aits }
  | .graphDistinct _ _ _ inp =>
    let prev ← collectCypherParts inp
    pure { prev with distinct := true }
  | .graphSort ks inp =>
    let prev ← collectCypherParts inp
    let ob := ks.map fun k => s!"{renderGraphExpr false k.expr} {if k.dir == .asc then "ASC" else "DESC"}"
    pure { prev with orderBy := ob }
  | .graphSlice off lim _ inp =>
    let prev ← collectCypherParts inp
    pure { prev with offset := off, limit := lim }
  | .graphReturn fields _ inp =>
    let prev ← collectCypherParts inp
    let rits := if prev.returnItems.isEmpty then fields else prev.returnItems
    pure { prev with returnItems := rits }
  | other =>
    throw s!"renderUnifiedCypher: cannot render node {reprStr other}"

/-- Render a graph-fragment unified `GraphIR.Plan` into executable Cypher! -/
def renderUnifiedCypher (p : GraphIR.Plan) : Except String String := do
  let parts ← collectCypherParts p.root
  let matchClause := if parts.matchPatterns.isEmpty then "" else "MATCH " ++ String.intercalate ", " parts.matchPatterns
  let optClause := String.join (parts.optionalMatches.map fun om => s!"\nOPTIONAL MATCH {om}")
  let unwindClause := String.join (parts.unwinds.map fun u => s!"\n{u}")
  let whereClause := if parts.wheres.isEmpty then "" else "\nWHERE " ++ String.intercalate " AND " parts.wheres
  let distStr := if parts.distinct then "DISTINCT " else ""
  let retClause := "\nRETURN " ++ distStr ++ String.intercalate ", " parts.returnItems
  let orderClause := if parts.orderBy.isEmpty then "" else "\nORDER BY " ++ String.intercalate ", " parts.orderBy
  let skipClause := if parts.offset == 0 then "" else s!"\nSKIP {parts.offset}"
  let limClause := match parts.limit with | some n => s!"\nLIMIT {n}" | none => ""
  pure (matchClause ++ optClause ++ unwindClause ++ whereClause ++ retClause ++ orderClause ++ skipClause ++ limClause)

/-! ## 3. Render Unified `GraphIR.Plan` → Native Flink SQL & Spark Structured Streaming -/

private partial def renderStreamNodeFlink (n : GraphIR.Node) : Except String String := do
  match n with
  | .graphReturn _ _ inp => renderStreamNodeFlink inp
  | .tableScan tbl _ => pure s!"SELECT * FROM `{tbl}`"
  | .graphFilter cond inp =>
    match inp with
    | .tableScan tbl _ => pure s!"SELECT * FROM `{tbl}` WHERE {renderGraphExpr true cond}"
    | _ =>
      let sub ← renderStreamNodeFlink inp
      pure s!"SELECT * FROM ({sub}) AS _f WHERE {renderGraphExpr true cond}"
  | .graphProject _ items _ inp =>
    let sel := String.intercalate ", " (items.map fun it => s!"{renderGraphExpr true it.expr} AS `{it.alias}`")
    match inp with
    | .tableScan tbl _ => pure s!"SELECT {sel} FROM `{tbl}`"
    | _ =>
      let sub ← renderStreamNodeFlink inp
      pure s!"SELECT {sel} FROM ({sub}) AS _p"
  | .streamWindowAgg inp tc spec grp aggs =>
    let sub ← match inp with
      | .tableScan tbl _ => pure s!"TABLE `{tbl}`"
      | _ =>
        let s ← renderStreamNodeFlink inp
        pure s!"TABLE ({s})"
    let tvf := match spec with
      | .tumble sz => s!"TABLE(TUMBLE({sub}, DESCRIPTOR(`{tc}`), {formatFlinkInterval sz}))"
      | .hop sl sz => s!"TABLE(HOP({sub}, DESCRIPTOR(`{tc}`), {formatFlinkInterval sl}, {formatFlinkInterval sz}))"
      | .cumulate st sz => s!"TABLE(CUMULATE({sub}, DESCRIPTOR(`{tc}`), {formatFlinkInterval st}, {formatFlinkInterval sz}))"
      | .session gap => s!"TABLE(SESSION({sub}, DESCRIPTOR(`{tc}`), {formatFlinkInterval gap}))"
    let gkSel := grp.map fun it => s!"{renderGraphExpr true it.expr} AS `{it.alias}`"
    let gkGb := grp.map fun it => renderGraphExpr true it.expr
    let aggSel := aggs.map (renderAggCall true)
    let sel := String.intercalate ", " (["window_start", "window_end"] ++ gkSel ++ aggSel)
    let gb := String.intercalate ", " (["window_start", "window_end"] ++ gkGb)
    pure s!"SELECT {sel}\nFROM {tvf}\nGROUP BY {gb}"
  | .streamTemporalJoin isLeft probe build pt pks bks extraOn _ _ =>
    let pSql ← match probe with | .tableScan t _ => pure s!"`{t}`" | _ => do pure s!"({← renderStreamNodeFlink probe})"
    let bSql ← match build with | .tableScan t _ => pure s!"`{t}`" | _ => do pure s!"({← renderStreamNodeFlink build})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let keyConds := (pks.zip bks).map fun (pe, bk) => s!"{renderGraphExpr true pe} = build.`{bk}`"
    let exConds := extraOn.map (renderGraphExpr true)
    let onStr := String.intercalate " AND " (keyConds ++ exConds)
    pure s!"SELECT *\nFROM {pSql} AS probe\n{jkw} {bSql} FOR SYSTEM_TIME AS OF probe.`{pt}` AS build\n  ON {onStr}"
  | .streamIntervalJoin isLeft l r lt rt lo hi lk rk extraOn _ _ =>
    let lSql ← match l with | .tableScan t _ => pure s!"`{t}`" | _ => do pure s!"({← renderStreamNodeFlink l})"
    let rSql ← match r with | .tableScan t _ => pure s!"`{t}`" | _ => do pure s!"({← renderStreamNodeFlink r})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let keyConds := (lk.zip rk).map fun (a, b) => s!"{renderGraphExpr true a} = {renderGraphExpr true b}"
    let timeCond := s!"right.`{rt}` BETWEEN left.`{lt}` + {formatFlinkInterval lo.natAbs} AND left.`{lt}` + {formatFlinkInterval hi.natAbs}"
    let onStr := String.intercalate " AND " (keyConds ++ [timeCond] ++ extraOn.map (renderGraphExpr true))
    pure s!"SELECT *\nFROM {lSql} AS left\n{jkw} {rSql} AS right\n  ON {onStr}"
  | .streamJoin isLeft l r onPreds _ _ =>
    let lSql ← match l with | .tableScan t _ => pure s!"`{t}`" | _ => do pure s!"({← renderStreamNodeFlink l})"
    let rSql ← match r with | .tableScan t _ => pure s!"`{t}`" | _ => do pure s!"({← renderStreamNodeFlink r})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let onStr := if onPreds.isEmpty then "TRUE" else String.intercalate " AND " (onPreds.map (renderGraphExpr true))
    pure s!"SELECT *\nFROM {lSql} AS _l\n{jkw} {rSql} AS _r\n  ON {onStr}"
  | .streamDedup inp pk tc keepLast =>
    let sub ← renderStreamNodeFlink inp
    let part := String.intercalate ", " (pk.map fun c => s!"`{c}`")
    let dir := if keepLast then "DESC" else "ASC"
    pure s!"SELECT * FROM (\n  SELECT *, ROW_NUMBER() OVER (PARTITION BY {part} ORDER BY `{tc}` {dir}) AS __rn\n  FROM ({sub}) AS _src\n) WHERE __rn = 1"
  | .streamTopN inp pk ob lim =>
    let sub ← renderStreamNodeFlink inp
    let part := String.intercalate ", " (pk.map fun c => s!"`{c}`")
    let obs := String.intercalate ", " (ob.map fun k => s!"{renderGraphExpr true k.expr} {if k.dir == .asc then "ASC" else "DESC"}")
    let partClause := if pk.isEmpty then "" else s!"PARTITION BY {part} "
    pure s!"SELECT * FROM (\n  SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {obs}) AS __rn\n  FROM ({sub}) AS _src\n) WHERE __rn <= {lim}"
  | .graphAggregate grp aggs _ inp =>
    let sub ← match inp with | .tableScan t _ => pure s!"`{t}`" | _ => do pure s!"({← renderStreamNodeFlink inp}) AS _g"
    let gkSel := grp.map fun it => s!"{renderGraphExpr true it.expr} AS `{it.alias}`"
    let aggSel := aggs.map (renderAggCall true)
    let sel := String.intercalate ", " (gkSel ++ aggSel)
    let gb := String.intercalate ", " (grp.map fun it => renderGraphExpr true it.expr)
    pure (s!"SELECT {sel}\nFROM {sub}" ++ (if gb.isEmpty then "" else s!"\nGROUP BY {gb}"))
  | .graphSort ks inp =>
    let sub ← renderStreamNodeFlink inp
    let obs := String.intercalate ", " (ks.map fun k => s!"{renderGraphExpr true k.expr} {if k.dir == .asc then "ASC" else "DESC"}")
    pure s!"SELECT * FROM ({sub}) AS _s ORDER BY {obs}"
  | .graphSlice off lim _ inp =>
    let sub ← renderStreamNodeFlink inp
    let limStr := match lim with | some n => s!" LIMIT {n}" | none => ""
    let offStr := if off == 0 then "" else s!" OFFSET {off}"
    pure s!"SELECT * FROM ({sub}) AS _sl{limStr}{offStr}"
  | .graphDistinct _ _ _ inp =>
    let sub ← renderStreamNodeFlink inp
    pure s!"SELECT DISTINCT * FROM ({sub}) AS _d"
  | .graphUnion all _ l r =>
    let sl ← renderStreamNodeFlink l
    let sr ← renderStreamNodeFlink r
    pure s!"({sl})\n{if all then "UNION ALL" else "UNION"}\n({sr})"
  | other => throw s!"renderUnifiedFlink: unsupported node {reprStr other}"

/-- Render a unified `GraphIR.Plan` directly to native Flink SQL!
Uses `Materialize.renderFlinkSelect` when the plan maps cleanly to `FlinkPlan`,
otherwise uses the general unified Flink SQL renderer. -/
def renderUnifiedFlink (_m : Mapping) (p : GraphIR.Plan) : Except String String :=
  match nodeToFlinkPlan? p.root with
  | some fp =>
    match renderFlinkSelect fp with
    | .ok sql => pure sql
    | .error _ => renderStreamNodeFlink p.root
  | none => renderStreamNodeFlink p.root

/-- Render a unified `GraphIR.Plan` directly to Spark Structured Streaming SQL! -/
partial def renderUnifiedSparkStreaming (n : GraphIR.Node) : Except String String := do
  match n with
  | .graphReturn _ _ inp => renderUnifiedSparkStreaming inp
  | .tableScan tbl _ => pure s!"SELECT * FROM {tbl}"
  | .graphFilter cond inp =>
    match inp with
    | .tableScan tbl _ => pure s!"SELECT * FROM {tbl} WHERE {renderGraphExpr true cond}"
    | _ => pure s!"SELECT * FROM ({← renderUnifiedSparkStreaming inp}) _f WHERE {renderGraphExpr true cond}"
  | .graphProject _ items _ inp =>
    let sel := String.intercalate ", " (items.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}")
    match inp with
    | .tableScan tbl _ => pure s!"SELECT {sel} FROM {tbl}"
    | _ => pure s!"SELECT {sel} FROM ({← renderUnifiedSparkStreaming inp}) _p"
  | .streamWindowAgg inp tc spec grp aggs =>
    let sub ← match inp with
      | .tableScan tbl _ => pure tbl
      | _ => pure s!"({← renderUnifiedSparkStreaming inp}) _w"
    let winExpr := match spec with
      | .tumble sz => s!"window({tc}, '{formatDurationMs sz |>.toLower}')"
      | .hop sl sz => s!"window({tc}, '{formatDurationMs sz |>.toLower}', '{formatDurationMs sl |>.toLower}')"
      | .cumulate st sz => s!"window({tc}, '{formatDurationMs sz |>.toLower}', '{formatDurationMs st |>.toLower}')"
      | .session gap => s!"session_window({tc}, '{formatDurationMs gap |>.toLower}')"
    let gkSel := grp.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}"
    let gkGb := grp.map fun it => renderGraphExpr true it.expr
    let aggSel := aggs.map (renderAggCall true)
    let sel := String.intercalate ", " ([s!"{winExpr}.start AS window_start", s!"{winExpr}.end AS window_end"] ++ gkSel ++ aggSel)
    let gb := String.intercalate ", " ([winExpr] ++ gkGb)
    pure s!"SELECT {sel}\nFROM {sub}\nGROUP BY {gb}"
  | .streamDedup inp pk tc keepLast =>
    let sub ← match inp with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedSparkStreaming inp}) _d"
    let part := String.intercalate ", " pk
    let dir := if keepLast then "DESC" else "ASC"
    pure s!"SELECT *\nFROM {sub}\nQUALIFY ROW_NUMBER() OVER (PARTITION BY {part} ORDER BY {tc} {dir}) = 1"
  | .streamTopN inp pk ob lim =>
    let sub ← match inp with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedSparkStreaming inp}) _t"
    let part := String.intercalate ", " pk
    let obs := String.intercalate ", " (ob.map fun k => s!"{renderGraphExpr true k.expr} {if k.dir == .asc then "ASC" else "DESC"}")
    let partClause := if pk.isEmpty then "" else s!"PARTITION BY {part} "
    pure s!"SELECT *\nFROM {sub}\nQUALIFY ROW_NUMBER() OVER ({partClause}ORDER BY {obs}) <= {lim}"
  | .graphAggregate grp aggs _ inp =>
    let sub ← match inp with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedSparkStreaming inp}) _g"
    let gkSel := grp.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}"
    let aggSel := aggs.map (renderAggCall true)
    let sel := String.intercalate ", " (gkSel ++ aggSel)
    let gb := String.intercalate ", " (grp.map fun it => renderGraphExpr true it.expr)
    pure (s!"SELECT {sel}\nFROM {sub}" ++ (if gb.isEmpty then "" else s!"\nGROUP BY {gb}"))
  | .streamTemporalJoin isLeft probe build pt pks bks extraOn _ _ =>
    let pSql ← match probe with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedSparkStreaming probe})"
    let bSql ← match build with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedSparkStreaming build})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let keyConds := (pks.zip bks).map fun (pe, bk) => s!"{renderGraphExpr true pe} = build.{bk}"
    let onStr := String.intercalate " AND " (keyConds ++ extraOn.map (renderGraphExpr true))
    pure s!"SELECT * /* as-of {pt} */\nFROM {pSql} probe\n{jkw} {bSql} build\n  ON {onStr}"
  | .streamJoin isLeft l r onPreds _ _ =>
    let lSql ← match l with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedSparkStreaming l})"
    let rSql ← match r with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedSparkStreaming r})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let onStr := if onPreds.isEmpty then "TRUE" else String.intercalate " AND " (onPreds.map (renderGraphExpr true))
    pure s!"SELECT *\nFROM {lSql} _l\n{jkw} {rSql} _r\n  ON {onStr}"
  | other => renderStreamNodeFlink other

/-- Render a streaming unified `GraphIR.Plan` directly to native Confluent ksqlDB SQL
(`WINDOW TUMBLING/HOPPING/SESSION (...)`, `EMIT CHANGES`). -/
partial def renderUnifiedKsql (n : GraphIR.Node) : Except String String := do
  match n with
  | .graphReturn _ _ inp => renderUnifiedKsql inp
  | .tableScan tbl _ => pure s!"SELECT * FROM {tbl} EMIT CHANGES"
  | .graphFilter cond inp =>
    match inp with
    | .tableScan tbl _ => pure s!"SELECT * FROM {tbl} WHERE {renderGraphExpr true cond} EMIT CHANGES"
    | _ => pure s!"SELECT * FROM ({← renderUnifiedKsql inp}) WHERE {renderGraphExpr true cond} EMIT CHANGES"
  | .graphProject _ items _ inp =>
    let sel := String.intercalate ", " (items.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}")
    match inp with
    | .tableScan tbl _ => pure s!"SELECT {sel} FROM {tbl} EMIT CHANGES"
    | .graphFilter cond (.tableScan tbl _) =>
      pure s!"SELECT {sel}\nFROM {tbl}\nWHERE {renderGraphExpr true cond}\nEMIT CHANGES"
    | _ => pure s!"SELECT {sel} FROM ({← renderUnifiedKsql inp}) EMIT CHANGES"
  | .streamWindowAgg inp _ spec grp aggs =>
    let (srcTbl, whereClause) ← match inp with
      | .tableScan tbl _ => pure (tbl, "")
      | .graphFilter cond (.tableScan tbl _) => pure (tbl, s!"\nWHERE {renderGraphExpr true cond}")
      | _ => pure (s!"({← renderUnifiedKsql inp})", "")
    let winClause := match spec with
      | .tumble sz => s!"WINDOW TUMBLING (SIZE {formatDurationMs sz})"
      | .hop sl sz => s!"WINDOW HOPPING (SIZE {formatDurationMs sz}, ADVANCE BY {formatDurationMs sl})"
      | .cumulate st sz => s!"WINDOW HOPPING (SIZE {formatDurationMs sz}, ADVANCE BY {formatDurationMs st})"
      | .session gap => s!"WINDOW SESSION ({formatDurationMs gap})"
    let gkSel := grp.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}"
    let gkGb := grp.map fun it => renderGraphExpr true it.expr
    let aggSel := aggs.map (renderAggCall true)
    let sel := String.intercalate ", " (["WINDOWSTART AS window_start", "WINDOWEND AS window_end"] ++ gkSel ++ aggSel)
    let gb := if gkGb.isEmpty then "" else s!"\nGROUP BY {String.intercalate ", " gkGb}"
    pure s!"SELECT {sel}\nFROM {srcTbl}\n{winClause}{whereClause}{gb}\nEMIT CHANGES"
  | .graphAggregate grp aggs _ inp =>
    let (srcTbl, whereClause) ← match inp with
      | .tableScan tbl _ => pure (tbl, "")
      | .graphFilter cond (.tableScan tbl _) => pure (tbl, s!"\nWHERE {renderGraphExpr true cond}")
      | _ => pure (s!"({← renderUnifiedKsql inp})", "")
    let gkSel := grp.map fun it => s!"{renderGraphExpr true it.expr} AS {it.alias}"
    let aggSel := aggs.map (renderAggCall true)
    let sel := String.intercalate ", " (gkSel ++ aggSel)
    let gb := String.intercalate ", " (grp.map fun it => renderGraphExpr true it.expr)
    pure (s!"SELECT {sel}\nFROM {srcTbl}{whereClause}" ++ (if gb.isEmpty then "" else s!"\nGROUP BY {gb}") ++ "\nEMIT CHANGES")
  | .streamTemporalJoin isLeft probe build _ pks bks extraOn _ _ =>
    let pSql ← match probe with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedKsql probe})"
    let bSql ← match build with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedKsql build})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let keyConds := (pks.zip bks).map fun (pe, bk) => s!"{renderGraphExpr true pe} = build.{bk}"
    let onStr := String.intercalate " AND " (keyConds ++ extraOn.map (renderGraphExpr true))
    pure s!"SELECT *\nFROM {pSql} probe\n{jkw} {bSql} build\n  ON {onStr}\nEMIT CHANGES"
  | .streamJoin isLeft l r onPreds _ _ =>
    let lSql ← match l with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedKsql l})"
    let rSql ← match r with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedKsql r})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let onStr := if onPreds.isEmpty then "TRUE" else String.intercalate " AND " (onPreds.map (renderGraphExpr true))
    pure s!"SELECT *\nFROM {lSql} _l\n{jkw} {rSql} _r\n  ON {onStr}\nEMIT CHANGES"
  | other => renderStreamNodeFlink other

/-- Render a streaming unified `GraphIR.Plan` directly to native Arroyo SQL
(`tumble(INTERVAL ...)`, `hop(INTERVAL ..., INTERVAL ...)`, `session(INTERVAL ...)`). -/
partial def renderUnifiedArroyo (n : GraphIR.Node) : Except String String := do
  match n with
  | .graphReturn _ _ inp => renderUnifiedArroyo inp
  | .tableScan tbl _ => pure s!"SELECT * FROM {tbl}"
  | .graphFilter cond inp =>
    match inp with
    | .tableScan tbl _ => pure s!"SELECT * FROM {tbl} WHERE {renderGraphExpr false cond}"
    | _ => pure s!"SELECT * FROM ({← renderUnifiedArroyo inp}) AS _sub WHERE {renderGraphExpr false cond}"
  | .graphProject _ items _ inp =>
    let sel := String.intercalate ", " (items.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}")
    match inp with
    | .tableScan tbl _ => pure s!"SELECT {sel} FROM {tbl}"
    | .graphFilter cond (.tableScan tbl _) =>
      pure s!"SELECT {sel}\nFROM {tbl}\nWHERE {renderGraphExpr false cond}"
    | _ => pure s!"SELECT {sel} FROM ({← renderUnifiedArroyo inp}) AS _sub"
  | .streamWindowAgg inp _ spec grp aggs =>
    let (srcTbl, whereClause) ← match inp with
      | .tableScan tbl _ => pure (tbl, "")
      | .graphFilter cond (.tableScan tbl _) => pure (tbl, s!"\nWHERE {renderGraphExpr false cond}")
      | _ => pure (s!"({← renderUnifiedArroyo inp}) AS _sub", "")
    let winFn := match spec with
      | .tumble sz => s!"tumble(INTERVAL '{formatDurationMs sz}')"
      | .hop sl sz => s!"hop(INTERVAL '{formatDurationMs sl}', INTERVAL '{formatDurationMs sz}')"
      | .cumulate st sz => s!"hop(INTERVAL '{formatDurationMs st}', INTERVAL '{formatDurationMs sz}')"
      | .session gap => s!"session(INTERVAL '{formatDurationMs gap}')"
    let gkSel := grp.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}"
    let gkGb := grp.map fun it => renderGraphExpr false it.expr
    let aggSel := aggs.map (renderAggCall false)
    let sel := String.intercalate ", " ([s!"{winFn} AS window"] ++ gkSel ++ aggSel)
    let gb := String.intercalate ", " (["window"] ++ gkGb)
    pure s!"SELECT {sel}\nFROM {srcTbl}{whereClause}\nGROUP BY {gb}"
  | .graphAggregate grp aggs _ inp =>
    let (srcTbl, whereClause) ← match inp with
      | .tableScan tbl _ => pure (tbl, "")
      | .graphFilter cond (.tableScan tbl _) => pure (tbl, s!"\nWHERE {renderGraphExpr false cond}")
      | _ => pure (s!"({← renderUnifiedArroyo inp}) AS _sub", "")
    let gkSel := grp.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}"
    let aggSel := aggs.map (renderAggCall false)
    let sel := String.intercalate ", " (gkSel ++ aggSel)
    let gb := String.intercalate ", " (grp.map fun it => renderGraphExpr false it.expr)
    pure (s!"SELECT {sel}\nFROM {srcTbl}{whereClause}" ++ (if gb.isEmpty then "" else s!"\nGROUP BY {gb}"))
  | .streamJoin isLeft l r onPreds _ _ =>
    let lSql ← match l with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedArroyo l})"
    let rSql ← match r with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedArroyo r})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let onStr := if onPreds.isEmpty then "TRUE" else String.intercalate " AND " (onPreds.map (renderGraphExpr false))
    pure s!"SELECT *\nFROM {lSql} AS _l\n{jkw} {rSql} AS _r\n  ON {onStr}"
  | other => renderStreamNodeFlink other

/-- Render a streaming unified `GraphIR.Plan` directly to native Feldera (DBSP) SQL
(`TABLE(TUMBLE/HOP/SESSION(TABLE ..., DESCRIPTOR(...), INTERVAL ...))`, `ASOF JOIN`,
and `CREATE MATERIALIZED VIEW`). -/
partial def renderUnifiedFeldera (n : GraphIR.Node) : Except String String := do
  match n with
  | .graphReturn _ _ inp => renderUnifiedFeldera inp
  | .tableScan tbl _ => pure s!"SELECT * FROM {tbl}"
  | .graphFilter cond inp =>
    match inp with
    | .tableScan tbl _ => pure s!"SELECT * FROM {tbl} WHERE {renderGraphExpr false cond}"
    | _ => pure s!"SELECT * FROM ({← renderUnifiedFeldera inp}) AS _sub WHERE {renderGraphExpr false cond}"
  | .graphProject _ items _ inp =>
    let sel := String.intercalate ", " (items.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}")
    match inp with
    | .tableScan tbl _ => pure s!"SELECT {sel} FROM {tbl}"
    | .graphFilter cond (.tableScan tbl _) =>
      pure s!"SELECT {sel}\nFROM {tbl}\nWHERE {renderGraphExpr false cond}"
    | _ => pure s!"SELECT {sel} FROM ({← renderUnifiedFeldera inp}) AS _sub"
  | .streamWindowAgg inp tc spec grp aggs =>
    let (srcTbl, whereClause) ← match inp with
      | .tableScan tbl _ => pure (s!"TABLE {tbl}", "")
      | .graphFilter cond (.tableScan tbl _) => pure (s!"TABLE {tbl}", s!"\nWHERE {renderGraphExpr false cond}")
      | _ => pure (s!"TABLE({← renderUnifiedFeldera inp})", "")
    let tvf := match spec with
      | .tumble sz => s!"TABLE(TUMBLE({srcTbl}, DESCRIPTOR({tc}), INTERVAL '{formatDurationMs sz}'))"
      | .hop sl sz => s!"TABLE(HOP({srcTbl}, DESCRIPTOR({tc}), INTERVAL '{formatDurationMs sl}', INTERVAL '{formatDurationMs sz}'))"
      | .cumulate st sz => s!"TABLE(HOP({srcTbl}, DESCRIPTOR({tc}), INTERVAL '{formatDurationMs st}', INTERVAL '{formatDurationMs sz}'))"
      | .session gap => s!"TABLE(SESSION({srcTbl}, DESCRIPTOR({tc}), INTERVAL '{formatDurationMs gap}'))"
    let gkSel := grp.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}"
    let gkGb := grp.map fun it => renderGraphExpr false it.expr
    let aggSel := aggs.map (renderAggCall false)
    let sel := String.intercalate ", " (["window_start", "window_end"] ++ gkSel ++ aggSel)
    let gb := String.intercalate ", " (["window_start", "window_end"] ++ gkGb)
    pure s!"SELECT {sel}\nFROM {tvf}{whereClause}\nGROUP BY {gb}"
  | .streamTemporalJoin isLeft probe build timeCol pks bks extraOn _ _ =>
    let pSql ← match probe with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedFeldera probe})"
    let bSql ← match build with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedFeldera build})"
    let jkw := if isLeft then "LEFT ASOF JOIN" else "ASOF JOIN"
    let keyConds := (pks.zip bks).map fun (pe, bk) => s!"{renderGraphExpr false pe} = build.{bk}"
    let onStr := String.intercalate " AND " (keyConds ++ extraOn.map (renderGraphExpr false))
    pure s!"SELECT *\nFROM {pSql} AS probe\n{jkw} {bSql} AS build\n  MATCH_CONDITION (probe.{timeCol} >= build.{timeCol})\n  ON {onStr}"
  | .graphAggregate grp aggs _ inp =>
    let (srcTbl, whereClause) ← match inp with
      | .tableScan tbl _ => pure (tbl, "")
      | .graphFilter cond (.tableScan tbl _) => pure (tbl, s!"\nWHERE {renderGraphExpr false cond}")
      | _ => pure (s!"({← renderUnifiedFeldera inp}) AS _sub", "")
    let gkSel := grp.map fun it => s!"{renderGraphExpr false it.expr} AS {it.alias}"
    let aggSel := aggs.map (renderAggCall false)
    let sel := String.intercalate ", " (gkSel ++ aggSel)
    let gb := String.intercalate ", " (grp.map fun it => renderGraphExpr false it.expr)
    pure (s!"SELECT {sel}\nFROM {srcTbl}{whereClause}" ++ (if gb.isEmpty then "" else s!"\nGROUP BY {gb}"))
  | .streamJoin isLeft l r onPreds _ _ =>
    let lSql ← match l with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedFeldera l})"
    let rSql ← match r with | .tableScan t _ => pure t | _ => pure s!"({← renderUnifiedFeldera r})"
    let jkw := if isLeft then "LEFT JOIN" else "JOIN"
    let onStr := if onPreds.isEmpty then "TRUE" else String.intercalate " AND " (onPreds.map (renderGraphExpr false))
    pure s!"SELECT *\nFROM {lSql} AS _l\n{jkw} {rSql} AS _r\n  ON {onStr}"
  | other => renderStreamNodeFlink other

/-! ## 4. Lower to `Sql.Select` → Optimize (`Optimize/Pipeline.lean`) → Render Batch SQL -/

/-- Lower a unified `GraphIR.Plan` to `Sql.Select`, run `Sql.optimizeFor`, and render to
PostgreSQL, Spark Batch, DuckDB, or Trino SQL! -/
def renderUnifiedBatchSql (dialect : Sql.Dialect) (m : Mapping) (p : GraphIR.Plan)
    (choice : Sql.PlanChoice := {}) : Except String String := do
  let optSql ← lowerAndOptimizeUnified m p choice
  if dialect == .postgres then
    Sql.renderPostgres m optSql
  else
    let trackOrd := p.policy.language == .cypher
    Sql.renderPortable dialect m optSql true trackOrd

end CypherLean.Unified
