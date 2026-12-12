import CypherLean.StreamSql.IR

/-!
# Dialect SQL Renderers for Flink SQL, Spark SQL, and PostgreSQL (`CypherLean.StreamSql.Render`)

Renders `CypherLean.StreamSql.IR` scripts and queries into executable SQL for:
- **Flink SQL** (`renderFlink`, `renderFlinkQuery`)
- **Spark SQL** (`renderSpark`, `renderSparkQuery`)
- **PostgreSQL** (`renderPostgres`, `renderPostgresQuery`)
-/

namespace CypherLean.StreamSql.Render

open CypherLean.StreamSql

/-! ## Lexical Helpers -/

private def isSimpleIdent (s : String) : Bool :=
  !s.isEmpty &&
  (s.toList.head!.isAlpha || s.toList.head! == '_') &&
  s.toList.all (fun c => c.isAlphanum || c == '_')

private def quoteIdent (d : Dialect) (s : String) : String :=
  if isSimpleIdent s then s
  else if d.usesBackticks then "`" ++ (s.replace "`" "``") ++ "`"
  else "\"" ++ (s.replace "\"" "\"\"") ++ "\""

private def quoteDotted (d : Dialect) (s : String) : String :=
  String.intercalate "." ((s.splitOn ".").map (quoteIdent d))

private def renderLit : Lit → String
  | .null => "NULL"
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int n => toString n
  | .float raw => raw
  | .string s => "'" ++ (s.replace "'" "''") ++ "'"

private def unitSingular : IntervalUnit → String
  | .millisecond => "MILLISECOND"
  | .second => "SECOND"
  | .minute => "MINUTE"
  | .hour => "HOUR"
  | .day => "DAY"

private def unitPlural : IntervalUnit → String
  | .millisecond => "MILLISECONDS"
  | .second => "SECONDS"
  | .minute => "MINUTES"
  | .hour => "HOURS"
  | .day => "DAYS"

def renderDurationString (iv : IntervalLit) : String :=
  let u := if iv.amount == 1 then (unitSingular iv.unit).toLower else (unitPlural iv.unit).toLower
  let sign := if iv.negative then "-" else ""
  s!"{sign}{iv.amount} {u}"

def renderInterval (d : Dialect) (iv : IntervalLit) : String :=
  let sign := if iv.negative then "-" else ""
  match d with
  | .flink => s!"INTERVAL '{sign}{iv.amount}' {unitSingular iv.unit}"
  | .ksql =>
    let u := if iv.amount == 1 then unitSingular iv.unit else unitPlural iv.unit
    s!"{sign}{iv.amount} {u}"
  | .spark | .sparkStreaming =>
    let u := if iv.amount == 1 then unitSingular iv.unit else unitPlural iv.unit
    s!"INTERVAL {sign}{iv.amount} {u}"
  | _ => s!"INTERVAL '{renderDurationString iv}'"

partial def renderSqlType (d : Dialect) : SqlType → String
  | .boolean => match d with | .bigquery => "BOOL" | _ => "BOOLEAN"
  | .tinyint => match d with | .postgres => "SMALLINT" | .bigquery => "INT64" | _ => "TINYINT"
  | .smallint => match d with | .bigquery => "INT64" | _ => "SMALLINT"
  | .int => match d with | .postgres => "INTEGER" | .bigquery => "INT64" | _ => "INT"
  | .bigint => match d with | .bigquery => "INT64" | _ => "BIGINT"
  | .float => match d with | .postgres => "REAL" | .bigquery => "FLOAT64" | _ => "FLOAT"
  | .double => match d with | .postgres => "DOUBLE PRECISION" | .bigquery => "FLOAT64" | _ => "DOUBLE"
  | .decimal p s =>
    match d with
    | .postgres | .bigquery => s!"NUMERIC({p}, {s})"
    | _ => s!"DECIMAL({p}, {s})"
  | .string => match d with | .postgres => "TEXT" | .snowflake | .polars => "VARCHAR" | _ => "STRING"
  | .varchar none => match d with | .postgres => "TEXT" | .snowflake | .polars => "VARCHAR" | _ => "STRING"
  | .varchar (some n) => match d with | .bigquery => "STRING" | _ => s!"VARCHAR({n})"
  | .bytes =>
    match d with
    | .flink | .ksql => "BYTES"
    | .spark | .sparkStreaming => "BINARY"
    | _ => "BYTEA"
  | .date => "DATE"
  | .time p? =>
    match d, p? with
    | .flink, some p => s!"TIME({p})"
    | _, _ => "TIME"
  | .timestamp p? ltz =>
    match d with
    | .flink =>
      let base := if ltz then "TIMESTAMP_LTZ" else "TIMESTAMP"
      match p? with | some p => s!"{base}({p})" | none => base
    | .spark | .sparkStreaming => "TIMESTAMP"
    | _ => if ltz then "TIMESTAMPTZ" else "TIMESTAMP"
  | .array elem =>
    match d with
    | .postgres => s!"{renderSqlType d elem}[]"
    | _ => s!"ARRAY<{renderSqlType d elem}>"
  | .map k v =>
    match d with
    | .postgres => "JSONB"
    | _ => s!"MAP<{renderSqlType d k}, {renderSqlType d v}>"
  | .structType fields =>
    match d with
    | .flink =>
      let fs := String.intercalate ", " (fields.map fun (n, t) => s!"{quoteIdent d n} {renderSqlType d t}")
      s!"ROW<{fs}>"
    | .spark | .sparkStreaming =>
      let fs := String.intercalate ", " (fields.map fun (n, t) => s!"{quoteIdent d n}: {renderSqlType d t}")
      s!"STRUCT<{fs}>"
    | .ksql =>
      let fs := String.intercalate ", " (fields.map fun (n, t) => s!"{quoteIdent d n} {renderSqlType d t}")
      s!"STRUCT<{fs}>"
    | _ => "JSONB"
  | .raw name => name

private def renderHints (hints : List QueryHint) : String :=
  if hints.isEmpty then ""
  else
    let body := String.intercalate ", " (hints.map fun h =>
      if h.args.isEmpty then h.name
      else s!"{h.name}({String.intercalate ", " h.args})")
    s!"/*+ {body} */ "

private def renderFrameBound : FrameBound → String
  | .unboundedPreceding => "UNBOUNDED PRECEDING"
  | .preceding e => s!"{e} PRECEDING"
  | .currentRow => "CURRENT ROW"
  | .following e => s!"{e} FOLLOWING"
  | .unboundedFollowing => "UNBOUNDED FOLLOWING"

private def renderWindowFrame (f : WindowFrame) : String :=
  let u := match f.unit with | .rows => "ROWS" | .range => "RANGE"
  match f.endBound? with
  | some eb => s!"{u} BETWEEN {renderFrameBound f.startBound} AND {renderFrameBound eb}"
  | none => s!"{u} {renderFrameBound f.startBound}"

private def renderJoinKw : JoinKind → String
  | .inner => "INNER JOIN"
  | .left => "LEFT JOIN"
  | .right => "RIGHT JOIN"
  | .full => "FULL OUTER JOIN"
  | .cross => "CROSS JOIN"
  | .leftSemi => "LEFT SEMI JOIN"
  | .leftAnti => "LEFT ANTI JOIN"

private def renderSetOp : SetOp → String
  | .union => "UNION"
  | .unionAll => "UNION ALL"
  | .intersect => "INTERSECT"
  | .intersectAll => "INTERSECT ALL"
  | .except => "EXCEPT"
  | .exceptAll => "EXCEPT ALL"

private def renderLegacyWinFn : LegacyWinFn → String
  | .tumbleStart => "TUMBLE_START"
  | .tumbleEnd => "TUMBLE_END"
  | .tumbleRowtime => "TUMBLE_ROWTIME"
  | .tumbleProctime => "TUMBLE_PROCTIME"
  | .hopStart => "HOP_START"
  | .hopEnd => "HOP_END"
  | .hopRowtime => "HOP_ROWTIME"
  | .hopProctime => "HOP_PROCTIME"
  | .cumulateStart => "CUMULATE_START"
  | .cumulateEnd => "CUMULATE_END"
  | .sessionStart => "SESSION_START"
  | .sessionEnd => "SESSION_END"
  | .sessionRowtime => "SESSION_ROWTIME"

private partial def renderPatternTerm : PatternTerm → String
  | .var v => v
  | .quant inner q =>
    match inner with
    | .var v => v ++ q
    | _ => s!"({renderPatternTerm inner}){q}"
  | .seq ts => String.intercalate " " (ts.map renderPatternTerm)
  | .alt l r => s!"({renderPatternTerm l} | {renderPatternTerm r})"

/-! ## Expression, Relation, and Query Renderers -/

mutual

partial def renderExpr (d : Dialect) : Expr → String
  | .col none name => quoteIdent d name
  | .col (some tbl) name => s!"{quoteIdent d tbl}.{quoteIdent d name}"
  | .star none => "*"
  | .star (some tbl) => s!"{quoteIdent d tbl}.*"
  | .lit v => renderLit v
  | .interval iv => renderInterval d iv
  | .rawInterval txt => s!"INTERVAL {txt}"
  | .cast e ty isTry =>
    let kw := if isTry && d != .postgres then "TRY_CAST" else "CAST"
    s!"{kw}({renderExpr d e} AS {renderSqlType d ty})"
  | .binOp op a b =>
    let sa := renderExpr d a
    let sb := renderExpr d b
    if op == "AND" || op == "OR" then s!"({sa} {op} {sb})"
    else s!"{sa} {op} {sb}"
  | .unOp op a =>
    if op == "NOT" then s!"NOT ({renderExpr d a})"
    else s!"{op}{renderExpr d a}"
  | .isNull a neg =>
    s!"{renderExpr d a} IS {if neg then "NOT " else ""}NULL"
  | .isBool a val neg =>
    s!"{renderExpr d a} IS {if neg then "NOT " else ""}{if val then "TRUE" else "FALSE"}"
  | .isDistinctFrom a b neg =>
    s!"{renderExpr d a} IS {if neg then "NOT " else ""}DISTINCT FROM {renderExpr d b}"
  | .inList a neg xs =>
    let list := String.intercalate ", " (xs.map (renderExpr d))
    s!"{renderExpr d a} {if neg then "NOT " else ""}IN ({list})"
  | .inSubquery a neg q =>
    s!"{renderExpr d a} {if neg then "NOT " else ""}IN ({renderQuery d q})"
  | .between a lo hi neg =>
    s!"{renderExpr d a} {if neg then "NOT " else ""}BETWEEN {renderExpr d lo} AND {renderExpr d hi}"
  | .like a pat icase neg isRegex =>
    if isRegex && d == .flink then
      let call := s!"REGEXP({renderExpr d a}, {renderExpr d pat})"
      if neg then s!"NOT ({call})" else call
    else if isRegex && d == .postgres then
      s!"{renderExpr d a} {if neg then "!~" else "~"} {renderExpr d pat}"
    else
      let kw := if isRegex then "RLIKE" else if icase then "ILIKE" else "LIKE"
      s!"{renderExpr d a} {if neg then "NOT " else ""}{kw} {renderExpr d pat}"
  | .caseWhen scrut? arms els? =>
    let sStr := match scrut? with | some s => s!" {renderExpr d s}" | none => ""
    let aStr := String.intercalate " " (arms.map fun (c, r) => s!"WHEN {renderExpr d c} THEN {renderExpr d r}")
    let eStr := match els? with | some e => s!" ELSE {renderExpr d e}" | none => ""
    s!"CASE{sStr} {aStr}{eStr} END"
  | .exists q neg =>
    s!"{if neg then "NOT " else ""}EXISTS ({renderQuery d q})"
  | .subquery q => s!"({renderQuery d q})"
  | .arrayLit xs =>
    let body := String.intercalate ", " (xs.map (renderExpr d))
    match d with
    | .spark | .sparkStreaming => s!"ARRAY({body})"
    | _ => s!"ARRAY[{body}]"
  | .mapLit entries =>
    let body := String.intercalate ", " (entries.map (renderExpr d))
    match d with
    | .flink => s!"MAP[{body}]"
    | .spark | .sparkStreaming => s!"map({body})"
    | _ => s!"jsonb_build_object({body})"
  | .tuple xs =>
    s!"({String.intercalate ", " (xs.map (renderExpr d))})"
  | .subscript base idx => s!"{renderExpr d base}[{renderExpr d idx}]"
  | .fieldAccess base f => s!"{renderExpr d base}.{quoteIdent d f}"
  | .proctime =>
    match d with
    | .flink => "PROCTIME()"
    | .spark | .sparkStreaming => "current_timestamp()"
    | _ => "CURRENT_TIMESTAMP"
  | .currentWatermark col => s!"CURRENT_WATERMARK({renderExpr d col})"
  | .legacyWin kind ts params =>
    let args := renderExpr d ts :: params.map (renderExpr d)
    s!"{renderLegacyWinFn kind}({String.intercalate ", " args})"
  | .sparkWindow ts size slide? =>
    let sz := s!"'{renderDurationString size}'"
    match slide? with
    | some sl => s!"window({renderExpr d ts}, {sz}, '{renderDurationString sl}')"
    | none => s!"window({renderExpr d ts}, {sz})"
  | .sparkSessionWindow ts gap =>
    s!"session_window({renderExpr d ts}, '{renderDurationString gap}')"
  | .groupWindow kind ts =>
    let sTs := renderExpr d ts
    match kind with
    | .tumble sz => s!"TUMBLE({sTs}, {renderInterval d sz})"
    | .hop sl sz => s!"HOP({sTs}, {renderInterval d sl}, {renderInterval d sz})"
    | .cumulate st mx => s!"CUMULATE({sTs}, {renderInterval d st}, {renderInterval d mx})"
    | .session g => s!"SESSION({sTs}, {renderInterval d g})"
  | .countStar filt? over? =>
    let fStr := match filt? with | some f => s!" FILTER (WHERE {renderExpr d f})" | none => ""
    let oStr := match over? with | some ov => s!" OVER {renderWindowOver d ov}" | none => ""
    s!"COUNT(*){fStr}{oStr}"
  | .fn name dist args filt? ordBy over? =>
    let u := name.toUpper
    if u == "EXTRACT" && args.length == 2 then
      let field := match args[0]! with | .lit (.string s) => s | e => renderExpr d e
      s!"EXTRACT({field} FROM {renderExpr d args[1]!})"
    else if (u == "FLOOR" || u == "CEIL" || u == "CEILING") && args.length == 2 then
      match args[1]! with
      | .lit (.string unit) =>
        match d with
        | .flink => s!"{u}({renderExpr d args[0]!} TO {unit})"
        | _ => s!"date_trunc('{unit.toLower}', {renderExpr d args[0]!})"
      | _ => s!"{name}({String.intercalate ", " (args.map (renderExpr d))})"
    else if (u == "CURRENT_TIMESTAMP" || u == "CURRENT_DATE") && args.isEmpty then
      match d with
      | .spark | .sparkStreaming => s!"{name.toLower}()"
      | _ => u
    else
      let dStr := if dist then "DISTINCT " else ""
      let aStr := String.intercalate ", " (args.map (renderExpr d))
      let ordStr := if ordBy.isEmpty then ""
        else " ORDER BY " ++ String.intercalate ", " (ordBy.map (renderOrderItem d))
      let fStr := match filt? with | some f => s!" FILTER (WHERE {renderExpr d f})" | none => ""
      let oStr := match over? with | some ov => s!" OVER {renderWindowOver d ov}" | none => ""
      s!"{name}({dStr}{aStr}{ordStr}){fStr}{oStr}"
  | .raw sql => sql

partial def renderOrderItem (d : Dialect) (o : OrderItem) : String :=
  let dir := match o.dir with | .asc => "ASC" | .desc => "DESC"
  let nulls := match o.nulls with
    | .default => ""
    | .first => " NULLS FIRST"
    | .last => " NULLS LAST"
  s!"{renderExpr d o.expr} {dir}{nulls}"

partial def renderWindowOver (d : Dialect) (ov : WindowOver) : String :=
  if ov.partitionBy.isEmpty && ov.orderBy.isEmpty && ov.frame?.isNone then
    match ov.windowName? with
    | some n => quoteIdent d n
    | none => "()"
  else
    let parts : List String :=
      (match ov.windowName? with | some n => [quoteIdent d n] | none => []) ++
      (if ov.partitionBy.isEmpty then []
       else ["PARTITION BY " ++ String.intercalate ", " (ov.partitionBy.map (renderExpr d))]) ++
      (if ov.orderBy.isEmpty then []
       else ["ORDER BY " ++ String.intercalate ", " (ov.orderBy.map (renderOrderItem d))]) ++
      (match ov.frame? with | some f => [renderWindowFrame f] | none => [])
    "(" ++ String.intercalate " " parts ++ ")"

partial def renderMatchRecognize (d : Dialect) (input : Relation) (spec : MatchRecognizeSpec)
    (alias? : Option String) : String :=
  let pStr := if spec.partitionBy.isEmpty then ""
    else s!"\n  PARTITION BY {String.intercalate ", " (spec.partitionBy.map (renderExpr d))}"
  let oStr := if spec.orderBy.isEmpty then ""
    else s!"\n  ORDER BY {String.intercalate ", " (spec.orderBy.map (renderOrderItem d))}"
  let mStr := if spec.measures.isEmpty then ""
    else "\n  MEASURES " ++ String.intercalate ", " (spec.measures.map fun (e, a) => s!"{renderExpr d e} AS {quoteIdent d a}")
  let rStr := match spec.rowsPerMatch with
    | .oneRow => "\n  ONE ROW PER MATCH"
    | .allRows => "\n  ALL ROWS PER MATCH"
  let skStr := match spec.afterMatchSkip with
    | .pastLastRow => "\n  AFTER MATCH SKIP PAST LAST ROW"
    | .toNextRow => "\n  AFTER MATCH SKIP TO NEXT ROW"
    | .toFirst v => s!"\n  AFTER MATCH SKIP TO FIRST {v}"
    | .toLast v => s!"\n  AFTER MATCH SKIP TO LAST {v}"
  let patStr := s!"\n  PATTERN ({renderPatternTerm spec.pattern})"
  let wStr := match spec.within? with
    | some iv => s!"\n  WITHIN {renderInterval d iv}"
    | none => ""
  let dStr := if spec.defines.isEmpty then ""
    else "\n  DEFINE " ++ String.intercalate ", " (spec.defines.map fun (v, e) => s!"{v} AS {renderExpr d e}")
  let aStr := match alias? with | some a => s!" AS {quoteIdent d a}" | none => ""
  s!"{renderRelation d input}\nMATCH_RECOGNIZE ({pStr}{oStr}{mStr}{rStr}{skStr}{patStr}{wStr}{dStr}\n){aStr}"

partial def renderRelation (d : Dialect) : Relation → String
  | .table name alias? hints =>
    let hStr := renderHints hints
    let aStr := match alias? with | some a => s!" AS {quoteIdent d a}" | none => ""
    s!"{quoteDotted d name}{if hStr.isEmpty then "" else " " ++ hStr.trim}{aStr}"
  | .derived lateral q alias? colAliases =>
    let lat := if lateral then "LATERAL " else ""
    let aStr := match alias? with | some a => s!" AS {quoteIdent d a}" | none => ""
    let caStr := if colAliases.isEmpty then ""
      else s!" ({String.intercalate ", " (colAliases.map (quoteIdent d))})"
    s!"{lat}({renderQuery d q}){aStr}{caStr}"
  | .join kind left right on? usingCols =>
    -- Spark `LATERAL VIEW [OUTER] explode(...)` syntax
    match d.isSpark, right with
    | true, .tableFunc true outer fnName args _ alias? colAliases =>
      let outerKw := if outer || kind == .left then "OUTER " else ""
      let aStr := match alias? with | some a => s!" {quoteIdent d a}" | none => ""
      let caStr := if colAliases.isEmpty then " AS __val"
        else " AS " ++ String.intercalate ", " (colAliases.map (quoteIdent d))
      let aArgs := String.intercalate ", " (args.map (renderExpr d))
      s!"{renderRelation d left}\nLATERAL VIEW {outerKw}{fnName}({aArgs}){aStr}{caStr}"
    | _, _ =>
      let lStr := renderRelation d left
      let rStr := renderRelation d right
      let onStr := match on? with
        | some cond => s!" ON {renderExpr d cond}"
        | none =>
          if !usingCols.isEmpty then
            s!" USING ({String.intercalate ", " (usingCols.map (quoteIdent d))})"
          else ""
      s!"{lStr}\n{renderJoinKw kind} {rStr}{onStr}"
  | .temporalJoin kind probe buildTable buildAlias? asOfExpr on? =>
    let pStr := renderRelation d probe
    let aStr := match buildAlias? with | some a => s!" AS {quoteIdent d a}" | none => ""
    let onStr := match on? with | some cond => s!" ON {renderExpr d cond}" | none => ""
    s!"{pStr}\n{renderJoinKw kind} {quoteDotted d buildTable} FOR SYSTEM_TIME AS OF {renderExpr d asOfExpr}{aStr}{onStr}"
  | .windowTvf kind input timeCol partCols alias? =>
    let tblArg := match input with
      | .table n _ _ => s!"TABLE {quoteDotted d n}"
      | .derived _ q _ _ => s!"TABLE ({renderQuery d q})"
      | other => s!"TABLE ({renderRelation d other})"
    let descArg := s!"DESCRIPTOR({quoteIdent d timeCol})"
    let partArg := if partCols.isEmpty then ""
      else s!", PARTITION BY ({String.intercalate ", " (partCols.map (quoteIdent d))})"
    let inner := match kind with
      | .tumble sz => s!"TUMBLE({tblArg}, {descArg}, {renderInterval d sz})"
      | .hop sl sz => s!"HOP({tblArg}, {descArg}, {renderInterval d sl}, {renderInterval d sz})"
      | .cumulate st mx => s!"CUMULATE({tblArg}, {descArg}, {renderInterval d st}, {renderInterval d mx})"
      | .session g => s!"SESSION({tblArg}{partArg}, {descArg}, {renderInterval d g})"
    let aStr := match alias? with | some a => s!" AS {quoteIdent d a}" | none => ""
    s!"TABLE({inner}){aStr}"
  | .matchRecognize input spec alias? =>
    renderMatchRecognize d input spec alias?
  | .tableFunc lateral _ name args withOrd alias? colAliases =>
    let lat := if lateral && d != .flink then "LATERAL " else ""
    let aArgs := String.intercalate ", " (args.map (renderExpr d))
    let ord := if withOrd then " WITH ORDINALITY" else ""
    let aStr := match alias? with | some a => s!" AS {quoteIdent d a}" | none => ""
    let caStr := if colAliases.isEmpty then ""
      else s!"({String.intercalate ", " (colAliases.map (quoteIdent d))})"
    s!"{lat}{name}({aArgs}){ord}{aStr}{caStr}"

partial def renderQuery (d : Dialect) : Query → String
  | .select ctes rec hints dist distOn items froms where? groupBy having? qualify? windows ord lim off =>
    let cteStr := if ctes.isEmpty then ""
      else
        let recKw := if rec then "RECURSIVE " else ""
        let defs := String.intercalate ",\n" (ctes.map fun c =>
          let cols := if c.colNames.isEmpty then ""
            else s!" ({String.intercalate ", " (c.colNames.map (quoteIdent d))})"
          s!"{quoteIdent d c.name}{cols} AS (\n  {renderQuery d c.query}\n)")
        s!"WITH {recKw}{defs}\n"
    let hStr := renderHints hints
    let dStr := if dist then
        if !distOn.isEmpty then
          s!"DISTINCT ON ({String.intercalate ", " (distOn.map (renderExpr d))}) "
        else "DISTINCT "
      else ""
    let itemStr := String.intercalate ", " (items.map fun (e, a?) =>
      match a? with
      | some a => s!"{renderExpr d e} AS {quoteIdent d a}"
      | none => renderExpr d e)
    let fromStr := if froms.isEmpty then ""
      else "\nFROM " ++ String.intercalate ", " (froms.map (renderRelation d))
    let isSingleBaseTable := match froms with
      | [.table ..] => true
      | _ => false
    let rec flattenAndExpr : Expr → List Expr
      | .binOp op a b => if op.toUpper == "AND" then flattenAndExpr a ++ flattenAndExpr b else [.binOp op a b]
      | e => [e]
    let rec exprHasSubquery : Expr → Bool
      | .subquery _ | .exists _ _ | .inSubquery _ _ _ => true
      | .unOp _ a | .isNull a _ | .isBool a _ _ | .cast a _ _ | .fieldAccess a _ => exprHasSubquery a
      | .binOp _ a b | .isDistinctFrom a b _ | .like a b _ _ _ | .subscript a b =>
        exprHasSubquery a || exprHasSubquery b
      | .between e lo hi _ => exprHasSubquery e || exprHasSubquery lo || exprHasSubquery hi
      | .inList e _ xs => exprHasSubquery e || xs.any exprHasSubquery
      | .fn _ _ args _ _ _ => args.any exprHasSubquery
      | .arrayLit xs | .mapLit xs | .tuple xs => xs.any exprHasSubquery
      | .caseWhen base arms els? =>
        (base.map exprHasSubquery |>.getD false) ||
        arms.any (fun (c, v) => exprHasSubquery c || exprHasSubquery v) ||
        (els?.map exprHasSubquery |>.getD false)
      | _ => false
    let prewherePrio : Expr → Nat
      | .binOp "=" _ _ | .isNull _ _ | .inList _ _ _ => 0
      | .binOp "<" _ _ | .binOp "<=" _ _ | .binOp ">" _ _ | .binOp ">=" _ _ | .between .. => 1
      | .like .. => 2
      | _ => 3
    let whereStr := match where? with
      | none => ""
      | some w =>
        if d == Dialect.clickhouse && isSingleBaseTable then
          let cs := flattenAndExpr w
          let isWideStringScan : Expr → Bool
            | .like .. => true
            | _ => false
          let (pw, rw) := cs.partition (fun e => !exprHasSubquery e && !isWideStringScan e)
          let pwSorted := pw.mergeSort (fun a b => prewherePrio a ≤ prewherePrio b)
          let pwStr := if pwSorted.isEmpty then ""
            else "\nPREWHERE " ++ String.intercalate " AND " (pwSorted.map (renderExpr d))
          let rwStr := if rw.isEmpty then ""
            else "\nWHERE " ++ String.intercalate " AND " (rw.map (renderExpr d))
          pwStr ++ rwStr
        else s!"\nWHERE {renderExpr d w}"
    let gbStr := if groupBy.isEmpty then ""
      else "\nGROUP BY " ++ String.intercalate ", " (groupBy.map (renderExpr d))
    let hvStr := match having? with | some h => s!"\nHAVING {renderExpr d h}" | none => ""
    let winStr := if windows.isEmpty then ""
      else "\nWINDOW " ++ String.intercalate ", " (windows.map fun w => s!"{quoteIdent d w.name} AS {renderWindowOver d w.spec}")
    let qualStr := match qualify? with | some q => s!"\nQUALIFY {renderExpr d q}" | none => ""
    let ordStr := if ord.isEmpty then ""
      else "\nORDER BY " ++ String.intercalate ", " (ord.map (renderOrderItem d))
    let limStr := match lim with | some l => s!"\nLIMIT {renderExpr d l}" | none => ""
    let offStr := match off with | some o => s!"\nOFFSET {renderExpr d o}" | none => ""
    s!"{cteStr}SELECT {hStr}{dStr}{itemStr}{fromStr}{whereStr}{gbStr}{hvStr}{winStr}{qualStr}{ordStr}{limStr}{offStr}"
  | .setOp op l r ord lim off =>
    let ordStr := if ord.isEmpty then ""
      else "\nORDER BY " ++ String.intercalate ", " (ord.map (renderOrderItem d))
    let limStr := match lim with | some l => s!"\nLIMIT {renderExpr d l}" | none => ""
    let offStr := match off with | some o => s!"\nOFFSET {renderExpr d o}" | none => ""
    s!"{renderQuery d l}\n{renderSetOp op}\n{renderQuery d r}{ordStr}{limStr}{offStr}"
  | .values rows =>
    let rStr := String.intercalate ", " (rows.map fun r =>
      s!"({String.intercalate ", " (r.map (renderExpr d))})")
    s!"VALUES {rStr}"

end

/-! ## DDL & Multi-Statement Script Renderers -/

private def renderColumnDef (d : Dialect) : ColumnDef → String
  | .physical name ty notNull =>
    s!"{quoteIdent d name} {renderSqlType d ty}{if notNull then " NOT NULL" else ""}"
  | .computed name expr =>
    match d with
    | .postgres => s!"{quoteIdent d name} GENERATED ALWAYS AS ({renderExpr d expr}) STORED"
    | _ => s!"{quoteIdent d name} AS {renderExpr d expr}"
  | .metadata name ty fromKey? isVirtual =>
    let fk := match fromKey? with | some k => s!" FROM '{k}'" | none => ""
    let virt := if isVirtual then " VIRTUAL" else ""
    s!"{quoteIdent d name} {renderSqlType d ty} METADATA{fk}{virt}"

private def renderCreateTable (d : Dialect) (ct : CreateTableStmt) : String :=
  let orRep := if ct.orReplace && d.isSpark then "OR REPLACE " else ""
  let temp := if ct.temporary then "TEMPORARY " else ""
  let ine := if ct.ifNotExists then "IF NOT EXISTS " else ""
  let colLines := ct.columns.map (renderColumnDef d)
  let wmLine := match ct.watermark?, d with
    | some wm, .flink => [s!"WATERMARK FOR {quoteIdent d wm.column} AS {renderExpr d wm.expr}"]
    | some wm, .sparkStreaming =>
      let delayStr := match wm.expr with
        | .binOp "-" _ iv => renderExpr d iv
        | other => renderExpr d other
      [s!"WATERMARK {quoteIdent d wm.column} DELAY OF {delayStr}"]
    | _, _ => []
  let pkLine := if ct.primaryKey.isEmpty then []
    else
      let cols := String.intercalate ", " (ct.primaryKey.map (quoteIdent d))
      let ne := if ct.pkNotEnforced && d == .flink then " NOT ENFORCED" else ""
      [s!"PRIMARY KEY ({cols}){ne}"]
  let allLines := colLines ++ wmLine ++ pkLine
  let body := if allLines.isEmpty then ""
    else " (\n  " ++ String.intercalate ",\n  " allLines ++ "\n)"
  let usingStr := match ct.usingFormat?, d.isSpark with
    | some fmt, true => s!"\nUSING {fmt}"
    | _, _ => ""
  let partStr := if ct.partitionBy.isEmpty then ""
    else s!"\nPARTITIONED BY ({String.intercalate ", " (ct.partitionBy.map (quoteIdent d))})"
  let withStr := if ct.withOptions.isEmpty then
      if d == .ksql then s!"\nWITH (KAFKA_TOPIC = '{ct.name}', VALUE_FORMAT = 'JSON')" else ""
    else if d == .sparkStreaming then
      let kvs := String.intercalate ", " (ct.withOptions.map fun (k, v) => s!"'{k}' = '{v}'")
      s!"\nOPTIONS ({kvs})"
    else if d == .ksql then
      let kvs := String.intercalate ", " (ct.withOptions.map fun (k, v) => s!"{k.toUpper} = '{v}'")
      s!"\nWITH ({kvs})"
    else
      let kvs := String.intercalate ",\n  " (ct.withOptions.map fun (k, v) => s!"'{k}' = '{v}'")
      s!"\nWITH (\n  {kvs}\n)"
  let tblPropsStr := if ct.tblProperties.isEmpty || !d.isSpark then ""
    else
      let kvs := String.intercalate ", " (ct.tblProperties.map fun (k, v) => s!"'{k}' = '{v}'")
      s!"\nTBLPROPERTIES ({kvs})"
  let asStr := match ct.asQuery? with
    | some q => s!"\nAS\n{renderQuery d q}"
    | none => ""
  let objKw := if d == .ksql && ct.primaryKey.isEmpty then "STREAM" else "TABLE"
  s!"CREATE {orRep}{temp}{objKw} {ine}{quoteDotted d ct.name}{body}{usingStr}{partStr}{withStr}{tblPropsStr}{asStr}"

private def renderCreateView (d : Dialect) (cv : CreateViewStmt) : String :=
  let orRep := if cv.orReplace && d != .flink then "OR REPLACE " else ""
  let temp := if cv.temporary then "TEMPORARY " else ""
  let ine := if cv.ifNotExists then "IF NOT EXISTS " else ""
  let cols := if cv.colNames.isEmpty then ""
    else s!" ({String.intercalate ", " (cv.colNames.map (quoteIdent d))})"
  s!"CREATE {orRep}{temp}VIEW {ine}{quoteDotted d cv.name}{cols} AS\n{renderQuery d cv.query}"

private def renderInsert (d : Dialect) (ins : InsertStmt) : String :=
  let mode := if ins.overwrite && d != .postgres then "INSERT OVERWRITE" else "INSERT INTO"
  let partStr := if ins.partitionSpec.isEmpty || d == .postgres then ""
    else
      let ps := String.intercalate ", " (ins.partitionSpec.map fun (k, v?) =>
        match v? with
        | some v => s!"{quoteIdent d k} = {renderExpr d v}"
        | none => quoteIdent d k)
      s!" PARTITION ({ps})"
  let cols := if ins.targetCols.isEmpty then ""
    else s!" ({String.intercalate ", " (ins.targetCols.map (quoteIdent d))})"
  let conflictStr := match ins.onConflict?, d with
    | some act, .flink => s!"\nON CONFLICT DO {act}"
    | _, _ => ""
  s!"{mode} {quoteDotted d ins.target}{partStr}{cols}\n{renderQuery d ins.query}{conflictStr}"

def renderStmt (d : Dialect) : Stmt → String
  | .createTable ct => renderCreateTable d ct
  | .createView cv => renderCreateView d cv
  | .insertInto ins => renderInsert d ins
  | .updateStmt u =>
    let sets := String.intercalate ", " (u.assignments.map fun (c, e) => s!"{quoteIdent d c} = {renderExpr d e}")
    let fromSql := match u.fromRel? with | some r => s!"\nFROM {renderRelation d r}" | none => ""
    let whereSql := match u.where? with | some w => s!"\nWHERE {renderExpr d w}" | none => ""
    s!"UPDATE {quoteDotted d u.table}\nSET {sets}{fromSql}{whereSql}"
  | .deleteStmt del =>
    let usingSql := match del.usingRel? with | some r => s!"\nUSING {renderRelation d r}" | none => ""
    let whereSql := match del.where? with | some w => s!"\nWHERE {renderExpr d w}" | none => ""
    s!"DELETE FROM {quoteDotted d del.table}{usingSql}{whereSql}"
  | .setOption k v =>
    match d with
    | .flink => s!"SET '{k}' = '{v}'"
    | _ => s!"SET {k} = {v}"
  | .query q => renderQuery d q
  | .comment txt => s!"-- {txt}"

/-- Render a multi-statement `Script` for the target dialect. -/
def renderScript (d : Dialect) (script : Script) : String :=
  let rendered := script.map fun st =>
    match st with
    | .comment txt => s!"-- {txt}"
    | other => renderStmt d other ++ ";"
  String.intercalate "\n\n" rendered

def renderFlink (script : Script) : String := renderScript .flink script
def renderSpark (script : Script) : String := renderScript .spark script
def renderKsql (script : Script) : String := renderScript .ksql script
def renderPostgres (script : Script) : String := renderScript .postgres script

def renderFlinkQuery (q : Query) : String := renderQuery .flink q
def renderSparkQuery (q : Query) : String := renderQuery .spark q
def renderPostgresQuery (q : Query) : String := renderQuery .postgres q

end CypherLean.StreamSql.Render
