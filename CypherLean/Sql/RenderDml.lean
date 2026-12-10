import CypherLean.Sql.Dml
import CypherLean.Render
import CypherLean.Sql.Portable

/-!
# Multi-dialect SQL DML rendering

Renders `Sql.Dml` and `Sql.Statement` to PostgreSQL (`renderPostgresStatement`) and
all portable dialects in `Sql.Dialect` (`renderPortableStatement`):
PostgreSQL, DuckDB, Trino, Spark, ClickHouse, MySQL, and SQLite.

Embedded `Sql.Query` sources inside `INSERT ... SELECT`, `UPDATE ... FROM`, and
`DELETE ... USING` are rendered through the existing `renderPostgres` / `renderPortable`
renderers, so any optimization applied by `Optimize/Pipeline.lean` flows directly into
the emitted SQL text.
-/

namespace CypherLean.Sql

open GraphIR

namespace RenderDml

private def usesBackticks : Dialect → Bool
  | .mysql | .spark | .clickhouse | .bigquery => true
  | .postgres | .duckdb | .trino | .sqlite | .snowflake | .polars => false

private def qIdent (d : Dialect) (s : String) : String :=
  if usesBackticks d then
    "`" ++ s.replace "`" "``" ++ "`"
  else
    "\"" ++ s.replace "\"" "\"\"" ++ "\""

private def qTable (d : Dialect) (s : String) : String :=
  String.intercalate "." ((s.splitOn ".").map (qIdent d))

private def qStr (d : Dialect) (s : String) : String :=
  let esc := s.replace "'" "''"
  if d == .postgres && s.contains '\\' then
    "E'" ++ esc.replace "\\" "\\\\" ++ "'"
  else
    "'" ++ esc ++ "'"

private def cmpTok : CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

private def arithTok : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "^"

private def renderLit (d : Dialect) : Lit → String
  | .null => "NULL"
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int n => toString n
  | .float bits => toString (Float.ofBits bits.toUInt64)
  | .string s => qStr d s

/-- Render a scalar DML expression. Level 0 pos 0 refers to `targetRef`;
level 0 pos 1 refers to `srcRef` (when present, e.g. in `UPDATE ... FROM`). -/
partial def renderExpr (d : Dialect) (targetRef : String) (srcRef : Option String) :
    Expr → Except String String
  | .lit v => pure (renderLit d v)
  | .col 0 0 c => pure s!"{targetRef}.{qIdent d c}"
  | .col 0 1 c =>
    match srcRef with
    | some sr => pure s!"{sr}.{qIdent d c}"
    | none => throw s!"DML expression references source column {c} without a FROM/USING source"
  | .col lvl pos c => throw s!"unsupported column reference ({lvl}, {pos}, {c}) in DML expression"
  | .cmp op a b => do
    pure s!"({← renderExpr d targetRef srcRef a} {cmpTok op} {← renderExpr d targetRef srcRef b})"
  | .arith op a b => do
    pure s!"({← renderExpr d targetRef srcRef a} {arithTok op} {← renderExpr d targetRef srcRef b})"
  | .and a b => do
    pure s!"({← renderExpr d targetRef srcRef a} AND {← renderExpr d targetRef srcRef b})"
  | .or a b => do
    pure s!"({← renderExpr d targetRef srcRef a} OR {← renderExpr d targetRef srcRef b})"
  | .not a => do pure s!"(NOT {← renderExpr d targetRef srcRef a})"
  | .isNull a => do pure s!"({← renderExpr d targetRef srcRef a} IS NULL)"
  | .isNotNull a => do pure s!"({← renderExpr d targetRef srcRef a} IS NOT NULL)"
  | .abs a => do pure s!"ABS({← renderExpr d targetRef srcRef a})"
  | .caseWhen arms otherwise => do
    let renderedArms ← arms.mapM fun (c, v) => do
      pure s!"WHEN {← renderExpr d targetRef srcRef c} THEN {← renderExpr d targetRef srcRef v}"
    let elseSql ← renderExpr d targetRef srcRef otherwise
    pure s!"(CASE {String.intercalate " " renderedArms} ELSE {elseSql} END)"
  | .fn name args => do
    let rendered ← args.mapM (renderExpr d targetRef srcRef)
    pure s!"{name}({String.intercalate ", " rendered})"
  | _ => throw "unsupported expression in SQL DML"

private def renderJoinCond (d : Dialect) (targetRef srcRef : String)
    (joinCols : List (String × String)) : Except String String := do
  if joinCols.isEmpty then throw "DML join requires at least one key column"
  let preds := joinCols.map fun (tc, sc) =>
    s!"{targetRef}.{qIdent d tc} = {srcRef}.{qIdent d sc}"
  pure (String.intercalate " AND " preds)

/-- Render a single `Dml` statement for dialect `d`, using `renderQuery` for embedded queries. -/
def renderDmlWith (d : Dialect) (renderQuery : Query → Except String String) (stmt : Dml) :
    Except String String := do
  match stmt with
  | .insertValues tbl cols rows =>
    if cols.isEmpty then throw "INSERT requires at least one column"
    if rows.isEmpty then throw "INSERT VALUES requires at least one row"
    let colSql := String.intercalate ", " (cols.map (qIdent d))
    let rowSqls ← rows.mapM fun exprs => do
      let vals ← exprs.mapM (renderExpr d (qTable d tbl) none)
      pure s!"({String.intercalate ", " vals})"
    pure s!"INSERT INTO {qTable d tbl} ({colSql})\nVALUES {String.intercalate ", " rowSqls}"
  | .insertSelect tbl cols source =>
    if cols.isEmpty then throw "INSERT SELECT requires at least one column"
    let colSql := String.intercalate ", " (cols.map (qIdent d))
    let srcSql ← renderQuery source
    pure s!"INSERT INTO {qTable d tbl} ({colSql})\n{srcSql}"
  | .update tbl assigns where_ =>
    if assigns.isEmpty then throw "UPDATE requires at least one assignment"
    let tblSql := qTable d tbl
    let setSqls ← assigns.mapM fun (c, e) => do
      pure s!"{qIdent d c} = {← renderExpr d tblSql none e}"
    let whereSql ← if where_.isEmpty then pure "" else do
      let conds ← where_.mapM (renderExpr d tblSql none)
      pure s!"\nWHERE {String.intercalate " AND " conds}"
    if d == .clickhouse then
      let chWhere := if whereSql.isEmpty then "\nWHERE 1 = 1" else whereSql
      pure s!"ALTER TABLE {tblSql}\nUPDATE {String.intercalate ", " setSqls}{chWhere}"
    else if d == .bigquery && whereSql.isEmpty then
      pure s!"UPDATE {tblSql}\nSET {String.intercalate ", " setSqls}\nWHERE TRUE"
    else
      pure s!"UPDATE {tblSql}\nSET {String.intercalate ", " setSqls}{whereSql}"
  | .updateFrom tbl assigns source joinCols =>
    if assigns.isEmpty then throw "UPDATE FROM requires at least one assignment"
    let tblSql := qTable d tbl
    let srcAlias := qIdent d "_src"
    let srcSql ← renderQuery source
    match d with
    | .postgres | .duckdb | .sqlite | .snowflake | .bigquery | .polars =>
      let setSqls ← assigns.mapM fun (c, e) => do
        pure s!"{qIdent d c} = {← renderExpr d tblSql (some srcAlias) e}"
      let onSql ← renderJoinCond d tblSql srcAlias joinCols
      pure s!"UPDATE {tblSql}\nSET {String.intercalate ", " setSqls}\nFROM ({srcSql}) AS {srcAlias}\nWHERE {onSql}"
    | .mysql =>
      let setSqls ← assigns.mapM fun (c, e) => do
        pure s!"{tblSql}.{qIdent d c} = {← renderExpr d tblSql (some srcAlias) e}"
      let onSql ← renderJoinCond d tblSql srcAlias joinCols
      pure s!"UPDATE {tblSql}\nINNER JOIN ({srcSql}) AS {srcAlias} ON {onSql}\nSET {String.intercalate ", " setSqls}"
    | .trino | .spark =>
      let targetAlias := qIdent d "_t"
      let setSqls ← assigns.mapM fun (c, e) => do
        pure s!"{qIdent d c} = {← renderExpr d targetAlias (some srcAlias) e}"
      let onSql ← renderJoinCond d targetAlias srcAlias joinCols
      pure s!"MERGE INTO {tblSql} AS {targetAlias}\nUSING ({srcSql}) AS {srcAlias}\nON ({onSql})\nWHEN MATCHED THEN UPDATE SET {String.intercalate ", " setSqls}"
    | .clickhouse =>
      let setSqls ← assigns.mapM fun (c, e) => do
        pure s!"{qIdent d c} = {← renderExpr d tblSql (some srcAlias) e}"
      let onSql ← renderJoinCond d tblSql srcAlias joinCols
      pure s!"ALTER TABLE {tblSql}\nUPDATE {String.intercalate ", " setSqls}\nWHERE EXISTS (SELECT 1 FROM ({srcSql}) AS {srcAlias} WHERE {onSql})"
  | .delete tbl where_ =>
    let tblSql := qTable d tbl
    let whereSql ← if where_.isEmpty then pure "" else do
      let conds ← where_.mapM (renderExpr d tblSql none)
      pure s!"\nWHERE {String.intercalate " AND " conds}"
    if d == .clickhouse then
      let chWhere := if whereSql.isEmpty then "\nWHERE 1 = 1" else whereSql
      pure s!"ALTER TABLE {tblSql}\nDELETE{chWhere}"
    else if d == .bigquery && whereSql.isEmpty then
      pure s!"DELETE FROM {tblSql}\nWHERE TRUE"
    else
      pure s!"DELETE FROM {tblSql}{whereSql}"
  | .deleteUsing tbl source joinCols =>
    let tblSql := qTable d tbl
    let srcAlias := qIdent d "_src"
    let srcSql ← renderQuery source
    let onSql ← renderJoinCond d tblSql srcAlias joinCols
    match d with
    | .postgres | .duckdb | .snowflake =>
      pure s!"DELETE FROM {tblSql}\nUSING ({srcSql}) AS {srcAlias}\nWHERE {onSql}"
    | .mysql =>
      pure s!"DELETE {tblSql} FROM {tblSql}\nINNER JOIN ({srcSql}) AS {srcAlias} ON {onSql}"
    | .sqlite | .trino | .spark | .bigquery | .polars =>
      pure s!"DELETE FROM {tblSql}\nWHERE EXISTS (SELECT 1 FROM ({srcSql}) AS {srcAlias} WHERE {onSql})"
    | .clickhouse =>
      pure s!"ALTER TABLE {tblSql}\nDELETE WHERE EXISTS (SELECT 1 FROM ({srcSql}) AS {srcAlias} WHERE {onSql})"

def renderStatementWith (d : Dialect) (renderQuery : Query → Except String String)
    (stmt : Statement) : Except String String := do
  match stmt with
  | .query q => renderQuery q
  | .dml stmts returning =>
    let mut parts ← stmts.mapM (renderDmlWith d renderQuery)
    if let some ret := returning then
      parts := parts ++ [← renderQuery ret]
    if parts.isEmpty then throw "empty DML statement list"
    let text := String.intercalate ";\n" parts
    if text.contains '\x00' then throw "SQL text cannot contain NUL"
    pure text

end RenderDml

/-- Render a `Sql.Dml` statement to PostgreSQL text. -/
def renderPostgresDml (m : Mapping) (stmt : Dml) : Except String String :=
  RenderDml.renderDmlWith .postgres (renderPostgres m) stmt

/-- Render a `Sql.Statement` to PostgreSQL text. -/
def renderPostgresStatement (m : Mapping) (stmt : Statement) : Except String String :=
  RenderDml.renderStatementWith .postgres (renderPostgres m) stmt

/-- Render a `Sql.Dml` statement to native SQL for dialect `d`. -/
def renderPortableDml (d : Dialect) (m : Mapping) (stmt : Dml) (fold : Bool := true) :
    Except String String :=
  RenderDml.renderDmlWith d (fun q => renderPortable d m q fold) stmt

/-- Render a `Sql.Statement` to native SQL for dialect `d`. -/
def renderPortableStatement (d : Dialect) (m : Mapping) (stmt : Statement) (fold : Bool := true) :
    Except String String :=
  RenderDml.renderStatementWith d (fun q => renderPortable d m q fold) stmt

end CypherLean.Sql
