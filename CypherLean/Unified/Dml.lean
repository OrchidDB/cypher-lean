import CypherLean.Unified.Elaborate
import CypherLean.Unified.Lower
import CypherLean.Sql.Dml
import CypherLean.Sql.RenderDml

/-!
# Cross-Platform DML (`INSERT`, `UPDATE`, `DELETE`) Conversion (`CypherLean.Unified.Dml`)

Parses `INSERT INTO ... VALUES / SELECT`, `UPDATE ... SET ... [FROM ...]`,
`MERGE INTO ... WHEN MATCHED THEN UPDATE / DELETE`, `DELETE FROM ... [USING ...]`,
and ClickHouse `ALTER TABLE ... UPDATE / DELETE` from any supported SQL dialect
(PostgreSQL, Snowflake, BigQuery, Polars, DuckDB, Trino, Spark, ClickHouse, MySQL,
SQLite, Flink), harvests any accompanying `CREATE TABLE` schemas/constraints,
optimizes embedded read queries via `lowerAndOptimizeUnified`, and renders native
DML for any target SQL dialect via `Sql.renderPostgresDml` / `Sql.renderPortableDml`.
-/

namespace CypherLean.Unified

open CypherLean StreamSql

/-- Lower a scalar `StreamSql.Expr` inside a DML statement where level 0 pos 0 is the
target table (alias `targetAlias`) and optional level 0 pos 1 is the joined source
relation (alias `srcAlias?`). -/
private partial def lowerDmlExpr (targetTable : String) (targetAlias? srcAlias? : Option String)
    (srcCols : List String) : StreamSql.Expr → Except String Sql.Expr
  | .lit .null => pure (.lit .null)
  | .lit (.bool b) => pure (.lit (.bool b))
  | .lit (.int n) => pure (.lit (.int n))
  | .lit (.float raw) =>
    match raw.toInt? with
    | some n => pure (.lit (.int n))
    | none => pure (.lit (.string raw))
  | .lit (.string s) => pure (.lit (.string s))
  | .col none c =>
    if srcAlias?.isSome && srcCols.contains c then
      -- Prefer target table unless unambiguous source column
      pure (.col 0 0 c)
    else
      pure (.col 0 0 c)
  | .col (some q) c =>
    let isTarget := q == targetTable || targetAlias? == some q
    let isSrc := srcAlias? == some q
    if isSrc && !isTarget then pure (.col 0 1 c)
    else pure (.col 0 0 c)
  | .binOp op a b => do
    let la ← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols a
    let lb ← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols b
    match op.toUpper with
    | "=" => pure (.cmp .eq la lb)
    | "<>" | "!=" => pure (.cmp .ne la lb)
    | "<" => pure (.cmp .lt la lb)
    | "<=" => pure (.cmp .le la lb)
    | ">" => pure (.cmp .gt la lb)
    | ">=" => pure (.cmp .ge la lb)
    | "+" => pure (.arith .add la lb)
    | "-" => pure (.arith .sub la lb)
    | "*" => pure (.arith .mul la lb)
    | "/" => pure (.arith .div la lb)
    | "%" => pure (.arith .mod la lb)
    | "AND" => pure (.and la lb)
    | "OR" => pure (.or la lb)
    | _ => pure (.fn op [la, lb])
  | .unOp op a => do
    let la ← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols a
    match op.toUpper with
    | "NOT" => pure (.not la)
    | "-" => pure (.arith .sub (.lit (.int 0)) la)
    | _ => pure (.fn op [la])
  | .isNull a false => .isNull <$> lowerDmlExpr targetTable targetAlias? srcAlias? srcCols a
  | .isNull a true => .isNotNull <$> lowerDmlExpr targetTable targetAlias? srcAlias? srcCols a
  | .caseWhen none arms els? => do
    let lArms ← arms.mapM fun (c, v) => do
      pure (← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols c,
            ← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols v)
    let lElse ← match els? with
      | some e => lowerDmlExpr targetTable targetAlias? srcAlias? srcCols e
      | none => pure (Sql.Expr.lit .null)
    pure (.caseWhen lArms lElse)
  | .caseWhen (some scrut) arms els? => do
    let ls ← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols scrut
    let lArms : List (Sql.Expr × Sql.Expr) ← arms.mapM fun (c, v) => do
      pure (Sql.Expr.cmp .eq ls (← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols c),
            ← lowerDmlExpr targetTable targetAlias? srcAlias? srcCols v)
    let lElse ← match els? with
      | some e => lowerDmlExpr targetTable targetAlias? srcAlias? srcCols e
      | none => pure (Sql.Expr.lit .null)
    pure (.caseWhen lArms lElse)
  | .fn name _ args _ _ _ => do
    let largs ← args.mapM (lowerDmlExpr targetTable targetAlias? srcAlias? srcCols)
    match name.toLower, largs with
    | "abs", [x] => pure (.abs x)
    | "iff", [c, t, f] | "if", [c, t, f] => pure (.caseWhen [(c, t)] f)
    | "ifnull", [a, b] | "nvl", [a, b] => pure (.caseWhen [(.isNotNull a, a)] b)
    | "zeroifnull", [x] => pure (.caseWhen [(.isNotNull x, x)] (.lit (.int 0)))
    | "coalesce", [a] => pure a
    | "coalesce", a :: rest =>
      match (a :: rest).reverse with
      | [] => pure (.lit .null)
      | last :: revInit =>
        let arms : List (Sql.Expr × Sql.Expr) := revInit.reverse.map fun e => (Sql.Expr.isNotNull e, e)
        pure (.caseWhen arms last)
    | _, _ => pure (.fn name largs)
  | .cast e _ _ => lowerDmlExpr targetTable targetAlias? srcAlias? srcCols e
  | _ => throw "unsupported expression in DML statement"

private partial def splitStreamAnd : StreamSql.Expr → List StreamSql.Expr
  | .binOp op a b =>
    if op.toUpper == "AND" then splitStreamAnd a ++ splitStreamAnd b
    else [.binOp op a b]
  | e => [e]

/-- Extract `(targetCol, srcCol)` equality join pairs from a `WHERE`/`ON` predicate. -/
private def extractJoinPairs (targetTable : String) (targetAlias? srcAlias? : Option String)
    (cond? : Option StreamSql.Expr) : List (String × String) :=
  match cond? with
  | none => []
  | some c =>
    (splitStreamAnd c).filterMap fun
      | .binOp "=" (.col (some q1) c1) (.col (some q2) c2) =>
        let isT1 := q1 == targetTable || targetAlias? == some q1
        let isS2 := srcAlias? == some q2
        let isT2 := q2 == targetTable || targetAlias? == some q2
        let isS1 := srcAlias? == some q1
        if isT1 && isS2 then some (c1, c2)
        else if isT2 && isS1 then some (c2, c1)
        else some (c1, c2)
      | .binOp "=" (.col none c1) (.col (some _) c2) => some (c1, c2)
      | .binOp "=" (.col (some _) c1) (.col none c2) => some (c2, c1)
      | _ => none

/-- Lower a `StreamSql.Relation` (table or subquery) to an optimized `Sql.Select` + alias + output columns. -/
private def lowerDmlSourceRel (dialect : StreamSql.Dialect) (m : Mapping) (rel : StreamSql.Relation)
    (choice : Sql.PlanChoice := {}) : Except String (Sql.Select × Option String × List String) := do
  match rel with
  | .table name alias? _ =>
    let q : StreamSql.Query :=
      .select [] false [] false [] [(.star none, none)] [rel] none [] none none [] [] none none
    let plan ← elaborateStreamQuery dialect q
    let opt ← lowerAndOptimizeUnified m plan choice
    pure (opt, alias?.orElse (fun () => some name), opt.outputNames)
  | .derived _ q alias? _ =>
    let plan ← elaborateStreamQuery dialect q
    let opt ← lowerAndOptimizeUnified m plan choice
    pure (opt, alias?, opt.outputNames)
  | _ => throw "unsupported FROM/USING relation in DML statement"

/-- Lower a single DML `StreamSql.Stmt` (`INSERT`/`UPDATE`/`DELETE`) into `Sql.Dml`,
running the certified optimizer on all embedded read subqueries. -/
def lowerStreamDml (dialect : StreamSql.Dialect) (m : Mapping) (stmt : StreamSql.Stmt)
    (choice : Sql.PlanChoice := {}) : Except String Sql.Dml := do
  match stmt with
  | .insertInto ins =>
    let cols := if !ins.targetCols.isEmpty then ins.targetCols
      else match m.tables.find? (·.name == ins.target) with
        | some t => t.columns.map (·.name)
        | none => []
    if cols.isEmpty then
      throw s!"INSERT INTO {ins.target} requires explicit column list or table schema"
    match ins.query with
    | .values rows =>
      let sqlRows ← rows.mapM fun r =>
        r.mapM (lowerDmlExpr ins.target none none [])
      pure (.insertValues ins.target cols sqlRows)
    | q =>
      let plan ← elaborateStreamQuery dialect q
      let opt ← lowerAndOptimizeUnified m plan choice
      pure (.insertSelect ins.target cols opt)
  | .updateStmt u =>
    match u.fromRel? with
    | none =>
      let assigns ← u.assignments.mapM fun (c, e) => do
        pure (c, ← lowerDmlExpr u.table u.alias? none [] e)
      let wheres ← match u.where? with
        | none => pure []
        | some w => (splitStreamAnd w).mapM (lowerDmlExpr u.table u.alias? none [])
      pure (.update u.table assigns wheres)
    | some srcRel =>
      let (srcSql, srcAlias?, srcCols) ← lowerDmlSourceRel dialect m srcRel choice
      let assigns ← u.assignments.mapM fun (c, e) => do
        pure (c, ← lowerDmlExpr u.table u.alias? srcAlias? srcCols e)
      let joinCols := extractJoinPairs u.table u.alias? srcAlias? u.where?
      if joinCols.isEmpty then
        throw s!"UPDATE {u.table} FROM requires equality join condition between target and source"
      pure (.updateFrom u.table assigns srcSql joinCols)
  | .deleteStmt del =>
    match del.usingRel? with
    | none =>
      let wheres ← match del.where? with
        | none => pure []
        | some w => (splitStreamAnd w).mapM (lowerDmlExpr del.table del.alias? none [])
      pure (.delete del.table wheres)
    | some srcRel =>
      let (srcSql, srcAlias?, _) ← lowerDmlSourceRel dialect m srcRel choice
      let joinCols := extractJoinPairs del.table del.alias? srcAlias? del.where?
      if joinCols.isEmpty then
        throw s!"DELETE FROM {del.table} USING requires equality join condition between target and source"
      pure (.deleteUsing del.table srcSql joinCols)
  | _ => throw "statement is not a DML (INSERT/UPDATE/DELETE) statement"

/-- Returns true when a `StreamSql.Script` contains any DML (`INSERT`/`UPDATE`/`DELETE`) statement. -/
def scriptHasDml (script : StreamSql.Script) : Bool :=
  script.any fun
    | .insertInto _ | .updateStmt _ | .deleteStmt _ => true
    | _ => false

/-- Parse a script (with optional `CREATE TABLE` schemas + `INSERT`/`UPDATE`/`DELETE` statements),
harvest constraints into `Mapping`, optimize embedded queries, and render native DML for `dstDialect`. -/
def convertDmlScript (srcDialect : StreamSql.Dialect) (dstDialect : Sql.Dialect)
    (sqlText : String) (baseMapping : Mapping := { tables := [], nodes := [], edges := [], computed := [] })
    (choice : Sql.PlanChoice := {}) : Except String String := do
  let script ← StreamSql.Parser.parseStreamSql srcDialect sqlText
  let m := extractMappingFromScript script baseMapping
  let dmlStmts := script.filter fun
    | .insertInto _ | .updateStmt _ | .deleteStmt _ => true
    | _ => false
  if dmlStmts.isEmpty then
    throw "no INSERT, UPDATE, or DELETE statements found in input"
  let rendered ← dmlStmts.mapM fun st => do
    let dml ← lowerStreamDml srcDialect m st choice
    if dstDialect == .postgres then
      Sql.renderPostgresDml m dml
    else
      Sql.renderPortableDml dstDialect m dml
  pure (String.intercalate ";\n\n" rendered)

end CypherLean.Unified
