import CypherLean.Optimize.Pipeline
import CypherLean.Compile

/-!
# SQL DML (write statements) and certified optimizer wiring

Extends `CypherLean.Sql` with write statements (`INSERT`, `UPDATE`, `DELETE`) and
top-level `Statement`s (`query` or `dml`). Every embedded read subquery (`source : Query`)
and optional `returning : Query` passes through the certified SQL optimizer
(`optimizeWith` / `optimizeWithContext` / `optimizeFor`).

Because `optimizeWith_correct` proves exact preservation of `evalQuery db` on every
valid database satisfying referential integrity, `Dml.optimizeWith_sound` and
`Statement.optimizeWith_sound` lift that guarantee directly to write statements.
-/

namespace CypherLean.Sql

open CypherLean

/-- A SQL data-modification statement whose read subqueries are `Sql.Query` values. -/
inductive Dml where
  /-- `INSERT INTO table (columns...) VALUES (row1), (row2), ...` -/
  | insertValues (table : String) (columns : List String) (rows : List (List Expr))
  /-- `INSERT INTO table (columns...) <source>` -/
  | insertSelect (table : String) (columns : List String) (source : Query)
  /-- `UPDATE table SET col = expr, ... WHERE cond...` (table at level 0, pos 0) -/
  | update (table : String) (assignments : List (String × Expr)) (where_ : List Expr)
  /-- `UPDATE table SET col = expr, ... FROM (<source>) AS _src WHERE table.tc = _src.sc AND ...`
  (table at level 0, pos 0; source row at level 0, pos 1). -/
  | updateFrom (table : String) (assignments : List (String × Expr))
      (source : Query) (joinCols : List (String × String))
  /-- `DELETE FROM table WHERE cond...` (table at level 0, pos 0) -/
  | delete (table : String) (where_ : List Expr)
  /-- `DELETE FROM table USING (<source>) AS _src WHERE table.tc = _src.sc AND ...` -/
  | deleteUsing (table : String) (source : Query) (joinCols : List (String × String))

/-- A compiled SQL statement: either a read-only `Query` or a sequence of `Dml` writes
with an optional trailing read `Query`. -/
inductive Statement where
  | query (q : Query)
  | dml (stmts : List Dml) (returning : Option Query := none)

/-! ## Operational semantics over `Tables α` -/

section Eval
variable {α : Type} [Scalar α] [DecidableEq α]

private def setTable (db : Tables α) (tbl : String) (rows : List (Row α)) : Tables α :=
  fun name => if name == tbl then rows else db name

private def rowOfPairs (pairs : List (String × Option α)) : Row α :=
  fun col => (pairs.find? (·.1 == col)).bind Prod.snd

private def applyAssigns (db : Tables α) (S : Stack α) (r : Row α)
    (assignments : List (String × Expr)) : Row α :=
  let vals := assignments.map fun (c, e) => (c, evalExpr db S [] e)
  fun col => match vals.find? (·.1 == col) with
    | some (_, v) => v
    | none => r col

private def matchesJoinCols (r : Row α) (s : OutRow α) (joinCols : List (String × String)) : Bool :=
  joinCols.all fun (tc, sc) =>
    match r tc, lookupCell s sc with
    | some a, some b => a == b
    | _, _ => false

/-- Evaluate a single SQL DML statement, returning the updated relational tables. -/
def evalDml (db : Tables α) : Dml → Tables α
  | .insertValues tbl cols rows =>
    let newRows := rows.map fun exprs =>
      rowOfPairs (cols.zip (exprs.map (evalExpr db [] [])))
    setTable db tbl (db tbl ++ newRows)
  | .insertSelect tbl cols source =>
    let srcRows := evalQuery db source
    let newRows := srcRows.map fun out =>
      rowOfPairs (cols.zip (out.map Prod.snd))
    setTable db tbl (db tbl ++ newRows)
  | .update tbl assignments where_ =>
    let updated := (db tbl).map fun r =>
      if holdsAll db [[r]] where_ then applyAssigns db [[r]] r assignments else r
    setTable db tbl updated
  | .updateFrom tbl assignments source joinCols =>
    let srcRows := evalQuery db source
    let updated := (db tbl).map fun r =>
      match srcRows.find? (matchesJoinCols r · joinCols) with
      | some s => applyAssigns db [[r, lookupCell s]] r assignments
      | none => r
    setTable db tbl updated
  | .delete tbl where_ =>
    let kept := (db tbl).filter fun r => !holdsAll db [[r]] where_
    setTable db tbl kept
  | .deleteUsing tbl source joinCols =>
    let srcRows := evalQuery db source
    let kept := (db tbl).filter fun r => !srcRows.any (matchesJoinCols r · joinCols)
    setTable db tbl kept

/-- Evaluate a sequence of DML statements left-to-right. -/
def evalDmlList (db : Tables α) (stmts : List Dml) : Tables α :=
  stmts.foldl evalDml db

/-- Evaluate a `Statement`, returning the updated tables and any result rows. -/
def evalStatement (db : Tables α) : Statement → Tables α × List (OutRow α)
  | .query q => (db, evalQuery db q)
  | .dml stmts returning =>
    let db' := evalDmlList db stmts
    let rows := match returning with
      | some q => evalQuery db' q
      | none => []
    (db', rows)

end Eval

/-! ## Optimizer wiring -/

/-- Apply a query transformation to every embedded `Query` in a `Dml` statement. -/
def Dml.mapQuery (f : Query → Query) : Dml → Dml
  | .insertValues tbl cols rows => .insertValues tbl cols rows
  | .insertSelect tbl cols source => .insertSelect tbl cols (f source)
  | .update tbl assigns where_ => .update tbl assigns where_
  | .updateFrom tbl assigns source joinCols => .updateFrom tbl assigns (f source) joinCols
  | .delete tbl where_ => .delete tbl where_
  | .deleteUsing tbl source joinCols => .deleteUsing tbl (f source) joinCols

/-- Optimize a `Dml` statement using the certified SQL optimizer `Sql.optimizeWith`. -/
def Dml.optimizeWith (m : Mapping) (choice : PlanChoice) (d : Dml) : Dml :=
  d.mapQuery (Sql.optimizeWith m choice)

/-- Optimize a `Dml` statement under an explicit `OutputContext`. -/
def Dml.optimizeWithContext (ctx : OutputContext) (m : Mapping) (choice : PlanChoice) (d : Dml) : Dml :=
  d.mapQuery (Sql.optimizeWithContext ctx m choice)

/-- Optimize a `Dml` statement with default plan choices. -/
def Dml.optimizeFor (m : Mapping) (d : Dml) : Dml :=
  d.optimizeWith m {}

/-- Apply a query transformation to every `Query` inside a `Statement`. -/
def Statement.mapQuery (f : Query → Query) : Statement → Statement
  | .query q => .query (f q)
  | .dml stmts returning => .dml (stmts.map (Dml.mapQuery f)) (returning.map f)

/-- Optimize a `Statement` using the certified SQL optimizer `Sql.optimizeWith`. -/
def Statement.optimizeWith (m : Mapping) (choice : PlanChoice) (s : Statement) : Statement :=
  s.mapQuery (Sql.optimizeWith m choice)

/-- Optimize a `Statement` under an explicit `OutputContext`. -/
def Statement.optimizeWithContext (ctx : OutputContext) (m : Mapping) (choice : PlanChoice)
    (s : Statement) : Statement :=
  s.mapQuery (Sql.optimizeWithContext ctx m choice)

/-- Optimize a `Statement` with default plan choices. -/
def Statement.optimizeFor (m : Mapping) (s : Statement) : Statement :=
  s.optimizeWith m {}

/-! ## Soundness proofs -/

theorem evalDml_mapQuery_eq {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (f : Query → Query)
    (hf : ∀ q, evalQuery db (f q) = evalQuery db q) (d : Dml) :
    evalDml db (d.mapQuery f) = evalDml db d := by
  cases d <;> simp only [Dml.mapQuery, evalDml, hf]

/-- **`Dml.optimizeWith_sound`**: optimizing the read subquery of any DML statement
with `Sql.optimizeWith` produces the exact same updated tables on every valid database
satisfying referential integrity. -/
theorem Dml.optimizeWith_sound {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (choice : PlanChoice) (d : Dml) :
    evalDml db (d.optimizeWith m choice) = evalDml db d :=
  evalDml_mapQuery_eq db (Sql.optimizeWith m choice)
    (fun q => Sql.optimizeWith_correct m db hv href hnn choice q) d

/-- **`Dml.optimizeWithContext_sound`**: context-parameterized optimizer soundness for DML. -/
theorem Dml.optimizeWithContext_sound {α : Type} [Scalar α] [DecidableEq α]
    (ctx : OutputContext) {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (hnn : NotNullDb m db)
    (choice : PlanChoice) (d : Dml) :
    evalDml db (d.optimizeWithContext ctx m choice) = evalDml db d :=
  evalDml_mapQuery_eq db (Sql.optimizeWithContext ctx m choice)
    (fun q => Sql.optimizeWithContext_correct ctx m db hv href hnn choice q) d

/-- **`Dml.optimizeFor_sound`**: default-choice optimizer soundness for DML. -/
theorem Dml.optimizeFor_sound {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (d : Dml) :
    evalDml db (d.optimizeFor m) = evalDml db d :=
  Dml.optimizeWith_sound hv href hnn {} d

/-- **`evalDmlList_optimizeWith_sound`**: if each DML step preserves `ValidDb m`,
`RefIntegrity m`, and `NotNullDb m`, optimizing the entire sequence preserves the final database state. -/
theorem evalDmlList_optimizeWith_sound {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} (choice : PlanChoice)
    (hpres : ∀ (db : Tables α) (d : Dml),
      ValidDb m db → RefIntegrity m db → NotNullDb m db →
      ValidDb m (evalDml db d) ∧ RefIntegrity m (evalDml db d) ∧ NotNullDb m (evalDml db d)) :
    ∀ (stmts : List Dml) (db : Tables α),
      ValidDb m db → RefIntegrity m db → NotNullDb m db →
      evalDmlList db (stmts.map (Dml.optimizeWith m choice)) = evalDmlList db stmts
  | [], _, _, _, _ => rfl
  | d :: rest, db, hv, href, hnn => by
    simp only [List.map_cons, evalDmlList, List.foldl_cons]
    rw [Dml.optimizeWith_sound hv href hnn choice d]
    obtain ⟨hv', href', hnn'⟩ := hpres db d hv href hnn
    exact evalDmlList_optimizeWith_sound choice hpres rest (evalDml db d) hv' href' hnn'

/-- **`Statement.optimizeWith_sound`**: optimizing a `Statement` preserves both the
updated database state and any returned rows whenever intermediate DML states preserve
the mapping's key, referential-integrity, and `NOT NULL` invariants. -/
theorem Statement.optimizeWith_sound {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} (choice : PlanChoice)
    (hpres : ∀ (db : Tables α) (d : Dml),
      ValidDb m db → RefIntegrity m db → NotNullDb m db →
      ValidDb m (evalDml db d) ∧ RefIntegrity m (evalDml db d) ∧ NotNullDb m (evalDml db d))
    (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db) (hnn : NotNullDb m db)
    (s : Statement) :
    evalStatement db (s.optimizeWith m choice) = evalStatement db s := by
  cases s with
  | query q =>
    simp only [Statement.optimizeWith, Statement.mapQuery, evalStatement,
      optimizeWith_correct m db hv href hnn choice q]
  | dml stmts returning =>
    simp only [Statement.optimizeWith, Statement.mapQuery, evalStatement]
    have hdb := evalDmlList_optimizeWith_sound choice hpres stmts db hv href hnn
    have hmap : Dml.mapQuery (Sql.optimizeWith m choice) = Dml.optimizeWith m choice := rfl
    rw [hmap, hdb]
    have hinv : ∀ (ds : List Dml) (t : Tables α),
        ValidDb m t → RefIntegrity m t → NotNullDb m t →
        ValidDb m (evalDmlList t ds) ∧ RefIntegrity m (evalDmlList t ds) ∧ NotNullDb m (evalDmlList t ds) := by
      intro ds
      induction ds with
      | nil => intro t h1 h2 h3; exact ⟨h1, h2, h3⟩
      | cons d rest ih =>
        intro t h1 h2 h3
        simp only [evalDmlList, List.foldl_cons]
        obtain ⟨h1', h2', h3'⟩ := hpres t d h1 h2 h3
        exact ih (evalDml t d) h1' h2' h3'
    obtain ⟨hv', href', hnn'⟩ := hinv stmts db hv href hnn
    cases returning with
    | none => rfl
    | some q =>
      dsimp only [Option.map]
      rw [Sql.optimizeWith_correct m (evalDmlList db stmts) hv' href' hnn' choice q]

/-! ## Wire serialization -/

def Dml.wireWithJoins (opts : WireOptions) : Dml → WireValue
  | .insertValues tbl cols rows =>
    WireValue.mkObj [("insertValues", WireValue.mkObj [
      ("table", toWire tbl),
      ("columns", toWire cols),
      ("rows", WireValue.arr (rows.map fun r =>
        WireValue.arr (r.map (Expr.wireWithJoins opts [])).toArray).toArray)])]
  | .insertSelect tbl cols source =>
    WireValue.mkObj [("insertSelect", WireValue.mkObj [
      ("table", toWire tbl),
      ("columns", toWire cols),
      ("source", source.wireWithJoins opts [])])]
  | .update tbl assigns where_ =>
    WireValue.mkObj [("update", WireValue.mkObj [
      ("table", toWire tbl),
      ("assignments", WireValue.arr (assigns.map fun (c, e) =>
        WireValue.mkObj [("column", toWire c), ("expr", e.wireWithJoins opts [])]).toArray),
      ("where", WireValue.arr (where_.map (Expr.wireWithJoins opts [])).toArray)])]
  | .updateFrom tbl assigns source joinCols =>
    WireValue.mkObj [("updateFrom", WireValue.mkObj [
      ("table", toWire tbl),
      ("assignments", WireValue.arr (assigns.map fun (c, e) =>
        WireValue.mkObj [("column", toWire c), ("expr", e.wireWithJoins opts [])]).toArray),
      ("source", source.wireWithJoins opts []),
      ("joinCols", WireValue.arr (joinCols.map fun (tc, sc) =>
        WireValue.arr #[toWire tc, toWire sc]).toArray)])]
  | .delete tbl where_ =>
    WireValue.mkObj [("delete", WireValue.mkObj [
      ("table", toWire tbl),
      ("where", WireValue.arr (where_.map (Expr.wireWithJoins opts [])).toArray)])]
  | .deleteUsing tbl source joinCols =>
    WireValue.mkObj [("deleteUsing", WireValue.mkObj [
      ("table", toWire tbl),
      ("source", source.wireWithJoins opts []),
      ("joinCols", WireValue.arr (joinCols.map fun (tc, sc) =>
        WireValue.arr #[toWire tc, toWire sc]).toArray)])]

def Statement.wireWithJoins (opts : WireOptions) : Statement → WireValue
  | .query q => q.wireWithJoins opts []
  | .dml stmts returning =>
    WireValue.mkObj [
      ("dml", WireValue.arr (stmts.map (Dml.wireWithJoins opts)).toArray),
      ("returning", match returning with
        | some q => q.wireWithJoins opts []
        | none => .null)]

end CypherLean.Sql
