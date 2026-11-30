import CypherLean.Sql

/-!
# PostgreSQL validity for the SQL IR fragment

`checkQuery` models the PostgreSQL name-resolution and typing rules that the
fragment can violate, and computes the output schema:

* every qualified column `r.c` names exactly one visible relation alias `r`
  that exposes exactly one column `c` ("missing FROM-clause entry",
  "column does not exist", "ambiguous");
* a base table or derived table exposes only its own alias; a parenthesized
  join exposes the aliases of both sides, so an outer `ON` may reference
  relations inside a nested join, and an inner `ON` may not reference
  relations outside it;
* aliases within one FROM clause are distinct ("specified more than once");
* `=` and `<>` compare operands of the same type, or an untyped NULL;
* `ON` and `WHERE` are boolean expressions built from comparisons,
  connectives, NULL tests and boolean literals;
* output columns are typed and distinctly named;
* identifiers are non-empty and at most 63 bytes, so PostgreSQL never
  truncates two names to the same identifier.

What this does not cover: the renderer (`CypherLean/Render.lean`) that prints the IR
as text, and engine settings such as nondeterministic collations.
-/

namespace CypherLean.Pg

open CypherLean Sql

abbrev Schema := List (String × Ty)
abbrev Scope := List (String × Schema)

def identOk (s : String) : Bool := 0 < s.utf8ByteSize && s.utf8ByteSize ≤ 63

def tableSchema (cat : List Table) (name : String) : Except String Schema := do
  let t ← findUnique cat (·.name == name) s!"relation \"{name}\""
  pure (t.columns.map fun c => (c.name, c.type))

def cellTy (sc : Scope) : Sql.Expr → Except String (Option Ty)
  | .col r c => do
    let cols ← match sc.filter (·.1 == r) with
      | [(_, cols)] => .ok cols
      | [] => .error s!"missing FROM-clause entry for table \"{r}\""
      | _ => .error s!"table reference \"{r}\" is ambiguous"
    match cols.filter (·.1 == c) with
    | [(_, t)] => .ok (some t)
    | [] => .error s!"column {r}.{c} does not exist"
    | _ => .error s!"column reference {r}.{c} is ambiguous"
  | .lit l => .ok l.ty?
  | _ => .error "expected a scalar expression"

def comparable : Option Ty → Option Ty → Bool
  | some a, some b => a == b
  | _, _ => true

def checkPred (sc : Scope) : Sql.Expr → Except String Unit
  | .eq a b | .neq a b => do
    let ta ← cellTy sc a
    let tb ← cellTy sc b
    ensure (comparable ta tb) "operator does not exist for these operand types"
  | .and a b | .or a b => do checkPred sc a; checkPred sc b
  | .not a => checkPred sc a
  | .isNull a | .isNotNull a => do let _ ← cellTy sc a
  | .lit (.bool _) => pure ()
  | _ => .error "expected a boolean expression"

def itemTy (sc : Scope) (i : Item) : Except String (String × Ty) := do
  match ← cellTy sc i.expr with
  | some t => pure (i.name, t)
  | none => .error s!"output column {i.name} has no type"

def checkSelect (sc : Scope) (items : List Item) (filter : Option Sql.Expr) : Except String Schema := do
  match filter with
  | some f => checkPred sc f
  | none => pure ()
  ensure (items.all fun i => identOk i.name) "invalid output column name"
  ensure (items.map (·.name)).Nodup "duplicate output column name"
  items.mapM (itemTy sc)

def checkRel (cat : List Table) : Rel → Except String Scope
  | .table name alias => do
    ensure (identOk alias) s!"invalid alias {alias}"
    let s ← tableSchema cat name
    pure [(alias, s)]
  | .join _ l r on => do
    let sl ← checkRel cat l
    let sr ← checkRel cat r
    ensure ((sl ++ sr).map (·.1)).Nodup "table name specified more than once"
    checkPred (sl ++ sr) on
    pure (sl ++ sr)
  | .derived _ items src filter alias => do
    ensure (identOk alias) s!"invalid alias {alias}"
    let sc ← checkRel cat src
    let out ← checkSelect sc items filter
    pure [(alias, out)]

/-- The output schema of a valid query. -/
def checkQuery (cat : List Table) (q : Query) : Except String Schema := do
  let sc ← checkRel cat q.src
  checkSelect sc q.items q.filter

def Valid (cat : List Table) (q : Query) : Prop := ∃ s, checkQuery cat q = .ok s

end CypherLean.Pg
