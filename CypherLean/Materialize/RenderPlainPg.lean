import CypherLean.Sql

/-!
# Plain PostgreSQL rendering of SQL-workload queries

`Sql.renderPostgres` renders Cypher semantics (byte-wise `COLLATE "C"` text comparison,
Cypher null ordering, JSON-encoded graph values). A query that came from a PostgreSQL
workload must instead keep PostgreSQL's own semantics, so the serving queries emitted for a
materialized plan are rendered here as ordinary PostgreSQL:

- column comparisons stay on the native column types (indexes stay usable),
- bind parameters are emitted exactly as written in the source workload
  (`$1`, `@name`, `sqlc.arg(name)`, `sqlc.narg(name)::uuid[]`, ...), carried as the
  third argument of `__pg_param`,
- `FROM` entries are joined with `CROSS JOIN` so a later `LEFT JOIN ... ON` may refer to
  any earlier entry.

Graph-only items (`recTrail`, `reach`, `magicRecTrail`) are rejected.
-/

namespace CypherLean.Materialize.PlainPg

open CypherLean Sql

private def isPlainIdent (s : String) : Bool :=
  !s.isEmpty &&
  (s.front.isLower || s.front == '_') &&
  s.all (fun c => c.isLower || c.isDigit || c == '_')

private def reserved : List String :=
  ["all", "and", "any", "array", "as", "asc", "both", "case", "cast", "check", "collate", "column",
   "constraint", "create", "default", "desc", "distinct", "do", "else", "end", "except", "false",
   "for", "foreign", "from", "grant", "group", "having", "in", "into", "leading", "limit", "not",
   "null", "offset", "on", "only", "or", "order", "primary", "references", "select", "table",
   "then", "to", "true", "union", "unique", "user", "using", "when", "where", "window", "with"]

/-- Quote an identifier only when PostgreSQL requires it. -/
def ident (s : String) : String :=
  if isPlainIdent s && !reserved.contains s then s
  else "\"" ++ s.replace "\"" "\"\"" ++ "\""

private def strLit (s : String) : String :=
  "'" ++ s.replace "'" "''" ++ "'"

private def renderLit : GraphIR.Lit → Except String String
  | .null => pure "NULL"
  | .bool b => pure (if b then "TRUE" else "FALSE")
  | .int i => pure (toString i)
  | .float bits =>
    let f := Float.ofBits (UInt64.ofNat bits)
    if f.isNaN || f.isInf then throw "non-finite float literal" else pure (toString f)
  | .string s => pure (strLit s)

private def cmpOp : CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

private def arithOp : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "^"

/-- Alias of `From` position `pos` in the query nested `depth` levels deep. -/
def alias (depth pos : Nat) : String := s!"t{depth}_{pos}"

/-- Escape `%`, `_` and `\` in a constant LIKE pattern fragment. -/
private def likeEscape (s : String) : String :=
  (s.replace "\\" "\\\\").replace "%" "\\%" |>.replace "_" "\\_"

mutual
partial def renderExpr (depth : Nat) : Sql.Expr → Except String String
  | .col l p c =>
    if l > depth then throw s!"column reference escapes the query: level {l} at depth {depth}"
    else pure s!"{alias (depth - l) p}.{ident c}"
  | .lit v => renderLit v
  | .cmp op a b => do pure s!"({← renderExpr depth a} {cmpOp op} {← renderExpr depth b})"
  | .arith op a b => do pure s!"({← renderExpr depth a} {arithOp op} {← renderExpr depth b})"
  | .and a b => do pure s!"({← renderExpr depth a} AND {← renderExpr depth b})"
  | .or a b => do pure s!"({← renderExpr depth a} OR {← renderExpr depth b})"
  | .not a => do pure s!"(NOT {← renderExpr depth a})"
  | .isNull a => do pure s!"({← renderExpr depth a} IS NULL)"
  | .isNotNull a => do pure s!"({← renderExpr depth a} IS NOT NULL)"
  | .caseWhen arms d => do
    let armStrs ← arms.mapM fun (c, v) => do
      pure s!"WHEN {← renderExpr depth c} THEN {← renderExpr depth v}"
    pure s!"(CASE {String.intercalate " " armStrs} ELSE {← renderExpr depth d} END)"
  | .size a => do pure s!"cardinality({← renderExpr depth a})"
  | .abs a => do pure s!"abs({← renderExpr depth a})"
  | .strPred op a b => do
    let x ← renderExpr depth a
    match op, b with
    | .startsWith, .lit (.string s) => pure s!"({x} LIKE {strLit (likeEscape s ++ "%")})"
    | .endsWith, .lit (.string s) => pure s!"({x} LIKE {strLit ("%" ++ likeEscape s)})"
    | .contains, .lit (.string s) => pure s!"({x} LIKE {strLit ("%" ++ likeEscape s ++ "%")})"
    | .startsWith, _ => do pure s!"starts_with({x}, {← renderExpr depth b})"
    | .endsWith, _ => do
      let y ← renderExpr depth b
      pure s!"(right({x}, char_length({y})) = {y})"
    | .contains, _ => do pure s!"(strpos({x}, {← renderExpr depth b}) > 0)"
  | .fn name args => renderFn depth name args
  | .countStar => pure "count(*)"
  | .agg fn a => do
    let x ← renderExpr depth a
    match fn with
    | .countStar => pure "count(*)"
    | .count => pure s!"count({x})"
    | .countDistinct => pure s!"count(DISTINCT {x})"
    | .sum => pure s!"sum({x})"
    | .avg => pure s!"avg({x})"
    | .min => pure s!"min({x})"
    | .max => pure s!"max({x})"
    | .collect | .collectList => pure s!"array_agg({x})"
    | .collectDistinct => pure s!"array_agg(DISTINCT {x})"
  | .exists q => do pure s!"EXISTS ({← renderSelect (depth + 1) q})"
  | .sub q => do pure s!"({← renderSelect (depth + 1) q})"
  | .array xs => do
    let rs ← xs.mapM (renderExpr depth)
    pure s!"ARRAY[{String.intercalate ", " rs}]"

partial def renderFn (depth : Nat) (name : String) (args : List Sql.Expr) : Except String String := do
  let rs ← args.mapM (renderExpr depth)
  let argList := String.intercalate ", " rs
  match name, args, rs with
  | "__pg_param", [_, _, .lit (.string raw)], _ => pure raw
  | "__pg_param", .lit (.int idx) :: _, _ => pure s!"${idx}"
  | "__pg_cast", [_, .lit (.string ty)], [a, _] => pure s!"CAST({a} AS {ty})"
  | "__pg_quant", [_, _, .lit (.string opq)], [a, b, _] => pure s!"({a} {opq} ({b}))"
  | "__pg_like", _, [a, b] => pure s!"({a} LIKE {b})"
  | "__pg_ilike", _, [a, b] => pure s!"({a} ILIKE {b})"
  | "__pg_regex", _, [a, b] => pure s!"({a} ~ {b})"
  | "__pg_iregex", _, [a, b] => pure s!"({a} ~* {b})"
  | "__pg_concat", _, [a, b] => pure s!"({a} || {b})"
  | "__pg_jsonb_text", _, [a, b] => pure s!"({a} ->> {b})"
  | "__pg_jsonb_get", _, [a, b] => pure s!"({a} -> {b})"
  | "current_timestamp", [], _ => pure "CURRENT_TIMESTAMP"
  | "current_date", [], _ => pure "CURRENT_DATE"
  | "extract", [.lit (.string field), _], [_, x] => pure s!"EXTRACT({field} FROM {x})"
  | n, _, _ =>
    if n.startsWith "__" then throw s!"function '{n}' has no PostgreSQL rendering"
    else pure s!"{n}({argList})"

partial def renderItem (depth pos : Nat) : Sql.Item → Except String String
  | .table n => pure s!"{ident n} AS {alias depth pos}"
  | .derived q => do pure s!"({← renderSelect (depth + 1) q}) AS {alias depth pos}"
  | .lateral q => do pure s!"LATERAL ({← renderSelect (depth + 1) q}) AS {alias depth pos}"
  | .unnest _ => throw "UNNEST items have no plain PostgreSQL rendering"
  | _ => throw "graph traversal items have no plain PostgreSQL rendering"

partial def renderFroms (depth : Nat) (froms : List Sql.From) : Except String String := do
  let rec go (pos : Nat) (fs : List Sql.From) (first : Bool) (acc : List String) :
      Except String (List String) := do
    match fs with
    | [] => pure acc.reverse
    | .item i :: rest =>
      let r ← renderItem depth pos i
      go (pos + 1) rest false ((if first then r else s!"CROSS JOIN {r}") :: acc)
    | .leftJoin is on :: rest =>
      let rendered ← (is.zip (List.range is.length)).mapM fun (i, k) => renderItem depth (pos + k) i
      let body :=
        match rendered with
        | [one] => one
        | many => "(" ++ String.intercalate " CROSS JOIN " many ++ ")"
      let onStr ← renderExpr depth on
      if first then throw "LEFT JOIN cannot be the first FROM entry"
      go (pos + is.length) rest false (s!"LEFT JOIN {body} ON {onStr}" :: acc)
  let parts ← go 0 froms true []
  pure (String.intercalate "\n  " parts)

partial def renderSelect (depth : Nat) : Sql.Select → Except String String
  | .unionAll _ a b => do
    pure s!"({← renderSelect depth a})\nUNION ALL\n({← renderSelect depth b})"
  | .mk distinct items froms filter grp orderBy offset limit => do
    let itemStrs ← items.mapM fun (e, n) => do pure s!"{← renderExpr depth e} AS {ident n}"
    let sel := if itemStrs.isEmpty then "1" else String.intercalate ",\n  " itemStrs
    let fromStr ←
      if froms.isEmpty then pure ""
      else do pure s!"\nFROM\n  {← renderFroms depth froms}"
    let whereStr ←
      if filter.isEmpty then pure ""
      else do
        let fs ← filter.mapM (renderExpr depth)
        pure s!"\nWHERE {String.intercalate "\n  AND " fs}"
    let grpStr ← match grp with
      | none => pure ""
      | some [] => pure ""
      | some gs => do
        let rs ← gs.mapM (renderExpr depth)
        pure s!"\nGROUP BY {String.intercalate ", " rs}"
    let ordStrs := orderBy.map fun (i, dir, nulls) =>
      let d := match dir with | .asc => " ASC" | .desc => " DESC"
      let nl := match dir, nulls with
        | .asc, .first => " NULLS FIRST"
        | .desc, .last => " NULLS LAST"
        | _, _ => ""
      s!"{i + 1}{d}{nl}"
    let ordStr := if ordStrs.isEmpty then "" else s!"\nORDER BY {String.intercalate ", " ordStrs}"
    let limStr := match limit with | some n => s!"\nLIMIT {n}" | none => ""
    let offStr := if offset == 0 then "" else s!"\nOFFSET {offset}"
    pure s!"SELECT {if distinct then "DISTINCT " else ""}{sel}{fromStr}{whereStr}{grpStr}{ordStr}{limStr}{offStr}"
end

/-- Render a workload query as plain PostgreSQL. Hidden sort keys (`__ord_*` items added
when `ORDER BY` uses an expression that is not selected) are computed in an inner query and
dropped from the result, so the row shape matches the original query. -/
def render (q : Sql.Select) : Except String String :=
  match q with
  | .mk distinct items froms filter grp orderBy offset limit =>
    if !distinct && items.any (fun (_, n) => n.startsWith "__ord_") then do
      let inner ← renderSelect 1 (.mk false items froms filter grp [] 0 none)
      let visible := items.filter fun (_, n) => !n.startsWith "__ord_"
      let sel := String.intercalate ",\n  " (visible.map fun (_, n) => s!"_q.{ident n}")
      let ords ← orderBy.mapM fun (i, dir, nulls) => do
        let some (_, n) := items[i]? | throw "ORDER BY ordinal out of range"
        let d := match dir with | .asc => " ASC" | .desc => " DESC"
        let nl := match dir, nulls with
          | .asc, .first => " NULLS FIRST"
          | .desc, .last => " NULLS LAST"
          | _, _ => ""
        pure s!"_q.{ident n}{d}{nl}"
      let ordStr := if ords.isEmpty then "" else s!"\nORDER BY {String.intercalate ", " ords}"
      let limStr := match limit with | some n => s!"\nLIMIT {n}" | none => ""
      let offStr := if offset == 0 then "" else s!"\nOFFSET {offset}"
      pure s!"SELECT {sel}\nFROM ({inner}) AS _q{ordStr}{limStr}{offStr}"
    else renderSelect 0 q
  | _ => renderSelect 0 q

end CypherLean.Materialize.PlainPg
