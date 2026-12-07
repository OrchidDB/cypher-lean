import CypherLean.Sql
import CypherLean.Sql.PgParser

/-!
# PostgreSQL AST → `Sql.Select` Lowering (Pure Lean 4)

Lowers parsed PostgreSQL 16 `PgAst.PgSelect` queries into `CypherLean.Sql.Select`
using a schema `Mapping`, eliminating any dependency on external Python lowering.
-/

namespace CypherLean.Sql.PgLower

open CypherLean GraphIR Sql PgAst PgParser

private structure ScopeEntry where
  alias : String
  pos : Nat
  cols : List String
  deriving Inhabited

private abbrev Scope := List ScopeEntry

private structure LowerCtx where
  tableCols : List (String × List String)
  ctes : List (String × PgSelect) := []
  outerScopes : List Scope := []
  deriving Inhabited

private def lookupTableCols (ctx : LowerCtx) (name : String) : List String :=
  -- Strip optional schema prefix e.g. `public.foo` -> `foo`
  let base := match name.splitOn "." with
    | [_, t] => t
    | _ => name
  match ctx.tableCols.find? (fun p => p.1 == base) with
  | some p => p.2
  | none => []

private def buildTableCols (m : Mapping) : List (String × List String) :=
  m.tables.map fun t => (t.name, t.columns.map (·.name))

/-- Split a conjunction tree `a AND b` into a flat list of conjuncts. -/
private partial def splitAnd : PgExpr → List PgExpr
  | .binOp "AND" a b => splitAnd a ++ splitAnd b
  | e => [e]

private def resolveCol (ctx : LowerCtx) (cur : Scope) (tbl? : Option String) (col : String) :
    Except String Expr := do
  let curLvl := ctx.outerScopes.length
  let searchScope (lvl : Nat) (sc : Scope) : Option Expr :=
    match tbl? with
    | some t =>
      (sc.find? fun e => e.alias == t).map fun e => .col lvl e.pos col
    | none =>
      (sc.find? fun e => e.cols.contains col).map fun e => .col lvl e.pos col
  if let some e := searchScope curLvl cur then
    return e
  -- Search outer scopes from innermost to outermost
  let nOuter := ctx.outerScopes.length
  for i in [0:nOuter] do
    let lvl := nOuter - 1 - i
    if let some sc := ctx.outerScopes[lvl]? then
      if let some e := searchScope lvl sc then
        return e
  -- Fallback: if unqualified and single table in current scope, bind to pos 0
  if tbl?.isNone && cur.length == 1 then
    return .col curLvl cur[0]!.pos col
  throw s!"unresolved column '{tbl?.map (· ++ ".") |>.getD ""}{col}'"

private def exprDefaultAlias (e : PgExpr) (idx : Nat) : String :=
  match e with
  | .col _ c => c
  | .cast (.col _ c) _ => c
  | .fn n _ _ _ _ _ => n
  | _ => s!"_col_{idx}"

private def paramExpr (name raw : String) : Expr :=
  .fn "__pg_param" [.lit (.int 0), .lit (.string name), .lit (.string raw)]

private partial def flattenSqlAnd : Expr → List Expr
  | .and a b => flattenSqlAnd a ++ flattenSqlAnd b
  | e => [e]

private def cmpOpOf (op : String) : Option CmpOp :=
  match op with
  | "=" => some .eq
  | "<>" | "!=" => some .ne
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

private def arithOpOf (op : String) : Option ArithOp :=
  match op with
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | "%" => some .mod
  | _ => none

private def aggFnOf (name : String) : Option AggFn :=
  match name with
  | "count" => some .count
  | "sum" => some .sum
  | "min" => some .min
  | "max" => some .max
  | "avg" => some .avg
  | _ => none

private def isStrLitExpr : Expr → Bool
  | .lit (.string _) => true
  | _ => false

mutual
private partial def lowerExpr (ctx : LowerCtx) (cur : Scope) : PgExpr → Except String Expr
  | .col tbl? c => resolveCol ctx cur tbl? c
  | .star _ => throw "bare '*' cannot appear inside scalar expression"
  | .lit v => pure (.lit v)
  | .param name raw => pure (paramExpr name raw)
  | .interval s => pure (.fn "__pg_interval" [.lit (.string s)])
  | .cast inner ty => do
    let e ← lowerExpr ctx cur inner
    -- Fold no-op `::text` on string literals or all-string-literal CASEs
    if ty.toLower == "text" && isStrLitExpr e then
      pure e
    else
      pure (.fn "__pg_cast" [e, .lit (.string ty)])
  | .unOp "NOT" a => .not <$> lowerExpr ctx cur a
  | .unOp "-" a => do
    let e ← lowerExpr ctx cur a
    pure (.arith .sub (.lit (.int 0)) e)
  | .unOp op a => do
    let e ← lowerExpr ctx cur a
    pure (.fn ("__pg_unop_" ++ op) [e])
  | .binOp "AND" a b => .and <$> lowerExpr ctx cur a <*> lowerExpr ctx cur b
  | .binOp "OR" a b => .or <$> lowerExpr ctx cur a <*> lowerExpr ctx cur b
  | .binOp "IS DISTINCT FROM" a b => do
    let ea ← lowerExpr ctx cur a
    let eb ← lowerExpr ctx cur b
    pure (.or (.and (.isNull ea) (.isNotNull eb))
      (.or (.and (.isNotNull ea) (.isNull eb))
        (.and (.isNotNull ea) (.and (.isNotNull eb) (.cmp .ne ea eb)))))
  | .binOp "IS NOT DISTINCT FROM" a b => do
    let ea ← lowerExpr ctx cur a
    let eb ← lowerExpr ctx cur b
    pure (.or (.and (.isNull ea) (.isNull eb))
      (.and (.isNotNull ea) (.and (.isNotNull eb) (.cmp .eq ea eb))))
  | .binOp op a b => do
    let ea ← lowerExpr ctx cur a
    let eb ← lowerExpr ctx cur b
    if let some cop := cmpOpOf op then
      pure (.cmp cop ea eb)
    else if let some aop := arithOpOf op then
      pure (.arith aop ea eb)
    else
      pure (.fn ("__pg_op_" ++ op) [ea, eb])
  | .isNull a neg => do
    let ea ← lowerExpr ctx cur a
    pure (if neg then .isNotNull ea else .isNull ea)
  | .isBool a val neg => do
    let ea ← lowerExpr ctx cur a
    let target := if neg then !val else val
    pure (.cmp .eq ea (.lit (.bool target)))
  | .inList a neg xs => do
    let ea ← lowerExpr ctx cur a
    let exs ← xs.mapM (lowerExpr ctx cur)
    match exs with
    | [] => pure (.lit (.bool neg))
    | first :: rest =>
      if neg then
        pure (rest.foldl (fun acc x => .and acc (.cmp .ne ea x)) (.cmp .ne ea first))
      else
        pure (rest.foldl (fun acc x => .or acc (.cmp .eq ea x)) (.cmp .eq ea first))
  | .inSubquery a neg q => do
    let ea ← lowerExpr ctx cur a
    let subCtx := { ctx with outerScopes := ctx.outerScopes ++ [cur] }
    let lq ← lowerSelect subCtx q
    match lq with
    | .mk _ ((projExpr, _) :: _) froms filter none [] 0 none =>
      let eqPred := Expr.cmp .eq ea projExpr
      let ex := Expr.exists (.mk false [(.lit (.int 1), "_one")] froms (eqPred :: filter) none [] 0 none)
      pure (if neg then .not ex else ex)
    | _ =>
      -- General fallback: wrap subquery in a derived table inside EXISTS
      let subLvl := subCtx.outerScopes.length
      let colName := lq.outputNames.headD "_col_0"
      let eqPred := Expr.cmp .eq ea (.col subLvl 0 colName)
      let ex := Expr.exists (.mk false [(.lit (.int 1), "_one")] [.item (.derived lq)] [eqPred] none [] 0 none)
      pure (if neg then .not ex else ex)
  | .between a lo hi neg => do
    let ea ← lowerExpr ctx cur a
    let elo ← lowerExpr ctx cur lo
    let ehi ← lowerExpr ctx cur hi
    let conj := Expr.and (.cmp .ge ea elo) (.cmp .le ea ehi)
    pure (if neg then .not conj else conj)
  | .like a pat icase neg esc? => do
    let ea ← lowerExpr ctx cur a
    let ep ← lowerExpr ctx cur pat
    let args ← match esc? with
      | some e => do pure [ea, ep, ← lowerExpr ctx cur e]
      | none => pure [ea, ep]
    let fnName := if icase then "__pg_ilike" else "__pg_like"
    let call := Expr.fn fnName args
    pure (if neg then .not call else call)
  | .caseWhen scrut? arms els? => do
    let mut loweredArms : Array (Expr × Expr) := #[]
    for (w, th) in arms do
      let lw ← match scrut? with
        | some s => .cmp .eq <$> lowerExpr ctx cur s <*> lowerExpr ctx cur w
        | none => lowerExpr ctx cur w
      let lth ← lowerExpr ctx cur th
      loweredArms := loweredArms.push (lw, lth)
    let lels ← match els? with
      | some e => lowerExpr ctx cur e
      | none => pure (.lit .null)
    pure (.caseWhen loweredArms.toList lels)
  | .exists q => do
    let subCtx := { ctx with outerScopes := ctx.outerScopes ++ [cur] }
    .exists <$> lowerSelect subCtx q
  | .subquery q => do
    let subCtx := { ctx with outerScopes := ctx.outerScopes ++ [cur] }
    .sub <$> lowerSelect subCtx q
  | .array xs => .array <$> xs.mapM (lowerExpr ctx cur)
  | .anyAll op a isAll arg => do
    let ea ← lowerExpr ctx cur a
    let earg ← lowerExpr ctx cur arg
    let tag := if isAll then "__pg_all_" ++ op else "__pg_any_" ++ op
    pure (.fn tag [ea, earg])
  | .countStar filter? => do
    match filter? with
    | none => pure .countStar
    | some f =>
      let lf ← lowerExpr ctx cur f
      pure (.fn "__pg_count_star_filter" [lf])
  | .fn name distinct args filter? _ hasOver => do
    if hasOver then
      throw s!"window function '{name} OVER (...)' is not supported in Sql.Select"
    let largs ← args.mapM (lowerExpr ctx cur)
    if name == "coalesce" && !distinct && filter?.isNone then
      match largs.reverse with
      | [] => pure (.lit .null)
      | last :: revInit =>
        pure (revInit.foldl (fun acc x => .caseWhen [(.isNotNull x, x)] acc) last)
    else if !distinct && filter?.isNone then
      match aggFnOf name, largs with
      | some af, [arg] => pure (.agg af arg)
      | _, _ => pure (.fn name largs)
    else
      let mut allArgs := largs
      if let some f := filter? then
        allArgs := allArgs ++ [← lowerExpr ctx cur f]
      let tag := (if distinct then "__pg_distinct_" else "") ++
                 (if filter?.isSome then "__pg_filter_" else "") ++ name
      pure (.fn tag allArgs)

private partial def lowerFromNode (ctx : LowerCtx) (accFroms : List From) (accScope : Scope)
    (accWhere : List Expr) : PgFrom → Except String (List From × Scope × List Expr)
  | .table name alias? => do
    let al := alias?.getD name
    let pos := accScope.length
    -- Inline non-recursive CTE if `name` is in `ctx.ctes`
    match ctx.ctes.find? (fun p => p.1 == name) with
    | some (_, cteQ) =>
      let lq ← lowerSelect ctx cteQ
      let cols := lq.outputNames
      pure (accFroms ++ [.item (.derived lq)], accScope ++ [{ alias := al, pos, cols }], accWhere)
    | none =>
      let cols := lookupTableCols ctx name
      pure (accFroms ++ [.item (.table name)], accScope ++ [{ alias := al, pos, cols }], accWhere)
  | .derived lateral q alias => do
    let pos := accScope.length
    let subCtx := if lateral then { ctx with outerScopes := ctx.outerScopes ++ [accScope] } else ctx
    let lq ← lowerSelect subCtx q
    let cols := lq.outputNames
    let item := if lateral then Item.lateral lq else Item.derived lq
    pure (accFroms ++ [.item item], accScope ++ [{ alias, pos, cols }], accWhere)
  | .fnCall _ "unnest" [arg] alias? colAliases => do
    let pos := accScope.length
    let le ← lowerExpr ctx accScope arg
    let al := alias?.getD "unnest"
    let cols := if colAliases.isEmpty then ["value"] else colAliases
    pure (accFroms ++ [.item (.unnest le)], accScope ++ [{ alias := al, pos, cols }], accWhere)
  | .fnCall _ name _ _ _ =>
    throw s!"table-valued function '{name}(...)' in FROM is not supported in Sql.Select"
  | .join kind left right on? => do
    let (f1, s1, w1) ← lowerFromNode ctx accFroms accScope accWhere left
    match kind with
    | .inner | .cross =>
      let (f2, s2, w2) ← lowerFromNode ctx f1 s1 w1 right
      let w3 ← match on? with
        | some cond => do
          let cs ← (splitAnd cond).mapM (lowerExpr ctx s2)
          pure (w2 ++ cs)
        | none => pure w2
      pure (f2, s2, w3)
    | .left =>
      -- Lower right side into items for a single `From.leftJoin`
      let (rFroms, s2, rWhere) ← lowerFromNode ctx [] s1 [] right
      let mut items : Array Item := #[]
      for rf in rFroms do
        match rf with
        | .item it => items := items.push it
        | .leftJoin _ _ => throw "nested LEFT JOIN inside right operand of LEFT JOIN not supported"
      let onExpr ← match on? with
        | some cond => lowerExpr ctx s2 cond
        | none => pure (.lit (.bool true))
      let combinedOn := rWhere.foldl Expr.and onExpr
      pure (f1 ++ [.leftJoin items.toList combinedOn], s2, w1)
    | .right => throw "RIGHT JOIN is not supported in Sql.Select"
    | .full => throw "FULL OUTER JOIN is not supported in Sql.Select"

private partial def lowerSelect (ctx : LowerCtx) : PgSelect → Except String Select
  | .core ctes recursive distinct distinctOn items froms where? groupBy having? orderBy limit? offset? => do
    if recursive then
      throw "WITH RECURSIVE is not supported in Sql.Select"
    if !distinctOn.isEmpty then
      throw "DISTINCT ON is not supported in Sql.Select"
    let ctx' := { ctx with ctes := ctes.map (fun c => (c.name, c.query)) ++ ctx.ctes }
    let mut sqlFroms : List From := []
    let mut scope : Scope := []
    let mut extraWhere : List Expr := []
    for f in froms do
      let (f', s', w') ← lowerFromNode ctx' sqlFroms scope extraWhere f
      sqlFroms := f'
      scope := s'
      extraWhere := w'
    let whereList ← match where? with
      | some w => (splitAnd w).mapM (lowerExpr ctx' scope)
      | none => pure []
    let allFilter := (extraWhere ++ whereList).flatMap flattenSqlAnd
    -- Lower SELECT items (expanding `*` and `t.*`)
    let mut sqlItems : Array (Expr × String) := #[]
    let curLvl := ctx'.outerScopes.length
    for (expr, alias?) in items do
      match expr with
      | .star none =>
        for se in scope do
          for c in se.cols do
            sqlItems := sqlItems.push (.col curLvl se.pos c, c)
      | .star (some t) =>
        match scope.find? (fun se => se.alias == t) with
        | some se =>
          for c in se.cols do
            sqlItems := sqlItems.push (.col curLvl se.pos c, c)
        | none => throw s!"unknown table alias '{t}' in '{t}.*'"
      | _ =>
        let le ← lowerExpr ctx' scope expr
        let name := alias?.getD (exprDefaultAlias expr sqlItems.size)
        sqlItems := sqlItems.push (le, name)
    -- GROUP BY
    let sqlGrp : Option (List Expr) ←
      if groupBy.isEmpty then pure none
      else do
        let mut gxs : Array Expr := #[]
        for g in groupBy do
          match g with
          | .lit (.int n) =>
            match if n >= 1 then sqlItems[n.toNat - 1]? else none with
            | some p => gxs := gxs.push p.1
            | none => gxs := gxs.push (← lowerExpr ctx' scope g)
          | _ => gxs := gxs.push (← lowerExpr ctx' scope g)
        pure (some gxs.toList)
    -- ORDER BY
    let mut sqlOrd : Array (Nat × SortDir × NullsOrder) := #[]
    for oi in orderBy do
      let ordIdx? : Option Nat ← match oi.expr with
        | .lit (.int n) =>
          if n >= 1 && n.toNat <= sqlItems.size then pure (some (n.toNat - 1))
          else pure none
        | .col none name =>
          match (sqlItems.toList.zip (List.range sqlItems.size)).find? (fun p => p.1.2 == name) with
          | some p => pure (some p.2)
          | none =>
            let le ← lowerExpr ctx' scope oi.expr
            match (sqlItems.toList.zip (List.range sqlItems.size)).find? (fun p =>
                match p.1.1, le with
                | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
                | _, _ => false) with
            | some p => pure (some p.2)
            | none => pure none
        | _ =>
          let le ← lowerExpr ctx' scope oi.expr
          match (sqlItems.toList.zip (List.range sqlItems.size)).find? (fun p =>
              match p.1.1, le with
              | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
              | _, _ => false) with
          | some p => pure (some p.2)
          | none => pure none
      if let some idx := ordIdx? then
        sqlOrd := sqlOrd.push (idx, oi.dir, oi.nulls)
    -- LIMIT / OFFSET
    let sqlLimit : Option Nat ← match limit? with
      | none => pure none
      | some (.lit (.int n)) => pure (if n >= 0 then some n.toNat else some 0)
      | some (.param _ _) => pure (some 100)
      | some _ => throw "non-constant LIMIT expression is not supported"
    let sqlOffset : Nat ← match offset? with
      | none => pure 0
      | some (.lit (.int n)) => pure (if n >= 0 then n.toNat else 0)
      | some (.param _ _) => pure 0
      | some _ => throw "non-constant OFFSET expression is not supported"
    -- HAVING: wrap grouped query in a derived table and apply HAVING in outer WHERE
    let baseSelect := Select.mk distinct sqlItems.toList sqlFroms allFilter sqlGrp sqlOrd.toList sqlOffset sqlLimit
    match having? with
    | none => pure baseSelect
    | some hExpr =>
      -- Lower HAVING by adding it as a projected boolean expression on the grouped query,
      -- then filtering in an outer SELECT that projects the original output columns.
      let lh ← lowerExpr ctx' scope hExpr
      let outNames := sqlItems.toList.map (·.2)
      let innerItems := sqlItems.toList ++ [(lh, "__having")]
      let innerSel := Select.mk false innerItems sqlFroms allFilter sqlGrp [] 0 none
      let outerLvl := ctx'.outerScopes.length
      let outerItems := outNames.map fun n => (Expr.col outerLvl 0 n, n)
      let outerFilter := [Expr.cmp .eq (.col outerLvl 0 "__having") (.lit (.bool true))]
      pure (.mk distinct outerItems [.item (.derived innerSel)] outerFilter none sqlOrd.toList sqlOffset sqlLimit)
  | .setOp .unionAll a b _ _ _ => do
    let la ← lowerSelect ctx a
    let lb ← lowerSelect ctx b
    pure (.unionAll la.outputNames la lb)
  | .setOp .union a b _ _ _ => do
    let la ← lowerSelect ctx a
    let lb ← lowerSelect ctx b
    let u := Select.unionAll la.outputNames la lb
    let curLvl := ctx.outerScopes.length
    let outItems := la.outputNames.map fun n => (Expr.col curLvl 0 n, n)
    pure (.mk true outItems [.item (.derived u)] [] none [] 0 none)
  | .setOp op _ _ _ _ _ =>
    throw s!"set operation '{repr op}' is not supported in Sql.Select"
end

/-- Parse and lower a PostgreSQL `SELECT` query directly into `Sql.Select` in pure Lean 4. -/
def parseAndLowerPg (m : Mapping) (sql : String) : Except String Select := do
  let ast ← parsePgSelect sql
  lowerSelect { tableCols := buildTableCols m } ast

end CypherLean.Sql.PgLower
