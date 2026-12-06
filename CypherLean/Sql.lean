import CypherLean.Mapping

/-!
# SQL IR

A positional relational IR for the PostgreSQL fragment. A column reference
`col lvl pos c` names column `c` of the row at FROM position `pos` of query
level `lvl`, where level 0 is the outermost query and each subquery adds a
level. Positions count FROM items left to right; a LEFT JOIN group occupies
one position per joined item. Appending FROM items therefore never changes
the meaning of an existing reference. The renderer gives every position an
alias.

Bag semantics: FROM is a nested loop, `WHERE` and `ON` keep rows whose
condition is true, an unmatched LEFT JOIN row is padded with NULLs once,
`GROUP BY` groups in order of first appearance (no keys: exactly one group),
`DISTINCT` keeps one row per value, `ORDER BY` is stable and refers to output
columns by ordinal, then `OFFSET`/`LIMIT`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

mutual
inductive Expr where
  | col (lvl pos : Nat) (column : String)
  | lit (value : Lit)
  | cmp (op : CmpOp) (a b : Expr)
  | arith (op : ArithOp) (a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
  | isNull (a : Expr)
  | isNotNull (a : Expr)
  | caseWhen (arms : List (Expr × Expr)) (otherwise : Expr)
  | size (a : Expr)
  | abs (a : Expr)
  | strPred (op : StringOp) (a b : Expr)
  | fn (name : String) (args : List Expr)
  | countStar
  | agg (fn : AggFn) (arg : Expr)
  | exists (q : Select)
  | sub (q : Select)
  | array (items : List Expr)

inductive Item where
  | table (name : String)
  | derived (q : Select)
  /-- A `LATERAL` subquery: it sees the FROM positions to its left. -/
  | lateral (q : Select)
  | unnest (array : Expr)
  /-- Unbounded variable-length trail expansion (`*min..`), rendered as PostgreSQL
  `LATERAL (WITH RECURSIVE ...)` with visited-edge uniqueness.
  `keyFilters` holds pushed-down invariant key equalities `(keyIdx, rhsExpr)` enforced
  in the base case and on both edge and target scans inside the recursive step. -/
  | recTrail (edgeTable : String) (near far edgeId : List String)
      (targetTable : String) (targetKey targetCols : List String)
      (minDepth : Nat) (srcKey : List Expr) (srcCols : List (String × Expr))
      (priorIds : List (List Expr))
      (keyFilters : List (Nat × Expr))
  /-- Uncorrelated set-at-a-time magic-seeded recursive trail (`WITH RECURSIVE`, no `LATERAL`).
  Evaluates `seed` at the enclosing stack `S` to obtain distinct origin keys `(__mk0, ...)`,
  runs `evalRecTrailKeyFiltered` for each seed key, and tags each output row with `"__mk0"`, ...
  so the enclosing `WHERE` joins back to the outer row. -/
  | magicRecTrail (seed : Select) (edgeTable : String) (near far edgeId : List String)
      (targetTable : String) (targetKey targetCols : List String)
      (minDepth : Nat) (keyFilters : List (Nat × Expr))
  /-- Deduplicated reachability (`WITH RECURSIVE ... UNION`): the distinct target keys
  reachable from `srcKey` by one or more edges, as rows with columns `"t." ++ c` for
  `c ∈ targetKey`. It carries no trail history, so the recursion stops once no new
  key appears. `srcKey` sees the FROM positions to its left. -/
  | reach (edgeTable : String) (near far : List String)
      (targetTable : String) (targetKey : List String) (srcKey : List Expr)
  /-- Keyed minimum-depth reachability (`WITH RECURSIVE ... USING KEY` in DuckDB,
  `WITH RECURSIVE ... GROUP BY ... MIN("_depth")` in PostgreSQL):
  the distinct target keys reachable from `srcKey` in one or more steps, each paired
  with its shortest-path length `"_depth"` (number of hops `≥ 1`), as rows with
  columns `"t." ++ c` for `c ∈ targetKey` and `"_depth"`. -/
  | minDepthReach (edgeTable : String) (near far : List String)
      (targetTable : String) (targetKey : List String) (srcKey : List Expr)
  /-- Partitioned window aggregate scan
  (`SELECT *, <agg> OVER (PARTITION BY <partCols>) AS <winAlias> FROM <tableName>`):
  evaluates `tableName` once, computing `winFn` (`none` = `COUNT(*)`, `some (fn, argCol)` = `fn(argCol)`)
  over each row's partition (`partCols.map r' == partCols.map r`), attaching the result as column
  `winAlias` while passing through all base columns of `tableName`. -/
  | windowAgg (tableName : String) (partCols : List String)
      (winFn : Option (AggFn × String)) (winAlias : String)

inductive From where
  | item (i : Item)
  | leftJoin (items : List Item) (on : Expr)

inductive Select where
  | mk (distinct : Bool) (items : List (Expr × String)) (froms : List From) (filter : List Expr)
      (groupBy : Option (List Expr)) (orderBy : List (Nat × SortDir × NullsOrder))
      (offset : Nat) (limit : Option Nat)
  /-- `UNION ALL` aligns by position and takes the names `names`. -/
  | unionAll (names : List String) (a b : Select)
end

abbrev Query := Select

def From.width : From → Nat
  | .item _ => 1
  | .leftJoin is _ => is.length

abbrev Level (α : Type) := List (Row α)
/-- Index 0 is the outermost query level; the current level is last. -/
abbrev Stack (α : Type) := List (Level α)
abbrev OutRow (α : Type) := List (String × Option α)

def nullRow : Row α := fun _ => none

def lookupCol (S : Stack α) (lvl pos : Nat) (c : String) : Option α :=
  match S[lvl]? with
  | some lv => match lv[pos]? with
    | some row => row c
    | none => none
  | none => none

def lookupCell (row : OutRow α) (name : String) : Option α :=
  match row.find? (·.1 == name) with
  | some p => p.2
  | none => none

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Stable ORDER BY over output columns given by ordinal. -/
def orderRows (keys : List (Nat × SortDir × NullsOrder)) (rows : List (OutRow α)) : List (OutRow α) :=
  sortBy (fun x y => cmpKeys (keys.map fun k => (k.2.1, k.2.2))
    (keys.map fun k => (x[k.1]?.bind (·.2))) (keys.map fun k => (y[k.1]?.bind (·.2))) == .lt) rows

def window (offset : Nat) (limit : Option Nat) (rows : List β) : List β :=
  match limit with
  | some n => (rows.drop offset).take n
  | none => rows.drop offset

/-- Semi-naive trail expansion of exact length `k` over relational tables `edges` and `targets`,
forbidding reuse of any edge whose `edgeId` appears in `usedIds`. -/
def recTrailStep (edges targets : List (Row α)) (near far edgeId targetKey : List String) :
    Nat → List (Option α) → List (List (Option α)) → List (Row α)
  | 0, _, _ => []
  | 1, curKey, usedIds =>
    edges.flatMap fun er =>
      let eid := edgeId.map er
      if keyEq curKey (near.map er) && !usedIds.contains eid then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map fun tr =>
          fun c => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none
      else []
  | k + 2, curKey, usedIds =>
    edges.flatMap fun er =>
      let eid := edgeId.map er
      if keyEq curKey (near.map er) && !usedIds.contains eid then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).flatMap fun tr =>
          recTrailStep edges targets near far edgeId targetKey (k + 1) (targetKey.map tr) (usedIds ++ [eid])
      else []

/-- Unbounded trail expansion (`minDepth .. edges.length`) matching PostgreSQL `WITH RECURSIVE`. -/
def evalRecTrail (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (minDepth : Nat) (srcKey : List (Option α)) (srcRow : OutRow α)
    (priorIds : List (List (Option α))) : List (Row α) :=
  if srcKey.any Option.isNone || srcKey.isEmpty then []
  else
    (List.range' minDepth (edges.length + 1 - minDepth)).flatMap fun k =>
      match k with
      | 0 => [lookupCell srcRow]
      | k' + 1 => recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds

/-- Unbounded trail expansion with pushed-down invariant key filters `(keyIdx, val)` applied
to the base case (`srcKey`), edge table (`near`), and target table (`targetKey`). When
`keyVals = []`, reduces definitionally to `evalRecTrail`. -/
def evalRecTrailKeyFiltered (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (minDepth : Nat) (srcKey : List (Option α)) (srcRow : OutRow α)
    (priorIds : List (List (Option α))) (keyVals : List (Nat × Option α)) : List (Row α) :=
  if keyVals.isEmpty then
    evalRecTrail edges targets near far edgeId targetKey minDepth srcKey srcRow priorIds
  else
    let baseOk := keyVals.all fun (idx, v) =>
      isTrue (cmpCell .eq (srcKey[idx]?.join) v)
    if !baseOk then []
    else
      let edges' := edges.filter fun er => keyVals.all fun (idx, v) =>
        match near[idx]? with
        | some ec => isTrue (cmpCell .eq (er ec) v)
        | none => true
      let targets' := targets.filter fun tr => keyVals.all fun (idx, v) =>
        match targetKey[idx]? with
        | some tc => isTrue (cmpCell .eq (tr tc) v)
        | none => true
      evalRecTrail edges' targets' near far edgeId targetKey minDepth srcKey srcRow priorIds

/-- One step of deduplicated (`UNION`) key-only reachability: given a frontier of
reached node keys, compute all 1-hop successor target keys and deduplicate. -/
def reachStep (edges targets : List (Row α)) (near far targetKey : List String)
    (frontier : List (List (Option α))) : List (List (Option α)) :=
  uniqueBy id (frontier ++ frontier.flatMap fun curKey =>
    edges.flatMap fun er =>
      if keyEq curKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map (targetKey.map)
      else [])

/-- Deduplicated (`UNION`) reachability seeded with the 1-hop neighbors of `srcKey`,
iterated `n` times. Starting one hop out handles `a = b` cycles faithfully. -/
def reachFromN (edges targets : List (Row α)) (near far targetKey : List String)
    (srcKey : List (Option α)) : Nat → List (List (Option α))
  | 0 =>
    uniqueBy id (edges.flatMap fun er =>
      if keyEq srcKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map (targetKey.map)
      else [])
  | n + 1 => reachStep edges targets near far targetKey
      (reachFromN edges targets near far targetKey srcKey n)

/-- A reached key as a row: column `"t." ++ c` holds the key component for `c`. -/
def reachRow (targetKey : List String) (key : List (Option α)) : Row α :=
  fun c => match (targetKey.zip key).find? (fun p => "t." ++ p.1 == c) with
    | some p => p.2
    | none => none

/-- Distinct keys reachable from `srcKey` in one or more steps (`Item.reach`). -/
def evalReach (edges targets : List (Row α)) (near far targetKey : List String)
    (srcKey : List (Option α)) : List (Row α) :=
  if srcKey.any Option.isNone || srcKey.isEmpty then []
  else (reachFromN edges targets near far targetKey srcKey edges.length).map (reachRow targetKey)

/-- One BFS step of keyed minimum-depth reachability: compute all 1-hop successor target
keys from already-reached keys, deduplicate, keep only keys not yet reached, and tag them
with `depth`. -/
def minDepthStep (edges targets : List (Row α)) (near far targetKey : List String)
    (depth : Nat) (reached : List (List (Option α) × Nat)) : List (List (Option α) × Nat) :=
  let seenKeys := reached.map Prod.fst
  let nextKeys := uniqueBy id (seenKeys.flatMap fun curKey =>
    edges.flatMap fun er =>
      if keyEq curKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map (targetKey.map)
      else [])
  let fresh := nextKeys.filter fun k => !seenKeys.contains k
  reached ++ fresh.map (·, depth)

/-- Keyed minimum-depth reachability seeded with the 1-hop neighbors of `srcKey` at depth 1,
iterated `n` times (reaching up to depth `n + 1`). -/
def minDepthFromN (edges targets : List (Row α)) (near far targetKey : List String)
    (srcKey : List (Option α)) : Nat → List (List (Option α) × Nat)
  | 0 =>
    let hop1 := uniqueBy id (edges.flatMap fun er =>
      if keyEq srcKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map (targetKey.map)
      else [])
    hop1.map (·, 1)
  | n + 1 => minDepthStep edges targets near far targetKey (n + 2)
      (minDepthFromN edges targets near far targetKey srcKey n)

/-- A reached key paired with its minimum depth as a row: `"_depth"` holds the hop count,
and `"t." ++ c` holds the key component for `c ∈ targetKey`. -/
def minDepthReachRow (targetKey : List String) (kd : List (Option α) × Nat) : Row α :=
  fun c => if c == "_depth" then some (Scalar.ofNat kd.2) else reachRow targetKey kd.1 c

/-- Distinct keys reachable from `srcKey` in one or more steps, each paired with its
shortest-path length `"_depth"` (`Item.minDepthReach`). -/
def evalMinDepthReach (edges targets : List (Row α)) (near far targetKey : List String)
    (srcKey : List (Option α)) : List (Row α) :=
  if srcKey.any Option.isNone || srcKey.isEmpty then []
  else (minDepthFromN edges targets near far targetKey srcKey edges.length).map
    (minDepthReachRow targetKey)

/-- Partitioned window aggregate scan (`Item.windowAgg`). -/
def evalWindowAgg (rows : List (Row α)) (partCols : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) : List (Row α) :=
  rows.map fun r =>
    let key := partCols.map r
    let part := rows.filter fun r' => partCols.map r' == key
    let wval : Option α :=
      match winFn with
      | none => some (Scalar.ofNat part.length)
      | some (fn, argCol) => aggCells fn (part.map fun r' => r' argCol)
    fun c => if c == winAlias then wval else r c

mutual
/-- An expression on stack `S` (current level last). `grp` is the group of
current-level rows that aggregates range over. -/
def evalExpr (db : Tables α) (S : Stack α) (grp : List (Level α)) : Expr → Option α
  | .col l p c => lookupCol S l p c
  | .lit v => Scalar.ofLit v
  | .cmp op a b => cmpCell op (evalExpr db S grp a) (evalExpr db S grp b)
  | .arith op a b => arithCell op (evalExpr db S grp a) (evalExpr db S grp b)
  | .and a b => andCell (evalExpr db S grp a) (evalExpr db S grp b)
  | .or a b => orCell (evalExpr db S grp a) (evalExpr db S grp b)
  | .not a => notCell (evalExpr db S grp a)
  | .isNull a => some (Scalar.ofBool (evalExpr db S grp a).isNone)
  | .isNotNull a => some (Scalar.ofBool (evalExpr db S grp a).isSome)
  | .caseWhen arms d => caseCell (evalArms db S grp arms) (evalExpr db S grp d)
  | .size a => sizeCell (evalExpr db S grp a)
  | .abs a => (evalExpr db S grp a).bind Scalar.abs
  | .strPred op a b => strPredCell (match op with
      | .startsWith => "startsWith" | .endsWith => "endsWith" | .contains => "contains")
      (evalExpr db S grp a) (evalExpr db S grp b)
  | .fn name xs => Scalar.evalFn name (evalValues db S grp xs)
  | .countStar => some (Scalar.ofNat grp.length)
  | .agg fn a => aggCells fn (grp.map fun lv => evalExpr db (S.dropLast ++ [lv]) [] a)
  | .exists q => some (Scalar.ofBool !(evalSelect db S q).isEmpty)
  | .sub q => match evalSelect db S q with
    | row :: _ => (row.head?).bind (·.2)
    | [] => none

  | .array xs => some (Scalar.nullableList (evalValues db S grp xs))

def evalValues (db : Tables α) (S : Stack α) (grp : List (Level α)) : List Expr → List (Option α)
  | [] => []
  | e :: es => evalExpr db S grp e :: evalValues db S grp es

def evalValueLists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    List (List Expr) → List (List (Option α))
  | [] => []
  | xs :: rest => evalValues db S grp xs :: evalValueLists db S grp rest

def evalNamedExprs (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    List (String × Expr) → OutRow α
  | [] => []
  | (n, e) :: rest => (n, evalExpr db S grp e) :: evalNamedExprs db S grp rest

def evalKeyFilters (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    List (Nat × Expr) → List (Nat × Option α)
  | [] => []
  | (idx, e) :: rest => (idx, evalExpr db S grp e) :: evalKeyFilters db S grp rest

def evalArms (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    List (Expr × Expr) → List (Option α × Option α)
  | [] => []
  | (c, v) :: rest => (evalExpr db S grp c, evalExpr db S grp v) :: evalArms db S grp rest

def evalItems (db : Tables α) (S : Stack α) (grp : List (Level α)) : List (Expr × String) → OutRow α
  | [] => []
  | (e, n) :: rest => (n, evalExpr db S grp e) :: evalItems db S grp rest

def evalKeys (db : Tables α) (S : Stack α) : List Expr → List (Option α)
  | [] => []
  | e :: rest => evalExpr db S [] e :: evalKeys db S rest

def holdsAll (db : Tables α) (S : Stack α) : List Expr → Bool
  | [] => true
  | e :: rest => isTrue (evalExpr db S [] e) && holdsAll db S rest

/-- Rows of one FROM item; `lv` is the current level built so far. -/
def evalItem (db : Tables α) (S : Stack α) (lv : Level α) : Item → List (Row α)
  | .unnest e =>
    ((evalExpr db (S ++ [lv]) [] e).toList.flatMap Scalar.elements).map
      (fun v c => if c = "value" then v else none)
  | .table n => db n
  | .derived q => (evalSelect db S q).map lookupCell
  | .lateral q => (evalSelect db (S ++ [lv]) q).map lookupCell
  | .recTrail et near far eid tt tk _ minD sk sc prior kf =>
    evalRecTrailKeyFiltered (db et) (db tt) near far eid tk minD
      (evalValues db (S ++ [lv]) [] sk)
      (evalNamedExprs db (S ++ [lv]) [] sc)
      (evalValueLists db (S ++ [lv]) [] prior)
      (evalKeyFilters db (S ++ [lv]) [] kf)
  | .magicRecTrail seed et near far eid tt tk _ minD kf =>
    let seedKeys : List (List (Option α)) :=
      (evalSelect db S seed).map fun row =>
        (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)
    let kvs := evalKeyFilters db S [] kf
    seedKeys.flatMap fun sk =>
      (evalRecTrailKeyFiltered (db et) (db tt) near far eid tk minD sk [] [] kvs).map fun row =>
        fun c =>
          match (List.range tk.length).find? (fun i => c == "__mk" ++ toString i) with
          | some i => sk[i]?.join
          | none => row c
  | .reach et near far tt tk sk =>
    evalReach (db et) (db tt) near far tk (evalValues db (S ++ [lv]) [] sk)
  | .minDepthReach et near far tt tk sk =>
    evalMinDepthReach (db et) (db tt) near far tk (evalValues db (S ++ [lv]) [] sk)
  | .windowAgg tbl partCols winFn winAlias =>
    evalWindowAgg (db tbl) partCols winFn winAlias

def crossItems (db : Tables α) (S : Stack α) : List Item → List (Level α) → List (Level α)
  | [], acc => acc
  | i :: is, acc => crossItems db S is (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row])

/-- FROM evaluation; `S` holds the enclosing levels. -/
def evalFroms (db : Tables α) (S : Stack α) : List From → List (Level α) → List (Level α)
  | [], acc => acc
  | .item i :: rest, acc =>
    evalFroms db S rest (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row])
  | .leftJoin is on :: rest, acc =>
    evalFroms db S rest (acc.flatMap fun lv =>
      let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
      if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)

/-- A query with enclosing levels `S`. -/
def evalSelect (db : Tables α) (S : Stack α) : Select → List (OutRow α)
  | .mk d items froms filter grp ord off lim =>
    let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
    let groups : List (Level α × List (Level α)) := match grp with
      | none => kept.map fun lv => (lv, [lv])
      | some [] => [(kept.headD [], kept)]
      | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)
    let out := groups.map fun p => evalItems db (S ++ [p.1]) p.2 items
    let out := if d then uniqueBy id out else out
    window off lim (orderRows ord out)
  | .unionAll names a b =>
    (evalSelect db S a).map (fun row => names.zip (row.map (·.2))) ++
      (evalSelect db S b).map fun row => names.zip (row.map (·.2))
end

theorem evalKeys_eq_evalValues (db : Tables α) (S : Stack α) :
    ∀ ks : List Expr, evalKeys db S ks = evalValues db S [] ks
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (evalKeys_eq_evalValues db S rest)

theorem holdsAll_eq_evalValues (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S fs = (evalValues db S [] fs).all isTrue
  | [] => rfl
  | _ :: rest => by simp [holdsAll, evalValues, holdsAll_eq_evalValues db S rest]

def evalQuery (db : Tables α) (q : Query) : List (OutRow α) := evalSelect db [] q

omit [DecidableEq α] in
theorem orderRows_nil (rows : List (OutRow α)) : orderRows [] rows = rows :=
  sortBy_never rows

theorem evalFroms_append (db : Tables α) (S : Stack α) :
    ∀ (fs gs : List From) (acc : List (Level α)),
      evalFroms db S (fs ++ gs) acc = evalFroms db S gs (evalFroms db S fs acc)
  | [], _, _ => rfl
  | .item _ :: rest, gs, acc => by simp only [List.cons_append, evalFroms]; exact evalFroms_append db S rest gs _
  | .leftJoin _ _ :: rest, gs, acc => by simp only [List.cons_append, evalFroms]; exact evalFroms_append db S rest gs _

theorem crossItems_flatMap (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S is acc = acc.flatMap fun lv => crossItems db S is [lv]
  | [], acc => by simp [crossItems]
  | i :: rest, acc => by
    simp only [crossItems]
    rw [crossItems_flatMap db S rest, List.flatMap_assoc]
    exact congrArg List.flatten (List.map_congr_left fun lv _ => by rw [crossItems_flatMap db S rest]; simp)

theorem evalFroms_flatMap (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S fs acc = acc.flatMap fun lv => evalFroms db S fs [lv]
  | [], acc => by simp [evalFroms]
  | .item i :: rest, acc => by
    simp only [evalFroms]
    rw [evalFroms_flatMap db S rest, List.flatMap_assoc]
    exact congrArg List.flatten (List.map_congr_left fun lv _ => by rw [evalFroms_flatMap db S rest (List.flatMap _ [lv])]; simp)
  | .leftJoin is on :: rest, acc => by
    simp only [evalFroms]
    rw [evalFroms_flatMap db S rest, List.flatMap_assoc]
    exact congrArg List.flatten (List.map_congr_left fun lv _ => by rw [evalFroms_flatMap db S rest (List.flatMap _ [lv])]; simp)

def width (fs : List From) : Nat := (fs.map From.width).sum

theorem width_append (fs gs : List From) : width (fs ++ gs) = width fs + width gs := by
  induction fs with
  | nil => simp [width]
  | cons f fs ih => simp [width] at ih ⊢; omega

theorem evalFroms_flatMap_fn (db : Tables α) (S : Stack α) (fs : List From)
    {β : Type} (xs : List β) (f : β → List (Level α)) :
    evalFroms db S fs (xs.flatMap f) = xs.flatMap (fun x => evalFroms db S fs (f x)) := by
  rw [evalFroms_flatMap, List.flatMap_assoc]
  exact congrArg List.flatten (List.map_congr_left fun x _ => (evalFroms_flatMap db S fs (f x)).symm)

theorem crossItems_prefix (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (lv lv' : Level α), lv' ∈ crossItems db S is [lv] →
      ∃ ext, lv' = lv ++ ext ∧ ext.length = is.length
  | [], lv, lv', h => by simp [crossItems] at h; exact ⟨[], by simp [h], rfl⟩
  | i :: rest, lv, lv', h => by
    simp only [crossItems] at h
    rw [crossItems_flatMap] at h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hx
    obtain ⟨row, _, rfl⟩ := hx
    obtain ⟨ext, rfl, hl⟩ := crossItems_prefix db S rest _ _ h
    exact ⟨row :: ext, by simp, by simp [hl]⟩

theorem evalFroms_prefix (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (lv lv' : Level α), lv' ∈ evalFroms db S fs [lv] →
      ∃ ext, lv' = lv ++ ext ∧ ext.length = width fs
  | [], lv, lv', h => by simp [evalFroms] at h; exact ⟨[], by simp [h], by simp [width]⟩
  | .item i :: rest, lv, lv', h => by
    simp only [evalFroms] at h
    rw [evalFroms_flatMap] at h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hx
    obtain ⟨row, _, rfl⟩ := hx
    obtain ⟨ext, rfl, hl⟩ := evalFroms_prefix db S rest _ _ h
    refine ⟨row :: ext, by simp, ?_⟩
    simp [width, From.width, hl]; omega
  | .leftJoin is on :: rest, lv, lv', h => by
    simp only [evalFroms] at h
    rw [evalFroms_flatMap] at h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    obtain ⟨ext, rfl, hl⟩ := evalFroms_prefix db S rest _ _ h
    have hx' : ∃ e1, x = lv ++ e1 ∧ e1.length = is.length := by
      split at hx
      · simp at hx; exact ⟨_, hx, by simp⟩
      · exact crossItems_prefix db S is lv x (List.mem_filter.mp hx).1
    obtain ⟨e1, rfl, h1⟩ := hx'
    refine ⟨e1 ++ ext, by simp, ?_⟩
    simp [width, From.width, hl, h1]

theorem evalFroms_prefix_acc (db : Tables α) (S : Stack α) (fs : List From) (acc : List (Level α))
    (r : Level α) (hr : r ∈ evalFroms db S fs acc) :
    ∃ a ∈ acc, ∃ ext, r = a ++ ext ∧ ext.length = width fs := by
  rw [evalFroms_flatMap] at hr
  obtain ⟨a, ha, hres⟩ := List.mem_flatMap.mp hr
  obtain ⟨ext, hEq, hlen⟩ := evalFroms_prefix db S fs a r hres
  exact ⟨a, ha, ext, hEq, hlen⟩

theorem evalFroms_width_eq (db : Tables α) (S : Stack α) (fs : List From) (pos : Nat)
    (acc : List (Level α)) (hacc : ∀ lv ∈ acc, lv.length = pos)
    (lv : Level α) (h : lv ∈ evalFroms db S fs acc) : lv.length = pos + width fs := by
  obtain ⟨pre, hpre, ext, rfl, hlen⟩ := evalFroms_prefix_acc db S fs acc lv h
  rw [List.length_append, hacc pre hpre, hlen]

theorem evalFroms_items (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)), evalFroms db S (is.map .item) acc = crossItems db S is acc
  | [], _ => rfl
  | _ :: rest, acc => by simp only [List.map_cons, evalFroms, crossItems]; exact evalFroms_items db S rest _

theorem holdsAll_append (db : Tables α) (T : Stack α) (cs ds : List Expr) :
    holdsAll db T (cs ++ ds) = (holdsAll db T cs && holdsAll db T ds) := by
  induction cs with
  | nil => simp [holdsAll]
  | cons c cs ih => simp [holdsAll, ih, Bool.and_assoc]

theorem holdsAll_single (db : Tables α) (T : Stack α) (e : Expr) :
    holdsAll db T [e] = isTrue (evalExpr db T [] e) := by simp [holdsAll]

theorem holdsAll_all (db : Tables α) (T : Stack α) :
    ∀ es : List Expr, holdsAll db T es = es.all fun e => isTrue (evalExpr db T [] e)
  | [] => rfl
  | _ :: rest => by simp [holdsAll, holdsAll_all db T rest]

theorem evalItems_eq (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ items : List (Expr × String), evalItems db T grp items = items.map fun q => (q.2, evalExpr db T grp q.1)
  | [] => rfl
  | (_, _) :: rest => by simp [evalItems, evalItems_eq db T grp rest]

theorem evalItems_map_fst (db : Tables α) (T : Stack α) (g : List (Level α)) (its : List (Expr × String)) :
    (evalItems db T g its).map Prod.fst = its.map Prod.snd := by
  simp [evalItems_eq]

theorem evalItems_snd (db : Tables α) (T : Stack α) (grp : List (Level α)) (items : List (Expr × String)) :
    (evalItems db T grp items).map (·.2) = items.map fun it => evalExpr db T grp it.1 := by
  simp [evalItems_eq]

theorem evalKeys_map (db : Tables α) (T : Stack α) :
    ∀ ks : List Expr, evalKeys db T ks = ks.map (evalExpr db T [])
  | [] => rfl
  | _ :: rest => by simp [evalKeys, evalKeys_map db T rest]

omit [Scalar α] [DecidableEq α] in
theorem lookupCell_append_eq (xs ys : OutRow α) (nm : String)
    (h : ∀ p ∈ xs, p.1 ≠ nm) : lookupCell (xs ++ ys) nm = lookupCell ys nm := by
  unfold lookupCell
  rw [List.find?_append, List.find?_eq_none.mpr (fun x hx => by simpa using h x hx)]
  rfl

omit [Scalar α] [DecidableEq α] in
theorem lookupCell_nodup_mem :
    ∀ {xs : OutRow α} {nm : String} {v : Option α},
      (xs.map Prod.fst).Nodup → (nm, v) ∈ xs → lookupCell xs nm = v
  | [], _, _, _, h => by cases h
  | (k, w) :: rest, nm, v, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · cases h; simp [lookupCell]
    · have hne : k ≠ nm := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(nm, v), h, rfl⟩)
      simp only [lookupCell, List.find?_cons]
      have hbeq : (k == nm) = false := by simp [hne]
      rw [hbeq]
      exact lookupCell_nodup_mem hnd.2 h

end

def Select.outputNames : Select → List String
  | .mk _ items .. => items.map Prod.snd
  | .unionAll names .. => names

end CypherLean.Sql
