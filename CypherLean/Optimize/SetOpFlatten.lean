import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.EmptyUnionElim

/-!
# Verified `UNION ALL` Normalization & Flattening (`merge.setop-flatten`)

Bottom-up normalization of `Select.unionAll` nodes across the entire SQL IR
(including subqueries, derived tables, `LATERAL`, and `EXISTS`):

1. **Empty branch elimination**:
   If `a` is provably empty (`isKnownEmpty a = true`), `b.outputNames == names`, and
   `branchesMatchArity b = true`, collapses `Select.unionAll names a b` to `b`
   (and symmetrically when `b` is provably empty).
2. **Right-nested `UNION ALL` flattening / re-association**:
   Re-associates right-nested `Select.unionAll names a (.unionAll names2 b c)`
   (whenever `names.length ≤ names2.length`) into a left-deep spine
   `Select.unionAll names (.unionAll names a b) c`, preserving exact row order
   and output names.
3. **Redundant `UNION ALL` relabeling**:
   Relabels left-nested `.unionAll innerNames x y` under an outer `names`
   (whenever `names.length ≤ innerNames.length`) so the entire left-deep spine
   shares the outer column names cleanly.

Preserves `evalQuery db` row-for-row (`setOpFlatten_sound`) and exact output
column names (`setOpFlatten_outputNames`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-- Relabel a left-nested `UNION ALL` spine to use the outer column names `names`
whenever `names.length ≤ innerNames.length`. -/
def relabelUnionLeft (names : List String) : Select → Select
  | .unionAll innerNames x y =>
    if names.length ≤ innerNames.length then
      .unionAll names (relabelUnionLeft names x) (relabelUnionLeft names y)
    else
      .unionAll innerNames x y
  | q => q

/-- Re-associate right-nested `UNION ALL` trees into a left-deep spine with outer names `names`. -/
def reassocUnionAll (names : List String) (a : Select) : Select → Select
  | .unionAll names2 b c =>
    if names.length ≤ names2.length then
      reassocUnionAll names (reassocUnionAll names a b) c
    else
      .unionAll names a (.unionAll names2 b c)
  | b => .unionAll names a b

/-- Local `merge.setop-flatten` rewrite on `Select.unionAll names a b`. -/
def flattenUnionAll (names : List String) (a b : Select) : Select :=
  if isKnownEmpty a && b.outputNames == names && branchesMatchArity b then b
  else if isKnownEmpty b && a.outputNames == names && branchesMatchArity a then a
  else reassocUnionAll names (relabelUnionLeft names a) b

mutual
def Expr.setOpFlatten : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op a.setOpFlatten b.setOpFlatten
  | .arith op a b => .arith op a.setOpFlatten b.setOpFlatten
  | .and a b => .and a.setOpFlatten b.setOpFlatten
  | .or a b => .or a.setOpFlatten b.setOpFlatten
  | .strPred op a b => .strPred op a.setOpFlatten b.setOpFlatten
  | .not a => .not a.setOpFlatten
  | .isNull a => .isNull a.setOpFlatten
  | .isNotNull a => .isNotNull a.setOpFlatten
  | .size a => .size a.setOpFlatten
  | .abs a => .abs a.setOpFlatten
  | .agg fn a => .agg fn a.setOpFlatten
  | .caseWhen arms e => .caseWhen (armsSetOpFlatten arms) e.setOpFlatten
  | .array xs => .array (exprsSetOpFlatten xs)
  | .fn n xs => .fn n (exprsSetOpFlatten xs)
  | .exists q => .exists q.setOpFlatten
  | .sub q => .sub q.setOpFlatten

def armsSetOpFlatten : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.setOpFlatten, v.setOpFlatten) :: armsSetOpFlatten rest

def exprsSetOpFlatten : List Expr → List Expr
  | [] => []
  | e :: rest => e.setOpFlatten :: exprsSetOpFlatten rest

def exprListsSetOpFlatten : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsSetOpFlatten xs :: exprListsSetOpFlatten rest

def namedExprsSetOpFlatten : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.setOpFlatten) :: namedExprsSetOpFlatten rest

def keyFiltersSetOpFlatten : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.setOpFlatten) :: keyFiltersSetOpFlatten rest

def itemsSetOpFlatten : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.setOpFlatten, n) :: itemsSetOpFlatten rest

def Item.setOpFlatten : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived q.setOpFlatten
  | .lateral q => .lateral q.setOpFlatten
  | .unnest e => .unnest e.setOpFlatten
  | .reach et near far tt tk sk => .reach et near far tt tk (exprsSetOpFlatten sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (exprsSetOpFlatten sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsSetOpFlatten sk) (namedExprsSetOpFlatten sc) (exprListsSetOpFlatten prior) (keyFiltersSetOpFlatten kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail seed.setOpFlatten et near far eid tt tk tc md (keyFiltersSetOpFlatten kf)

def itemListSetOpFlatten : List Item → List Item
  | [] => []
  | i :: rest => i.setOpFlatten :: itemListSetOpFlatten rest

def fromsSetOpFlatten : List From → List From
  | [] => []
  | .item i :: rest => .item i.setOpFlatten :: fromsSetOpFlatten rest
  | .leftJoin is on :: rest => .leftJoin (itemListSetOpFlatten is) on.setOpFlatten :: fromsSetOpFlatten rest

def optExprsSetOpFlatten : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsSetOpFlatten ks)

def Select.setOpFlatten : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (itemsSetOpFlatten items) (fromsSetOpFlatten froms)
      (exprsSetOpFlatten filter) (optExprsSetOpFlatten grp) ord off lim
  | .unionAll names a b =>
    flattenUnionAll names a.setOpFlatten b.setOpFlatten
end

/-- **`setOpFlatten`** (`merge.setop-flatten`): bottom-up `UNION ALL` normalization and flattening. -/
def setOpFlatten (q : Query) : Query := q.setOpFlatten

private theorem itemsSetOpFlatten_names :
    ∀ its : List (Expr × String), (itemsSetOpFlatten its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsSetOpFlatten, itemsSetOpFlatten_names rest]

private theorem itemListSetOpFlatten_map_nullRow {α : Type} :
    ∀ is : List Item,
      (itemListSetOpFlatten is).map (fun _ => nullRow (α := α)) = is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [itemListSetOpFlatten, itemListSetOpFlatten_map_nullRow rest]

theorem reassocUnionAll_outputNames (names : List String) :
    ∀ (a b : Select), (reassocUnionAll names a b).outputNames = names
  | _, .mk .. => rfl
  | a, .unionAll names2 b c => by
    simp only [reassocUnionAll]
    split
    · exact reassocUnionAll_outputNames names (reassocUnionAll names a b) c
    · rfl

theorem flattenUnionAll_outputNames (names : List String) (a b : Select) :
    (flattenUnionAll names a b).outputNames = names := by
  unfold flattenUnionAll
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    · exact reassocUnionAll_outputNames names (relabelUnionLeft names a) b

theorem Select.setOpFlatten_outputNames : ∀ q : Select, q.setOpFlatten.outputNames = q.outputNames
  | .mk .. => by simp [Select.setOpFlatten, Select.outputNames, itemsSetOpFlatten_names]
  | .unionAll names a b => by
    rw [Select.setOpFlatten, flattenUnionAll_outputNames]; rfl

theorem setOpFlatten_outputNames (q : Query) : (setOpFlatten q).outputNames = q.outputNames :=
  q.setOpFlatten_outputNames

section SetOpFlattenSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem zip_map_snd_zip {β γ : Type} :
    ∀ (ns₁ ns₂ : List β) (vs : List γ), ns₁.length ≤ ns₂.length →
      ns₁.zip ((ns₂.zip vs).map Prod.snd) = ns₁.zip vs
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, [], _ => rfl
  | n₁ :: ns₁, _ :: ns₂, v :: vs, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp only [List.zip_cons_cons, List.map_cons, zip_map_snd_zip ns₁ ns₂ vs h]

private theorem map_relabel_relabel (ns₁ ns₂ : List String) (h : ns₁.length ≤ ns₂.length)
    (rows : List (OutRow α)) :
    (rows.map fun row => ns₂.zip (row.map Prod.snd)).map (fun row => ns₁.zip (row.map Prod.snd)) =
      rows.map fun row => ns₁.zip (row.map Prod.snd) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro row _
  exact zip_map_snd_zip ns₁ ns₂ (row.map Prod.snd) h

private theorem evalSelect_relabelUnionLeft (db : Tables α) (S : Stack α) (names : List String) :
    ∀ q : Select,
      (evalSelect db S (relabelUnionLeft names q)).map (fun row => names.zip (row.map Prod.snd)) =
        (evalSelect db S q).map (fun row => names.zip (row.map Prod.snd))
  | .mk .. => rfl
  | .unionAll innerNames x y => by
    simp only [relabelUnionLeft]
    split
    · rename_i h
      simp only [evalSelect, List.map_append]
      rw [map_relabel_relabel names names (Nat.le_refl _),
        map_relabel_relabel names names (Nat.le_refl _),
        map_relabel_relabel names innerNames h,
        map_relabel_relabel names innerNames h,
        evalSelect_relabelUnionLeft db S names x,
        evalSelect_relabelUnionLeft db S names y]
    · rfl

private theorem evalSelect_reassocUnionAll (db : Tables α) (S : Stack α) (names : List String) :
    ∀ (b a : Select),
      evalSelect db S (reassocUnionAll names a b) =
        (evalSelect db S a).map (fun row => names.zip (row.map Prod.snd)) ++
          (evalSelect db S b).map (fun row => names.zip (row.map Prod.snd))
  | .mk .., a => rfl
  | .unionAll names2 x y, a => by
    simp only [reassocUnionAll]
    split
    · rename_i h
      rw [evalSelect_reassocUnionAll db S names y (reassocUnionAll names a x),
        evalSelect_reassocUnionAll db S names x a]
      simp only [evalSelect, List.map_append]
      rw [map_relabel_relabel names names (Nat.le_refl _),
        map_relabel_relabel names names (Nat.le_refl _),
        map_relabel_relabel names names2 h,
        map_relabel_relabel names names2 h,
        List.append_assoc]
    · rfl

theorem flattenUnionAll_sound (db : Tables α) (S : Stack α) (names : List String) (a b : Select) :
    evalSelect db S (flattenUnionAll names a b) = evalSelect db S (.unionAll names a b) := by
  unfold flattenUnionAll
  split
  · rename_i h
    have he := emptyPruneSelect_sound db S (.unionAll names a b)
    simp only [emptyPruneSelect, h, ↓reduceIte] at he
    exact he
  · rename_i h1
    split
    · rename_i h2
      have he := emptyPruneSelect_sound db S (.unionAll names a b)
      simp only [emptyPruneSelect, h1, h2, ↓reduceIte] at he
      exact he
    · rw [evalSelect_reassocUnionAll, evalSelect_relabelUnionLeft]; rfl

mutual
theorem evalExpr_setOpFlatten (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp e.setOpFlatten = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [Expr.setOpFlatten, evalExpr,
      evalExpr_setOpFlatten db S grp a, evalExpr_setOpFlatten db S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [Expr.setOpFlatten, evalExpr, evalExpr_setOpFlatten db S grp a]
  | .caseWhen arms e => by
    simp only [Expr.setOpFlatten, evalExpr,
      evalArms_setOpFlatten db S grp arms, evalExpr_setOpFlatten db S grp e]
  | .array xs | .fn _ xs => by
    simp only [Expr.setOpFlatten, evalExpr, evalValues_setOpFlatten db S grp xs]
  | .agg fn a => by
    simp only [Expr.setOpFlatten, evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => evalExpr_setOpFlatten db (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [Expr.setOpFlatten, evalExpr, evalSelect_setOpFlatten db S q]
  | .sub q => by
    simp only [Expr.setOpFlatten, evalExpr, evalSelect_setOpFlatten db S q]

theorem evalArms_setOpFlatten (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (armsSetOpFlatten arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [armsSetOpFlatten, evalArms, evalExpr_setOpFlatten db S grp c,
      evalExpr_setOpFlatten db S grp v, evalArms_setOpFlatten db S grp rest]

theorem evalValues_setOpFlatten (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (exprsSetOpFlatten xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [exprsSetOpFlatten, evalValues, evalExpr_setOpFlatten db S grp e,
      evalValues_setOpFlatten db S grp rest]

theorem evalValueLists_setOpFlatten (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (exprListsSetOpFlatten xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [exprListsSetOpFlatten, evalValueLists, evalValues_setOpFlatten db S grp xs,
      evalValueLists_setOpFlatten db S grp rest]

theorem evalNamedExprs_setOpFlatten (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (namedExprsSetOpFlatten xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [namedExprsSetOpFlatten, evalNamedExprs, evalExpr_setOpFlatten db S grp e,
      evalNamedExprs_setOpFlatten db S grp rest]

theorem evalKeyFilters_setOpFlatten (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (keyFiltersSetOpFlatten kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [keyFiltersSetOpFlatten, evalKeyFilters, evalExpr_setOpFlatten db S grp e,
      evalKeyFilters_setOpFlatten db S grp rest]

theorem evalItems_setOpFlatten (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String),
      evalItems db S grp (itemsSetOpFlatten its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [itemsSetOpFlatten, evalItems, evalExpr_setOpFlatten db S grp e,
      evalItems_setOpFlatten db S grp rest]

theorem evalItem_setOpFlatten (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur it.setOpFlatten = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [Item.setOpFlatten, evalItem, evalSelect_setOpFlatten db S q]
  | .lateral q => by simp only [Item.setOpFlatten, evalItem, evalSelect_setOpFlatten db (S ++ [cur]) q]
  | .unnest e => by simp only [Item.setOpFlatten, evalItem, evalExpr_setOpFlatten db (S ++ [cur]) [] e]
  | .reach .. => by simp only [Item.setOpFlatten, evalItem, evalValues_setOpFlatten db (S ++ [cur]) [] _]
  | .minDepthReach .. => by simp only [Item.setOpFlatten, evalItem, evalValues_setOpFlatten db (S ++ [cur]) [] _]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [Item.setOpFlatten, evalItem,
      evalValues_setOpFlatten db (S ++ [cur]) [] sk,
      evalNamedExprs_setOpFlatten db (S ++ [cur]) [] sc,
      evalValueLists_setOpFlatten db (S ++ [cur]) [] prior,
      evalKeyFilters_setOpFlatten db (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [Item.setOpFlatten, evalItem,
      evalSelect_setOpFlatten db S seed,
      evalKeyFilters_setOpFlatten db S [] kf]

theorem crossItems_setOpFlatten (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (itemListSetOpFlatten is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [itemListSetOpFlatten, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.setOpFlatten).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_setOpFlatten db S lv i]
    rw [hstep]
    exact crossItems_setOpFlatten db S rest _

theorem evalFroms_setOpFlatten (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (fromsSetOpFlatten fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [fromsSetOpFlatten, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.setOpFlatten).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_setOpFlatten db S lv i]
    rw [hstep]
    exact evalFroms_setOpFlatten db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsSetOpFlatten, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (itemListSetOpFlatten is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on.setOpFlatten)
          if ms.isEmpty then [lv ++ (itemListSetOpFlatten is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_setOpFlatten db S is [lv], itemListSetOpFlatten_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on.setOpFlatten)) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => congrArg isTrue (evalExpr_setOpFlatten db (S ++ [lv']) [] on)
      rw [hfilt]
    rw [hstep]
    exact evalFroms_setOpFlatten db S rest _

theorem evalSelect_setOpFlatten (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S q.setOpFlatten = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    rw [Select.setOpFlatten]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_setOpFlatten db S froms [[]]]
      apply List.filter_congr; intro cur _
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues, evalValues_setOpFlatten db (S ++ [cur]) [] filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [optExprsSetOpFlatten, exprsSetOpFlatten]
          have hkeys : (fun cur => evalKeys db (S ++ [cur]) (k.setOpFlatten :: exprsSetOpFlatten ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_setOpFlatten db (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_setOpFlatten db (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    rw [Select.setOpFlatten, flattenUnionAll_sound]
    simp only [evalSelect, evalSelect_setOpFlatten db S a, evalSelect_setOpFlatten db S b]
end

theorem setOpFlatten_sound (db : Tables α) (q : Query) :
    evalQuery db (setOpFlatten q) = evalQuery db q :=
  evalSelect_setOpFlatten db [] q

end SetOpFlattenSound

end CypherLean.Sql
