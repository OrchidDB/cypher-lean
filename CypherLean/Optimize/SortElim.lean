import CypherLean.Sql
import CypherLean.Sql.Traverse

/-!
# Verified Sort Key Reduction (`sort.key-reduce`) & Redundant Sort Elimination (`sort.elim`)

Two verified passes over the SQL IR, sound for every `[Scalar α] [DecidableEq α]`:

1. **`sortKeyReduce`** (`sort.key-reduce`):
   In every `Select.mk`, reduces the `ORDER BY` key list by dropping:
   - any key `(idx, _, _)` whose ordinal is out of bounds (`items[idx]? = none`) or
     projects a `.lit .null` literal (every row has `none`, so `cmpKey` always returns `.eq`);
   - any duplicate key `(idx, dir, _)` whose `(idx, dir)` pair already appeared earlier
     (if the earlier key tied with `.eq`, the same `(idx, dir)` ties with `.eq` regardless
     of `NullsOrder`).

2. **`sortElim`** (`sort.elim`):
   Bottom-up pass combining `sortKeyReduce` with redundant `ORDER BY` elimination:
   - drops `ORDER BY` on a single-row global aggregate (`groupBy = some []`);
   - drops `ORDER BY` when `limit = some 0`;
   - drops `ORDER BY` inside `EXISTS (SELECT ... OFFSET 0 LIMIT lim)` whenever `lim ≠ some 0`
     (including through nested `UNION ALL` inside `EXISTS`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Part 1: Sort key reduction (`sort.key-reduce`) -/

/-- Whether output column `idx` is out of bounds or always evaluates to SQL `NULL`. -/
def isNullLitOrOob (items : List (Expr × String)) (idx : Nat) : Bool :=
  match items[idx]? with
  | none => true
  | some (.lit .null, _) => true
  | some _ => false

/-- Remove always-`NULL` / out-of-bounds keys and duplicate `(idx, dir)` keys from `ORDER BY`. -/
def reduceSortKeysAux (items : List (Expr × String)) (seen : List (Nat × SortDir)) :
    List (Nat × SortDir × NullsOrder) → List (Nat × SortDir × NullsOrder)
  | [] => []
  | (idx, dir, nulls) :: rest =>
    if isNullLitOrOob items idx || seen.contains (idx, dir) then
      reduceSortKeysAux items seen rest
    else
      (idx, dir, nulls) :: reduceSortKeysAux items ((idx, dir) :: seen) rest

/-- Reduce the `ORDER BY` key list of a `SELECT` with projection list `items`. -/
def reduceSortKeys (items : List (Expr × String)) (ord : List (Nat × SortDir × NullsOrder)) :
    List (Nat × SortDir × NullsOrder) :=
  reduceSortKeysAux items [] ord

/-- Local `sort.key-reduce` rewrite on a single `Select`. -/
def sortKeyReduceSelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms filter grp (reduceSortKeys items ord) off lim
  | .unionAll names a b => .unionAll names a b

/-- **`sortKeyReduce`** (`sort.key-reduce`): bottom-up sort key reduction. -/
def sortKeyReduce (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) sortKeyReduceSelect 0

theorem sortKeyReduceSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (sortKeyReduceSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem sortKeyReduce_outputNames (q : Query) :
    (sortKeyReduce q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ sortKeyReduceSelect_outputNames 0 q

section SortKeyReduceSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem insertBy_congr {γ : Type} {lt₁ lt₂ : γ → γ → Bool} {x : γ} {l : List γ}
    (h : ∀ y ∈ l, lt₁ x y = lt₂ x y) : insertBy lt₁ x l = insertBy lt₂ x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertBy, h y (List.mem_cons_self ..)]
    split
    · rfl
    · exact congrArg (y :: ·) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem sortBy_congr {γ : Type} {lt₁ lt₂ : γ → γ → Bool} {l : List γ}
    (h : ∀ x ∈ l, ∀ y ∈ l, lt₁ x y = lt₂ x y) : sortBy lt₁ l = sortBy lt₂ l := by
  suffices ∀ (xs acc : List γ),
      (∀ x ∈ xs, ∀ y ∈ acc, lt₁ x y = lt₂ x y) →
      (∀ x ∈ xs, ∀ y ∈ xs, lt₁ x y = lt₂ x y) →
      xs.foldl (fun a x => insertBy lt₁ x a) acc = xs.foldl (fun a x => insertBy lt₂ x a) acc by
    exact this l [] (fun _ _ _ hy => by cases hy) h
  intro xs
  induction xs with
  | nil => intro _ _ _; rfl
  | cons x rest ih =>
    intro acc hxa hxx
    simp only [List.foldl_cons]
    rw [insertBy_congr (fun y hy => hxa x (List.mem_cons_self ..) y hy)]
    apply ih
    · intro a ha b hb
      rcases mem_insertBy.mp hb with rfl | hb'
      · exact hxx a (List.mem_cons_of_mem _ ha) _ List.mem_cons_self
      · exact hxa a (List.mem_cons_of_mem _ ha) b hb'
    · intro a ha b hb
      exact hxx a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

private theorem cmpKey_eq_of_eq_dir {dir : SortDir} {n₁ n₂ : NullsOrder}
    {a b : Option α} (h : cmpKey dir n₁ a b = .eq) : cmpKey dir n₂ a b = .eq := by
  cases a <;> cases b <;> cases n₁ <;> cases n₂ <;> simp [cmpKey] at h ⊢ <;> exact h

private theorem evalItems_getElem?_nullLitOrOob (db : Tables α) (S : Stack α)
    (grp : List (Level α)) (items : List (Expr × String)) (idx : Nat)
    (h : isNullLitOrOob items idx = true) :
    (evalItems db S grp items)[idx]?.bind (·.2) = none := by
  rw [evalItems_eq, List.getElem?_map]
  unfold isNullLitOrOob at h
  cases hget : items[idx]? with
  | none => rfl
  | some p =>
    rw [hget] at h
    rcases p with ⟨e, n⟩
    cases e with
    | lit v =>
      cases v with
      | null => simp [evalExpr, Scalar.ofLit_null]
      | _ => simp at h
    | _ => simp at h

private theorem cmpKeys_reduceSortKeysAux (items : List (Expr × String)) (x y : OutRow α)
    (hnull : ∀ idx, isNullLitOrOob items idx = true →
      x[idx]?.bind (·.2) = none ∧ y[idx]?.bind (·.2) = none) :
    ∀ (ord : List (Nat × SortDir × NullsOrder)) (seen : List (Nat × SortDir)),
      (∀ p ∈ seen, ∃ n : NullsOrder, cmpKey p.2 n (x[p.1]?.bind (·.2)) (y[p.1]?.bind (·.2)) = .eq) →
      cmpKeys ((reduceSortKeysAux items seen ord).map fun k => (k.2.1, k.2.2))
        ((reduceSortKeysAux items seen ord).map fun k => x[k.1]?.bind (·.2))
        ((reduceSortKeysAux items seen ord).map fun k => y[k.1]?.bind (·.2)) =
      cmpKeys (ord.map fun k => (k.2.1, k.2.2))
        (ord.map fun k => x[k.1]?.bind (·.2))
        (ord.map fun k => y[k.1]?.bind (·.2))
  | [], _, _ => rfl
  | (idx, dir, nulls) :: rest, seen, hseen => by
    simp only [reduceSortKeysAux]
    split
    · rename_i hdrop
      simp only [Bool.or_eq_true] at hdrop
      have hcmp : cmpKey dir nulls (x[idx]?.bind (·.2)) (y[idx]?.bind (·.2)) = .eq := by
        rcases hdrop with hno | hmem
        · obtain ⟨hx, hy⟩ := hnull idx hno
          rw [hx, hy]; rfl
        · have hmem' : (idx, dir) ∈ seen := by simpa using hmem
          obtain ⟨n₁, hn₁⟩ := hseen (idx, dir) hmem'
          exact cmpKey_eq_of_eq_dir hn₁
      simp only [List.map_cons, cmpKeys, hcmp]
      exact cmpKeys_reduceSortKeysAux items x y hnull rest seen hseen
    · simp only [List.map_cons, cmpKeys]
      cases hc : cmpKey dir nulls (x[idx]?.bind (·.2)) (y[idx]?.bind (·.2)) with
      | lt => rfl
      | gt => rfl
      | eq =>
        apply cmpKeys_reduceSortKeysAux items x y hnull rest ((idx, dir) :: seen)
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨nulls, hc⟩
        · exact hseen p hp'

theorem orderRows_reduceSortKeys (items : List (Expr × String))
    (ord : List (Nat × SortDir × NullsOrder)) (rows : List (OutRow α))
    (hrows : ∀ r ∈ rows, ∀ idx, isNullLitOrOob items idx = true → r[idx]?.bind (·.2) = none) :
    orderRows (reduceSortKeys items ord) rows = orderRows ord rows := by
  unfold orderRows reduceSortKeys
  apply sortBy_congr
  intro x hx y hy
  rw [cmpKeys_reduceSortKeysAux items x y
    (fun idx h => ⟨hrows x hx idx h, hrows y hy idx h⟩) ord [] (fun _ h => by cases h)]

theorem sortKeyReduceSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (sortKeyReduceSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll names a b => rfl
  | mk d items froms filter grp ord off lim =>
    dsimp only [sortKeyReduceSelect]
    unfold evalSelect
    dsimp only
    congr 1
    apply orderRows_reduceSortKeys
    intro r hr idx hidx
    have hmem : r ∈ (match grp with
        | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])
        | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
            (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
        | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun (g : List (Level α)) => (g.headD [], g)).map
        fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items := by
      cases d with
      | false => exact hr
      | true => exact mem_uniqueBy_id.mp hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem
    exact evalItems_getElem?_nullLitOrOob db (S ++ [p.1]) p.2 items idx hidx

theorem sortKeyReduce_sound (db : Tables α) (q : Query) :
    evalQuery db (sortKeyReduce q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => sortKeyReduceSelect_sound db S q) [] q

end SortKeyReduceSound

/-! ## Part 2: Redundant `ORDER BY` elimination (`sort.elim`) -/

/-- Local `sort.elim` rewrite on a single `Select`:
- drops `ORDER BY` on a single-row global aggregate (`grp = some []`);
- drops `ORDER BY` when `lim = some 0`;
- otherwise applies `reduceSortKeys`. -/
def sortElimLocal : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let ord' := match grp, lim with
      | some [], _ => []
      | _, some 0 => []
      | _, _ => reduceSortKeys items ord
    .mk d items froms filter grp ord' off lim
  | .unionAll names a b => .unionAll names a b

/-- Drop `ORDER BY` inside a subquery whose result is only tested for emptiness (`EXISTS`). -/
def dropOrderForExists : Select → Select
  | .mk d items froms filter grp _ 0 lim => .mk d items froms filter grp [] 0 lim
  | .unionAll names a b => .unionAll names (dropOrderForExists a) (dropOrderForExists b)
  | q => q

mutual
def Expr.sortElim : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op a.sortElim b.sortElim
  | .arith op a b => .arith op a.sortElim b.sortElim
  | .and a b => .and a.sortElim b.sortElim
  | .or a b => .or a.sortElim b.sortElim
  | .strPred op a b => .strPred op a.sortElim b.sortElim
  | .not a => .not a.sortElim
  | .isNull a => .isNull a.sortElim
  | .isNotNull a => .isNotNull a.sortElim
  | .size a => .size a.sortElim
  | .abs a => .abs a.sortElim
  | .agg fn a => .agg fn a.sortElim
  | .caseWhen arms e => .caseWhen (armsSortElim arms) e.sortElim
  | .array xs => .array (exprsSortElim xs)
  | .fn n xs => .fn n (exprsSortElim xs)
  | .exists q => .exists (dropOrderForExists q.sortElim)
  | .sub q => .sub q.sortElim

def armsSortElim : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.sortElim, v.sortElim) :: armsSortElim rest

def exprsSortElim : List Expr → List Expr
  | [] => []
  | e :: rest => e.sortElim :: exprsSortElim rest

def exprListsSortElim : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsSortElim xs :: exprListsSortElim rest

def namedExprsSortElim : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.sortElim) :: namedExprsSortElim rest

def keyFiltersSortElim : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.sortElim) :: keyFiltersSortElim rest

def itemsSortElim : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.sortElim, n) :: itemsSortElim rest

def Item.sortElim : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived q.sortElim
  | .lateral q => .lateral q.sortElim
  | .unnest e => .unnest e.sortElim
  | .reach et near far tt tk sk => .reach et near far tt tk (exprsSortElim sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (exprsSortElim sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsSortElim sk) (namedExprsSortElim sc) (exprListsSortElim prior) (keyFiltersSortElim kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail seed.sortElim et near far eid tt tk tc md (keyFiltersSortElim kf)

def itemListSortElim : List Item → List Item
  | [] => []
  | i :: rest => i.sortElim :: itemListSortElim rest

def fromsSortElim : List From → List From
  | [] => []
  | .item i :: rest => .item i.sortElim :: fromsSortElim rest
  | .leftJoin is on :: rest => .leftJoin (itemListSortElim is) on.sortElim :: fromsSortElim rest

def optExprsSortElim : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsSortElim ks)

def Select.sortElim : Select → Select
  | .mk d items froms filter grp ord off lim =>
    sortElimLocal (.mk d (itemsSortElim items) (fromsSortElim froms)
      (exprsSortElim filter) (optExprsSortElim grp) ord off lim)
  | .unionAll names a b => .unionAll names a.sortElim b.sortElim
end

/-- **`sortElim`** (`sort.elim` + `sort.key-reduce`): bottom-up redundant sort elimination. -/
def sortElim (q : Query) : Query := q.sortElim

private theorem itemsSortElim_names :
    ∀ its : List (Expr × String), (itemsSortElim its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsSortElim, itemsSortElim_names rest]

private theorem itemListSortElim_map_nullRow {α : Type} :
    ∀ is : List Item,
      (itemListSortElim is).map (fun _ => nullRow (α := α)) = is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [itemListSortElim, itemListSortElim_map_nullRow rest]

theorem sortElimLocal_outputNames : ∀ q : Select, (sortElimLocal q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem Select.sortElim_outputNames : ∀ q : Select, q.sortElim.outputNames = q.outputNames
  | .mk .. => by
    rw [Select.sortElim, sortElimLocal_outputNames]
    simp [Select.outputNames, itemsSortElim_names]
  | .unionAll .. => rfl

theorem sortElim_outputNames (q : Query) : (sortElim q).outputNames = q.outputNames :=
  q.sortElim_outputNames

section SortElimSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem sortBy_isEmpty {γ : Type} (lt : γ → γ → Bool) (l : List γ) :
    (sortBy lt l).isEmpty = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have hmem : x ∈ sortBy lt (x :: xs) := mem_sortBy.mpr (List.mem_cons_self ..)
    cases hs : sortBy lt (x :: xs) with
    | nil => rw [hs] at hmem; cases hmem
    | cons _ _ => rfl

private theorem orderRows_isEmpty (ord : List (Nat × SortDir × NullsOrder)) (rows : List (OutRow α)) :
    (orderRows ord rows).isEmpty = rows.isEmpty :=
  sortBy_isEmpty _ rows

private theorem take_succ_isEmpty {γ : Type} (n : Nat) (l : List γ) :
    (l.take (n + 1)).isEmpty = l.isEmpty := by
  cases l <;> rfl

private theorem window_zero_isEmpty (lim : Option Nat) (ord : List (Nat × SortDir × NullsOrder))
    (rows : List (OutRow α)) :
    (window 0 lim (orderRows [] rows)).isEmpty = (window 0 lim (orderRows ord rows)).isEmpty := by
  cases lim with
  | none =>
    simp only [window, List.drop_zero, orderRows_nil, orderRows_isEmpty]
  | some n =>
    cases n with
    | zero => simp [window]
    | succ m =>
      simp only [window, List.drop_zero, orderRows_nil, take_succ_isEmpty, orderRows_isEmpty]

private theorem isEmpty_append {γ : Type} (xs ys : List γ) :
    (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
  cases xs <;> rfl

private theorem isEmpty_map {γ δ : Type} (f : γ → δ) (xs : List γ) :
    (xs.map f).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

private theorem evalSelect_dropOrderForExists_isEmpty (db : Tables α) (S : Stack α) :
    ∀ q : Select, (evalSelect db S (dropOrderForExists q)).isEmpty = (evalSelect db S q).isEmpty
  | .mk d items froms filter grp ord off lim => by
    cases off with
    | zero =>
      simp only [dropOrderForExists]
      unfold evalSelect
      exact window_zero_isEmpty lim ord _
    | succ _ => rfl
  | .unionAll names a b => by
    simp only [dropOrderForExists, evalSelect, isEmpty_append, isEmpty_map,
      evalSelect_dropOrderForExists_isEmpty db S a, evalSelect_dropOrderForExists_isEmpty db S b]

theorem sortElimLocal_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (sortElimLocal q) = evalSelect db S q := by
  cases q with
  | unionAll names a b => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [sortElimLocal]
    cases grp with
    | some ks =>
      cases ks with
      | nil =>
        simp only [evalSelect]
        cases d <;> rfl
      | cons k krest =>
        cases lim with
        | some n =>
          cases n with
          | zero => simp [evalSelect, window]
          | succ m => exact sortKeyReduceSelect_sound db S (.mk d items froms filter (some (k :: krest)) ord off (some (m + 1)))
        | none => exact sortKeyReduceSelect_sound db S (.mk d items froms filter (some (k :: krest)) ord off none)
    | none =>
      cases lim with
      | some n =>
        cases n with
        | zero => simp [evalSelect, window]
        | succ m => exact sortKeyReduceSelect_sound db S (.mk d items froms filter none ord off (some (m + 1)))
      | none => exact sortKeyReduceSelect_sound db S (.mk d items froms filter none ord off none)

mutual
theorem evalExpr_sortElim (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp e.sortElim = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [Expr.sortElim, evalExpr, evalExpr_sortElim db S grp a, evalExpr_sortElim db S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [Expr.sortElim, evalExpr, evalExpr_sortElim db S grp a]
  | .caseWhen arms e => by
    simp only [Expr.sortElim, evalExpr, evalArms_sortElim db S grp arms, evalExpr_sortElim db S grp e]
  | .array xs | .fn _ xs => by
    simp only [Expr.sortElim, evalExpr, evalValues_sortElim db S grp xs]
  | .agg fn a => by
    simp only [Expr.sortElim, evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => evalExpr_sortElim db (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [Expr.sortElim, evalExpr,
      evalSelect_dropOrderForExists_isEmpty db S q.sortElim, evalSelect_sortElim db S q]
  | .sub q => by
    simp only [Expr.sortElim, evalExpr, evalSelect_sortElim db S q]

theorem evalArms_sortElim (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (armsSortElim arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [armsSortElim, evalArms, evalExpr_sortElim db S grp c,
      evalExpr_sortElim db S grp v, evalArms_sortElim db S grp rest]

theorem evalValues_sortElim (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (exprsSortElim xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [exprsSortElim, evalValues, evalExpr_sortElim db S grp e,
      evalValues_sortElim db S grp rest]

theorem evalValueLists_sortElim (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (exprListsSortElim xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [exprListsSortElim, evalValueLists, evalValues_sortElim db S grp xs,
      evalValueLists_sortElim db S grp rest]

theorem evalNamedExprs_sortElim (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (namedExprsSortElim xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [namedExprsSortElim, evalNamedExprs, evalExpr_sortElim db S grp e,
      evalNamedExprs_sortElim db S grp rest]

theorem evalKeyFilters_sortElim (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (keyFiltersSortElim kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [keyFiltersSortElim, evalKeyFilters, evalExpr_sortElim db S grp e,
      evalKeyFilters_sortElim db S grp rest]

theorem evalItems_sortElim (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String),
      evalItems db S grp (itemsSortElim its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [itemsSortElim, evalItems, evalExpr_sortElim db S grp e,
      evalItems_sortElim db S grp rest]

theorem evalItem_sortElim (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur it.sortElim = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [Item.sortElim, evalItem, evalSelect_sortElim db S q]
  | .lateral q => by simp only [Item.sortElim, evalItem, evalSelect_sortElim db (S ++ [cur]) q]
  | .unnest e => by simp only [Item.sortElim, evalItem, evalExpr_sortElim db (S ++ [cur]) [] e]
  | .reach .. => by simp only [Item.sortElim, evalItem, evalValues_sortElim db (S ++ [cur]) [] _]
  | .minDepthReach .. => by simp only [Item.sortElim, evalItem, evalValues_sortElim db (S ++ [cur]) [] _]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [Item.sortElim, evalItem,
      evalValues_sortElim db (S ++ [cur]) [] sk,
      evalNamedExprs_sortElim db (S ++ [cur]) [] sc,
      evalValueLists_sortElim db (S ++ [cur]) [] prior,
      evalKeyFilters_sortElim db (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [Item.sortElim, evalItem,
      evalSelect_sortElim db S seed,
      evalKeyFilters_sortElim db S [] kf]

theorem crossItems_sortElim (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (itemListSortElim is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [itemListSortElim, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.sortElim).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_sortElim db S lv i]
    rw [hstep]
    exact crossItems_sortElim db S rest _

theorem evalFroms_sortElim (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (fromsSortElim fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [fromsSortElim, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.sortElim).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_sortElim db S lv i]
    rw [hstep]
    exact evalFroms_sortElim db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsSortElim, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (itemListSortElim is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on.sortElim)
          if ms.isEmpty then [lv ++ (itemListSortElim is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_sortElim db S is [lv], itemListSortElim_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on.sortElim)) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => congrArg isTrue (evalExpr_sortElim db (S ++ [lv']) [] on)
      rw [hfilt]
    rw [hstep]
    exact evalFroms_sortElim db S rest _

theorem evalSelect_sortElim (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S q.sortElim = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    rw [Select.sortElim, sortElimLocal_sound]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_sortElim db S froms [[]]]
      apply List.filter_congr; intro cur _
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues, evalValues_sortElim db (S ++ [cur]) [] filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [optExprsSortElim, exprsSortElim]
          have hkeys : (fun cur => evalKeys db (S ++ [cur]) (k.sortElim :: exprsSortElim ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_sortElim db (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_sortElim db (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [Select.sortElim, evalSelect, evalSelect_sortElim db S a, evalSelect_sortElim db S b]
end

theorem sortElim_sound (db : Tables α) (q : Query) :
    evalQuery db (sortElim q) = evalQuery db q :=
  evalSelect_sortElim db [] q

end SortElimSound

end CypherLean.Sql
