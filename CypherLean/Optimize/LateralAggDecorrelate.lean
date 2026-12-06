import CypherLean.Optimize.CountDecorrelate
import CypherLean.Optimize.SubqueryDecorrelate

/-!
# Formally Verified Multi-Aggregate `LEFT JOIN LATERAL` / `CROSS JOIN LATERAL` Decorrelation

Decorrelates correlated aggregate `LATERAL` joins of the form:

```sql
FROM L
LEFT JOIN LATERAL (
  SELECT agg₁ AS a₁, agg₂ AS a₂, …
  FROM F
  WHERE locals AND outer.c₁ = inner.d₁ AND …
  GROUP BY ()
) AS t ON TRUE
[, R]
```

(or `CROSS JOIN LATERAL (...) AS t`) into a single grouped `LEFT JOIN`:

```sql
FROM L
LEFT JOIN (
  SELECT inner.d₁ AS __ck0, …, agg₁ AS a₁, agg₂ AS a₂, …
  FROM F
  WHERE locals
  GROUP BY inner.d₁, …
) AS t ON outer.c₁ = t.__ck0 AND …
[, R]
```

with every outer reference to `t.aᵢ` rewritten to
`CASE WHEN t.aᵢ IS NULL THEN emptyᵢ ELSE t.aᵢ END` (eliminating the COUNT/empty-group bug).

Main theorems:
- `lateralAggDecorrelate_sound`: exact `evalQuery db` preservation (rows, multiplicities, NULLs, order).
- `lateralAggDecorrelate_outputNames`: declared output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Multi-column empty-group substitution -/

/-- `CASE WHEN g.col IS NULL THEN emptyE ELSE g.col END`, with `g` at FROM position `p`. -/
def emptyFallbackCol (p : Nat) (col : String) (emptyE : Expr) : Expr :=
  .caseWhen [(.isNull (.col 0 p col), emptyE)] (.col 0 p col)

abbrev substLatAggCol (p : Nat) (specs : List (String × Expr)) (l q : Nat) (c : String) : Expr :=
  if l = 0 ∧ q = p then
    match specs.find? (·.1 == c) with
    | some (_, emptyE) => emptyFallbackCol p c emptyE
    | none => .lit .null
  else .col l q c

abbrev Expr.substLatAgg (p : Nat) (specs : List (String × Expr)) (e : Expr) : Expr :=
  e.flatMapCols (substLatAggCol p specs)

abbrev exprsSubstLatAgg (p : Nat) (specs : List (String × Expr)) (xs : List Expr) : List Expr :=
  exprsFlatMapCols (substLatAggCol p specs) xs

/-- Match a correlated multi-aggregate `LATERAL` subquery (`GROUP BY ()`) with all items
supported by `emptyAggExpr` (`COUNT(*)`, `COUNT(x)`, `COUNT(DISTINCT x)`, `ARRAY_AGG(x)`). -/
def matchAggLateral : From → Option (List (Expr × String × Expr) × List From × List Expr)
  | .leftJoin [.lateral (.mk false qItems F conds (some []) [] 0 none)] (.lit (.bool true))
  | .item (.lateral (.mk false qItems F conds (some []) [] 0 none)) =>
    if qItems.isEmpty then none
    else
      (qItems.mapM fun (it : Expr × String) => (emptyAggExpr it.1).map fun ee => (it.1, it.2, ee)).map fun specs =>
        (specs, F, conds)
  | _ => none

/-- Splits `froms = L ++ [f] ++ R` for every `f` in `froms`. -/
def fromSplits : List From → List (List From × From × List From)
  | [] => []
  | f :: rest => ([], f, rest) :: (fromSplits rest).map fun (L, x, R) => (f :: L, x, R)

/-- Grouped uncorrelated derived table before shifting down from level 1 to level 0. -/
def groupedLatAgg (aggItems : List (Expr × String)) (F : List From) (locals : List Expr)
    (corr : List Corr) : Select :=
  .mk false (keyItems corr ++ aggItems) F locals (some (corr.map Corr.innerE)) [] 0 none

def latAggGrpOk (p : Nat) (items : List (Expr × String)) (filter : List Expr) : Option (List Expr) → Bool
  | none => true
  | some [] => items.all (fun it => it.1.noBareCol p) && exprsFlat filter
  | some gs => exprsFlat gs

/-- Try one multi-aggregate `LATERAL` decorrelation step at split `(L, f, R)`. -/
def tryLatAggSplit (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) (L : List From) (f : From) (R : List From) : Option Select := do
  let (specs, F, conds) ← matchAggLateral f
  let p := width L
  let (locals, corr) ← splitConds p conds
  let aggItems : List (Expr × String) := specs.map fun x => (x.1, x.2.1)
  let substSpecs : List (String × Expr) := specs.map fun x => (x.2.1, x.2.2)
  let outNames : List String := specs.map fun x => x.2.1
  if !corr.isEmpty && fromsNoLevel 0 F && fromsNoColTop p R &&
      decide ((keyNames corr.length ++ outNames).Nodup) &&
      items.all (fun it => it.1.flat) &&
      exprsFlat filter &&
      latAggGrpOk p items filter grp then
    let g := (groupedLatAgg aggItems F locals corr).shiftDown 0
    let froms' := L ++ [.leftJoin [.derived g] (joinOn p corr)] ++ R
    let items' := items.map fun (e, n) => (e.substLatAgg p substSpecs, n)
    let filter' := exprsSubstLatAgg p substSpecs filter
    let grp' := grp.map (exprsSubstLatAgg p substSpecs)
    some (.mk d items' froms' filter' grp' ord off lim)
  else none

def latAggStep : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    (fromSplits froms).findSome? fun (L, f, R) =>
      tryLatAggSplit d items filter grp ord off lim L f R
  | .unionAll .. => none

def latAggIter : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match latAggStep q with
    | some q' => latAggIter n q'
    | none => q

private def latAggSelect : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => latAggIter froms.length q
  | q => q

/-- Decorrelate correlated multi-aggregate `LEFT JOIN LATERAL` / `CROSS JOIN LATERAL` joins. -/
def lateralAggDecorrelate (q : Query) : Query :=
  q.transformDerived latAggSelect

/-! ## Soundness proofs -/

section Sound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem emptyAgg_props (db : Tables α) (S1 S2 : Stack α) {aggExpr emptyE : Expr}
    (h : emptyAggExpr aggExpr = some emptyE) :
    aggExpr.noLevel 0 = true ∧
    (∀ grp : List (Level α), (evalExpr db S1 grp aggExpr).isSome = true) ∧
    (∀ grp2 : List (Level α), evalExpr db S1 [] aggExpr = evalExpr db S2 grp2 emptyE) ∧
    (∀ grp2 : List (Level α), evalExpr db S2 grp2 emptyE = evalExpr db [] [] emptyE) := by
  cases aggExpr with
  | countStar =>
    simp only [emptyAggExpr, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun _ => rfl, fun _ => by simp [evalExpr, Scalar.ofLit_zero], fun _ => rfl⟩
  | agg fn a =>
    cases fn with
    | count =>
      simp only [emptyAggExpr] at h
      split at h
      · rename_i hnl; cases h
        refine ⟨hnl, fun _ => rfl, fun _ => by simp [evalExpr, aggCells, Scalar.ofLit_zero], fun _ => rfl⟩
      · cases h
    | countDistinct =>
      simp only [emptyAggExpr] at h
      split at h
      · rename_i hnl; cases h
        refine ⟨hnl, fun _ => rfl, fun _ => by simp [evalExpr, aggCells, uniqueBy, Scalar.ofLit_zero], fun _ => rfl⟩
      · cases h
    | collectList =>
      simp only [emptyAggExpr] at h
      split at h
      · rename_i hnl; cases h
        refine ⟨hnl, fun _ => rfl, fun _ => by simp [evalExpr, aggCells, evalValues], fun _ => rfl⟩
      · cases h
    | _ => simp [emptyAggExpr] at h
  | _ => simp [emptyAggExpr] at h

/-- Relation between the lateral's row `ro` and the grouped `LEFT JOIN` row `rn`. -/
def CellRelMany (db : Tables α) (specs : List (String × Expr)) (ro rn : Row α) : Prop :=
  (∀ al ee, specs.find? (·.1 == al) = some (al, ee) →
    ro al = match rn al with | none => evalExpr db [] [] ee | some x => some x) ∧
  (∀ c, specs.find? (·.1 == c) = none → ro c = none)

def LevRelMany (db : Tables α) (p : Nat) (specs : List (String × Expr)) (a b : Level α) : Prop :=
  ∃ pre suf ro rn, pre.length = p ∧ a = pre ++ [ro] ++ suf ∧ b = pre ++ [rn] ++ suf ∧
    CellRelMany db specs ro rn

private theorem LevRelMany.append_right {db : Tables α} {p : Nat} {specs : List (String × Expr)}
    {a b : Level α} (h : LevRelMany db p specs a b) (ext : Level α) :
    LevRelMany db p specs (a ++ ext) (b ++ ext) := by
  obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, hc⟩ := h
  exact ⟨pre, suf ++ ext, ro, rn, hl, by simp [List.append_assoc], by simp [List.append_assoc], hc⟩

private def StackRelMany (db : Tables α) (p : Nat) (specs : List (String × Expr)) (S1 S2 : Stack α) : Prop :=
  ∃ a b rest, S1 = a :: rest ∧ S2 = b :: rest ∧ LevRelMany db p specs a b

private theorem StackRelMany.append_right {db : Tables α} {p : Nat} {specs : List (String × Expr)}
    {S1 S2 : Stack α} (h : StackRelMany db p specs S1 S2) (lv : Level α) :
    StackRelMany db p specs (S1 ++ [lv]) (S2 ++ [lv]) := by
  obtain ⟨a, b, rest, rfl, rfl, hab⟩ := h
  exact ⟨a, b, rest ++ [lv], rfl, rfl, hab⟩

private theorem lookupCol_stackRelMany {db : Tables α} {p : Nat} {specs : List (String × Expr)}
    {S1 S2 : Stack α} (h : StackRelMany db p specs S1 S2) (l q : Nat) (c : String)
    (hne : ¬ (l = 0 ∧ q = p)) : lookupCol S2 l q c = lookupCol S1 l q c := by
  obtain ⟨a, b, rest, rfl, rfl, pre, suf, ro, rn, hl, rfl, rfl, _⟩ := h
  cases l with
  | zero =>
    have hq : q ≠ pre.length := by omega
    simp only [lookupCol, List.getElem?_cons_zero]
    rw [getElem?_mid_ne pre suf rn ro q hq]
  | succ l => simp [lookupCol]

private def TopRelMany (db : Tables α) (p : Nat) (specs : List (String × Expr)) :
    Nat → Stack α → Stack α → Prop
  | 0, S1, S2 => S1 = S2
  | _ + 1, S1, S2 => S1 = S2 ∨ StackRelMany db p specs S1 S2

private theorem topRelMany_push {db : Tables α} {p : Nat} {specs : List (String × Expr)}
    (d : Nat) (S1 S2 : Stack α) (lv : Level α) (h : TopRelMany db p specs d S1 S2) :
    TopRelMany db p specs (nextDepth (some 0) d) (S1 ++ [lv]) (S2 ++ [lv]) := by
  cases d with
  | zero => subst h; exact Or.inl rfl
  | succ d =>
    rcases h with rfl | hsr
    · exact Or.inl rfl
    · exact Or.inr (hsr.append_right lv)

private theorem topRelMany_stop {db : Tables α} {p : Nat} {specs : List (String × Expr)}
    (d : Nat) (S1 S2 : Stack α) (h : TopRelMany db p specs d S1 S2)
    (hst : ((some 0 : Option Nat) == some d) = true) : S1 = S2 := by
  cases d with
  | zero => exact h
  | succ _ => simp at hst

private theorem topRelMany_col {db : Tables α} {p : Nat} {specs : List (String × Expr)}
    (d : Nat) (S1 S2 : Stack α) (l pos : Nat) (c : String) (h : TopRelMany db p specs d S1 S2)
    (hok : noColPred 0 p l pos c = true) : lookupCol S2 l pos c = lookupCol S1 l pos c := by
  cases d with
  | zero => rw [h]
  | succ _ =>
    rcases h with rfl | hsr
    · rfl
    · simp only [noColPred, decide_eq_true_eq] at hok
      exact lookupCol_stackRelMany hsr l pos c hok

private theorem evalItem_top_noColMany (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    {i : Item} (hnc : i.noColTop p = true) {a b : Level α} (hab : LevRelMany db p specs a b) :
    evalItem db [] b i = evalItem db [] a i :=
  evalItem_allCols_congr (R := TopRelMany db p specs) topRelMany_push topRelMany_stop topRelMany_col
    (d := 0) rfl (Or.inr ⟨a, b, [], rfl, rfl, hab⟩) i hnc

private theorem crossItems_top_noColMany (db : Tables α) {p : Nat} {specs : List (String × Expr)} :
    ∀ (is : List Item), itemListNoColTop p is = true →
      ∀ {xs ys : List (Level α)}, Forall2 (LevRelMany db p specs) xs ys →
        Forall2 (LevRelMany db p specs) (crossItems db [] is xs) (crossItems db [] is ys)
  | [], _, _, _, h => h
  | i :: rest, hnc, xs, ys, h => by
    simp only [itemListNoColTop, itemListAllCols, Bool.and_eq_true] at hnc
    simp only [crossItems]
    apply crossItems_top_noColMany db rest hnc.2
    refine Forall2.flatMap ?_ h
    intro a b hab
    rw [evalItem_top_noColMany db hnc.1 hab]
    exact Forall2.of_map (fun r _ => hab.append_right [r])

private theorem evalFroms_top_noColMany (db : Tables α) {p : Nat} {specs : List (String × Expr)} :
    ∀ (fs : List From), fromsNoColTop p fs = true →
      ∀ {xs ys : List (Level α)}, Forall2 (LevRelMany db p specs) xs ys →
        Forall2 (LevRelMany db p specs) (evalFroms db [] fs xs) (evalFroms db [] fs ys)
  | [], _, _, _, h => h
  | .item i :: rest, hnc, xs, ys, h => by
    simp only [fromsNoColTop, fromsAllCols, Bool.and_eq_true] at hnc
    simp only [evalFroms]
    apply evalFroms_top_noColMany db rest hnc.2
    refine Forall2.flatMap ?_ h
    intro a b hab
    rw [evalItem_top_noColMany db hnc.1 hab]
    exact Forall2.of_map (fun r _ => hab.append_right [r])
  | .leftJoin is on :: rest, hnc, xs, ys, h => by
    simp only [fromsNoColTop, fromsAllCols, Bool.and_eq_true] at hnc
    simp only [evalFroms]
    apply evalFroms_top_noColMany db rest hnc.2
    refine Forall2.flatMap ?_ h
    intro a b hab
    have hcr := crossItems_top_noColMany db is hnc.1.1 (.cons hab .nil)
    have hfilt := Forall2.filter (p := fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on))
      (q := fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on))
      (fun u v huv => by
        simp only [List.nil_append]
        exact (congrArg isTrue (evalExpr_allCols_congr (R := TopRelMany db p specs)
          topRelMany_push topRelMany_stop topRelMany_col (d := 1) (Or.inr ⟨u, v, [], rfl, rfl, huv⟩) .nil on hnc.1.2)).symm)
      hcr
    generalize hl1 : (crossItems db [] is [a]).filter (fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on)) = l1 at hfilt ⊢
    generalize hl2 : (crossItems db [] is [b]).filter (fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on)) = l2 at hfilt ⊢
    cases hfilt with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact .cons (hab.append_right _) .nil
    | cons h1 hrest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact .cons h1 hrest

private theorem eval_emptyFallbackCol (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    {a b : Level α} (h : LevRelMany db p specs a b) {al : String × Expr}
    (hspec : specs.find? (·.1 == al.1) = some al)
    (hindep : ∀ S g, evalExpr db S g al.2 = evalExpr db [] [] al.2)
    (gb : List (Level α)) :
    evalExpr db [b] gb (emptyFallbackCol p al.1 al.2) = lookupCol [a] 0 p al.1 := by
  obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, hc, _⟩ := h
  have hb : lookupCol [pre ++ [rn] ++ suf] 0 p al.1 = rn al.1 := by
    simp [lookupCol, ← hl, List.append_assoc]
  have ha : lookupCol [pre ++ [ro] ++ suf] 0 p al.1 = ro al.1 := by
    simp [lookupCol, ← hl, List.append_assoc]
  have hro := hc al.1 al.2 (by simpa using hspec)
  simp only [emptyFallbackCol, evalExpr, evalArms, caseCell, hb, ha, hro, hindep, isTrue_ofBool]
  cases rn al.1 <;> rfl

private theorem evalExpr_substLatAgg (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    (hindep : ∀ pr ∈ specs, ∀ S g, evalExpr db S g pr.2 = evalExpr db [] [] pr.2)
    {e : Expr} (hf : e.flat = true) {a b : Level α} {ga gb : List (Level α)}
    (hab : LevRelMany db p specs a b) (hg : Forall2 (LevRelMany db p specs) ga gb) :
    evalExpr db [b] gb (e.substLatAgg p specs) = evalExpr db [a] ga e := by
  let R : Stack α → Stack α → Prop := fun S1 S2 => ∃ u v, S1 = [u] ∧ S2 = [v] ∧ LevRelMany db p specs u v
  have hgrp : Forall2 (fun l1 l2 => R ([a].dropLast ++ [l1]) ([b].dropLast ++ [l2])) ga gb := by
    induction hg with
    | nil => exact .nil
    | cons h1 _ ih => exact .cons ⟨_, _, rfl, rfl, h1⟩ ih
  refine evalExpr_flatMapCols (R := R) (Q := fun _ _ _ => True) ?_ ⟨a, b, rfl, rfl, hab⟩ hgrp
    (by intro h; cases h) e hf (fun _ _ _ _ => trivial)
  intro S1 S2 grp2 l q c hR _ _
  obtain ⟨u, v, rfl, rfl, huv⟩ := hR
  simp only [substLatAggCol]
  by_cases hlq : l = 0 ∧ q = p
  · obtain ⟨rfl, rfl⟩ := hlq
    simp only [and_self, if_true]
    cases hfd : specs.find? (·.1 == c) with
    | none =>
      obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, _, hnone⟩ := huv
      simp only [evalExpr, Scalar.ofLit_null, lookupCol, ← hl, List.append_assoc,
        List.getElem?_cons_zero, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]
      exact (hnone c hfd).symm
    | some pr =>
      have hmem : pr ∈ specs := List.mem_of_find?_eq_some hfd
      have hpc : pr.1 = c := by
        have := List.find?_some hfd
        simpa using this
      subst hpc
      exact eval_emptyFallbackCol db huv hfd (hindep pr hmem) grp2
  · simp only [hlq, if_false, evalExpr]
    obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, _⟩ := huv
    unfold lookupCol
    cases l with
    | zero =>
      have hq : q ≠ pre.length := by omega
      simp only [List.getElem?_cons_zero]
      rw [getElem?_mid_ne pre suf rn ro q hq]
    | succ l => simp

private theorem evalExpr_substLatAgg_empty (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    {e : Expr} (hnb : e.noBareCol p = true) :
    evalExpr db [[]] [] (e.substLatAgg p specs) = evalExpr db [[]] [] e :=
  evalExpr_flatMapCols (R := fun S1 S2 => S1 = [[]] ∧ S2 = [[]]) (Q := fun _ _ _ => True)
    (fun _ _ _ l q c hR hp _ => by
      obtain ⟨rfl, rfl⟩ := hR
      simp only [decide_eq_true_eq] at hp
      simp only [substLatAggCol, hp, if_false, evalExpr])
    ⟨rfl, rfl⟩ .nil (fun _ => ⟨rfl, rfl⟩) e hnb (fun _ _ _ _ => trivial)

private theorem holdsAll_substLatAgg (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    (hindep : ∀ pr ∈ specs, ∀ S g, evalExpr db S g pr.2 = evalExpr db [] [] pr.2)
    {es : List Expr} (hf : exprsFlat es = true) {a b : Level α}
    (hab : LevRelMany db p specs a b) :
    holdsAll db [b] (exprsSubstLatAgg p specs es) = holdsAll db [a] es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [exprsFlat, exprsFlatAll_cons, Bool.and_eq_true] at hf
    simp only [exprsSubstLatAgg, exprsFlatMapCols, holdsAll,
      evalExpr_substLatAgg db hindep hf.1 hab .nil, ih hf.2]

private theorem evalKeys_substLatAgg (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    (hindep : ∀ pr ∈ specs, ∀ S g, evalExpr db S g pr.2 = evalExpr db [] [] pr.2)
    {ks : List Expr} (hf : exprsFlat ks = true) {a b : Level α}
    (hab : LevRelMany db p specs a b) :
    evalKeys db [b] (exprsSubstLatAgg p specs ks) = evalKeys db [a] ks := by
  induction ks with
  | nil => rfl
  | cons e rest ih =>
    simp only [exprsFlat, exprsFlatAll_cons, Bool.and_eq_true] at hf
    simp only [exprsSubstLatAgg, exprsFlatMapCols, evalKeys,
      evalExpr_substLatAgg db hindep hf.1 hab .nil, ih hf.2]

private theorem evalItems_substLatAgg (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    (hindep : ∀ pr ∈ specs, ∀ S g, evalExpr db S g pr.2 = evalExpr db [] [] pr.2)
    {items : List (Expr × String)} (hf : items.all (fun it => it.1.flat) = true)
    {a b : Level α} {ga gb : List (Level α)}
    (hab : LevRelMany db p specs a b) (hg : Forall2 (LevRelMany db p specs) ga gb) :
    evalItems db [b] gb (items.map fun (e, n) => (e.substLatAgg p specs, n)) = evalItems db [a] ga items := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    rcases it with ⟨e, n⟩
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [List.map_cons, evalItems, evalExpr_substLatAgg db hindep hf.1 hab hg, ih hf.2]

private theorem evalItems_substLatAgg_empty (db : Tables α) {p : Nat} {specs : List (String × Expr)}
    {items : List (Expr × String)} (hnb : items.all (fun it => it.1.noBareCol p) = true) :
    evalItems db [[]] [] (items.map fun (e, n) => (e.substLatAgg p specs, n)) = evalItems db [[]] [] items := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    rcases it with ⟨e, n⟩
    simp only [List.all_cons, Bool.and_eq_true] at hnb
    simp only [List.map_cons, evalItems, evalExpr_substLatAgg_empty db hnb.1, ih hnb.2]

private theorem itemsNoLevel_append {lvl : Nat} {a b : List (Expr × String)}
    (ha : itemsNoLevel lvl a = true) (hb : itemsNoLevel lvl b = true) :
    itemsNoLevel lvl (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons pr rest ih =>
    rcases pr with ⟨e, n⟩
    simp only [itemsNoLevel, itemsAllCols_cons, Bool.and_eq_true] at ha
    simp only [List.cons_append, itemsNoLevel, itemsAllCols_cons, ha.1, ih ha.2, Bool.and_self]

private theorem itemsNoLevel_keyItems_only :
    ∀ (corr : List Corr) (kns : List String),
      itemsNoLevel 0 ((corr.zip kns).map fun pr => (pr.1.innerE, pr.2)) = true
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: rest, _ :: kns => by
    have ih := itemsNoLevel_keyItems_only rest kns
    simp only [List.zip_cons_cons, List.map_cons, itemsNoLevel, itemsAllCols_cons] at ih ⊢
    rw [ih]
    rfl

private theorem itemsNoLevel_of_specs {specs : List (Expr × String × Expr)}
    (hspecs : ∀ x ∈ specs, emptyAggExpr x.1 = some x.2.2) :
    itemsNoLevel 0 (specs.map fun x => (x.1, x.2.1)) = true := by
  induction specs with
  | nil => rfl
  | cons x rest ih =>
    have h1 : x.1.noLevel 0 = true := by
      have hx := hspecs x (List.mem_cons_self ..)
      cases hx1 : x.1 with
      | countStar => rfl
      | agg fn a =>
        rw [hx1] at hx; cases fn <;> simp [emptyAggExpr] at hx
        all_goals simpa [Expr.noLevel, Expr.allCols] using hx.1
      | _ => rw [hx1] at hx; simp [emptyAggExpr] at hx
    have h2 := ih fun y hy => hspecs y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, itemsNoLevel, itemsAllCols_cons, h1, h2, Bool.and_self]

private theorem evalSelect_groupedLatAgg (db : Tables α) (lv : Level α)
    (specs : List (Expr × String × Expr)) (F : List From) (locals : List Expr) (corr : List Corr)
    (hcorr : corr ≠ []) (hF : fromsNoLevel 0 F = true) (hl : exprsNoLevel 0 locals = true)
    (hspecs : ∀ x ∈ specs, emptyAggExpr x.1 = some x.2.2) :
    evalSelect db [] ((groupedLatAgg (specs.map fun x => (x.1, x.2.1)) F locals corr).shiftDown 0) =
      (groupBy (fun c => keyOf lv c corr)
          ((evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) locals)).map fun g =>
        ((corr.zip (keyNames corr.length)).map fun pr => (pr.2, lookupCol [lv, g.headD []] 1 pr.1.qi pr.1.ci)) ++
          evalItems db ([lv] ++ [g.headD []]) g (specs.map fun x => (x.1, x.2.1)) := by
  have hno : (groupedLatAgg (specs.map fun (x : Expr × String × Expr) => (x.1, x.2.1)) F locals corr).noLevel 0 = true := by
    have hi := itemsNoLevel_append (itemsNoLevel_keyItems_only corr (keyNames corr.length)) (itemsNoLevel_of_specs hspecs)
    simp [groupedLatAgg, keyItems, Select.noLevel, optExprsNoLevel, hi, hF, hl, exprsNoLevel_innerE]
  have h := evalSelect_shiftDown db (groupedLatAgg (specs.map fun (x : Expr × String × Expr) => (x.1, x.2.1)) F locals corr) [] [] lv hno
  simp only [List.nil_append, List.length_nil] at h
  rw [← h]
  obtain ⟨t, ts, rfl⟩ : ∃ t ts, corr = t :: ts := by
    cases corr with
    | nil => exact absurd rfl hcorr
    | cons t ts => exact ⟨t, ts, rfl⟩
  have hkey : (fun c => evalKeys db ([lv] ++ [c]) ((t :: ts).map Corr.innerE)) = fun c => keyOf lv c (t :: ts) := by
    funext c; rw [evalKeys_innerE]; rfl
  simp only [groupedLatAgg, keyItems, evalSelect, List.map_cons, window, orderRows_nil, List.drop_zero,
    Bool.false_eq_true, if_false]
  have hkey' : (fun c => evalKeys db ([lv] ++ [c]) (t.innerE :: ts.map Corr.innerE)) =
      fun c => keyOf lv c (t :: ts) := hkey
  rw [hkey', List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_def]
  rw [evalItems_append, evalItems_keyItems]
  rfl

private theorem lookupCell_find_specs (db : Tables α) (S : Stack α) (g : List (Level α))
    (specs : List (Expr × String × Expr))
    (hspecs : ∀ x ∈ specs, emptyAggExpr x.1 = some x.2.2) :
    ∀ al ee, (specs.map fun (_, a, e) => (a, e)).find? (·.1 == al) = some (al, ee) →
      ∃ e0, emptyAggExpr e0 = some ee ∧
        lookupCell (evalItems db S g (specs.map fun (e, a, _) => (e, a))) al = evalExpr db S g e0 := by
  induction specs with
  | nil => intro al ee h; simp at h
  | cons x rest ih =>
    intro al ee hfd
    rcases x with ⟨e, a, ee0⟩
    simp only [List.map_cons, List.find?_cons] at hfd
    split at hfd
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hfd
      obtain ⟨rfl, rfl⟩ := hfd
      refine ⟨e, hspecs (e, a, ee0) (List.mem_cons_self ..), ?_⟩
      simp only [List.map_cons, evalItems, lookupCell, List.find?_cons, beq_self_eq_true]
    · rename_i hne
      have hrec := ih (fun y hy => hspecs y (List.mem_cons_of_mem _ hy)) al ee hfd
      obtain ⟨e0, he0, hlk⟩ := hrec
      refine ⟨e0, he0, ?_⟩
      simp only [List.map_cons, evalItems, lookupCell, List.find?_cons, hne]
      exact hlk

private theorem lookupCell_none_specs (db : Tables α) (S : Stack α) (g : List (Level α))
    (specs : List (Expr × String × Expr)) :
    ∀ c, (specs.map fun (_, a, e) => (a, e)).find? (·.1 == c) = none →
      lookupCell (evalItems db S g (specs.map fun (e, a, _) => (e, a))) c = none := by
  induction specs with
  | nil => intro c _; rfl
  | cons x rest ih =>
    intro c hfd
    rcases x with ⟨e, al, ee⟩
    simp only [List.map_cons, List.find?_cons] at hfd
    split at hfd
    · cases hfd
    · rename_i hne
      simp only [List.map_cons, evalItems, lookupCell, List.find?_cons, hne]
      exact ih c hfd

private theorem mapM_emptyAgg_spec :
    ∀ (qs : List (Expr × String)) (ss : List (Expr × String × Expr)),
      qs.mapM (fun (it : Expr × String) => (emptyAggExpr it.1).map fun ee => (it.1, it.2, ee)) = some ss →
      (∀ y ∈ ss, emptyAggExpr y.1 = some y.2.2) ∧ qs = ss.map fun x => (x.1, x.2.1)
  | [], ss, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hy => by cases hy), rfl⟩
  | q0 :: qrest, ss, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases h1 : emptyAggExpr q0.1 with
    | none => simp [h1] at h
    | some ee =>
      simp only [h1, Option.map_some', Option.some_bind] at h
      cases h2 : qrest.mapM (fun (it : Expr × String) => (emptyAggExpr it.1).map fun ee => (it.1, it.2, ee)) with
      | none => simp [h2] at h
      | some ss' =>
        simp only [h2, Option.some_bind, Option.some.injEq] at h
        subst h
        have ⟨hrest, hqeq⟩ := mapM_emptyAgg_spec qrest ss' h2
        refine ⟨fun y hy => ?_, by simp [List.map_cons, hqeq]⟩
        cases hy with
        | head => exact h1
        | tail _ hm => exact hrest y hm

private theorem evalFroms_latAgg_single (db : Tables α) (lv : Level α)
    (f : From) (specs : List (Expr × String × Expr)) (F : List From) (conds locals : List Expr)
    (corr : List Corr)
    (hf : matchAggLateral f = some (specs, F, conds))
    (hsplit : splitConds lv.length conds = some (locals, corr))
    (hcorr : corr ≠ []) (hF : fromsNoLevel 0 F = true)
    (hnd : (keyNames corr.length ++ specs.map fun x => x.2.1).Nodup) :
    let substSpecs := specs.map fun x => (x.2.1, x.2.2)
    let aggItems := specs.map fun x => (x.1, x.2.1)
    let g := (groupedLatAgg aggItems F locals corr).shiftDown 0
    Forall2 (LevRelMany db lv.length substSpecs)
      (evalFroms db [] [f] [lv])
      (evalFroms db [] [.leftJoin [.derived g] (joinOn lv.length corr)] [lv]) := by
  intro substSpecs aggItems g
  have hspecs : ∀ x ∈ specs, emptyAggExpr x.1 = some x.2.2 := by
    unfold matchAggLateral at hf
    split at hf <;> (try cases hf)
    all_goals
      split at hf
      · cases hf
      · rename_i qItems _ _ _
        cases hmapM : qItems.mapM (fun (it : Expr × String) => (emptyAggExpr it.1).map fun ee => (it.1, it.2, ee)) with
        | none => simp [hmapM] at hf
        | some ss =>
          simp only [hmapM, Option.map_some', Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, _, _⟩ := hf
          exact (mapM_emptyAgg_spec qItems ss hmapM).1
  obtain ⟨hl, hq, hh⟩ := splitConds_spec (α := α) hsplit
  have hkl : (keyNames corr.length).length = corr.length := by simp [keyNames]
  have hknd : (keyNames corr.length).Nodup := (List.pairwise_append.mp hnd).1
  have hkdisj : ∀ k ∈ keyNames corr.length, ∀ al ∈ specs.map (fun x => x.2.1), k ≠ al :=
    fun k hk al hal => (List.pairwise_append.mp hnd).2.2 k hk al hal
  let kept := (evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) locals
  let M : Level α → Bool := fun c =>
    corr.all (fun t => (lookupCol [lv] 0 t.qo t.co).isSome) && decide (keyOf lv c corr = ovOf lv corr)
  have hold : (evalFroms db [lv] F [[]]).filter (fun c => holdsAll db ([lv] ++ [c]) conds) = kept.filter M := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    rw [hh db, Bool.and_comm]
    congr 1
    have h1 : (fun t : Corr => isTrue (evalExpr db ([lv] ++ [c]) [] t.eqE)) =
        fun t => eqTrue (lookupCol [lv] 0 t.qo t.co) (lookupCol [lv, c] 1 t.qi t.ci) := by
      funext t; simp only [Corr.eqE, Corr.outerE, Corr.innerE, evalExpr, isTrue_cmp_eq]; rfl
    rw [h1, all_eqTrue]; rfl
  have hevF : evalFroms db [] [f] [lv] =
      [lv ++ [lookupCell (evalItems db ([lv] ++ [(kept.filter M).headD []]) (kept.filter M) aggItems)]] := by
    unfold matchAggLateral at hf
    split at hf <;> (try cases hf)
    · split at hf
      · cases hf
      · rename_i qItems _ _ _
        cases hmapM : qItems.mapM (fun (it : Expr × String) => (emptyAggExpr it.1).map fun ee => (it.1, it.2, ee)) with
        | none => simp [hmapM] at hf
        | some ss =>
          simp only [hmapM, Option.map_some', Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl, rfl⟩ := hf
          have hqi := (mapM_emptyAgg_spec qItems ss hmapM).2
          subst hqi
          simp only [evalFroms, crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.nil_append, evalItem, evalSelect, window, orderRows_nil, List.drop_zero,
            Bool.false_eq_true, if_false, List.map_cons, List.map_nil, hold, evalExpr,
            Scalar.ofLit_bool, isTrue_ofBool, List.filter_cons, List.filter_nil, ↓reduceIte,
            List.isEmpty_cons, aggItems]
    · split at hf
      · cases hf
      · rename_i qItems _ _ _
        cases hmapM : qItems.mapM (fun (it : Expr × String) => (emptyAggExpr it.1).map fun ee => (it.1, it.2, ee)) with
        | none => simp [hmapM] at hf
        | some ss =>
          simp only [hmapM, Option.map_some', Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl, rfl⟩ := hf
          have hqi := (mapM_emptyAgg_spec qItems ss hmapM).2
          subst hqi
          simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.nil_append, evalItem, evalSelect, window, orderRows_nil, List.drop_zero,
            Bool.false_eq_true, if_false, List.map_cons, List.map_nil, hold, aggItems]
  -- Left-join side
  let rowOf : List (Level α) → OutRow α := fun grp =>
    ((corr.zip (keyNames corr.length)).map fun pr => (pr.2, lookupCol [lv, grp.headD []] 1 pr.1.qi pr.1.ci)) ++
      evalItems db ([lv] ++ [grp.headD []]) grp aggItems
  have hcross : crossItems db [] [.derived g] [lv] =
      (groupBy (fun c => keyOf lv c corr) kept).map fun grp => lv ++ [lookupCell (rowOf grp)] := by
    simp only [crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalItem, g, aggItems,
      evalSelect_groupedLatAgg db lv specs F locals corr hcorr hF hl hspecs, List.map_map]
    rfl
  have hpred : ∀ grp : List (Level α),
      isTrue (evalExpr db ([] ++ [lv ++ [lookupCell (rowOf grp)]]) [] (joinOn lv.length corr)) = M (grp.headD []) := by
    intro grp
    rw [List.nil_append, joinOn_eval db lv _ corr hq]
    have hz := zip_lookup (fun t x => eqTrue (lookupCol [lv] 0 t.qo t.co) x)
      (fun t => lookupCol [lv, grp.headD []] 1 t.qi t.ci)
      (evalItems db ([lv] ++ [grp.headD []]) grp aggItems)
      corr (keyNames corr.length) [] (by simp) hknd hkl
    simp only [List.nil_append] at hz
    rw [hz, all_eqTrue]; rfl
  have hms : ((crossItems db [] [.derived g] [lv]).filter
        fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn lv.length corr))) =
      ((groupBy (fun c => keyOf lv c corr) kept).filter fun grp => M (grp.headD [])).map
        fun grp => lv ++ [lookupCell (rowOf grp)] := by
    rw [hcross, List.filter_map]
    congr 1
    apply List.filter_congr
    intro grp _; exact hpred grp
  have hcell_empty : CellRelMany db substSpecs
      (lookupCell (evalItems db ([lv] ++ [[]]) [] aggItems)) nullRow := by
    constructor
    · intro al ee hfd
      obtain ⟨e0, he0, hlk⟩ := lookupCell_find_specs db ([lv] ++ [[]]) [] specs hspecs al ee hfd
      rw [hlk, nullRow]
      exact (emptyAgg_props db ([lv] ++ [[]]) [] he0).2.2.1 []
    · intro c hfd
      exact lookupCell_none_specs db ([lv] ++ [[]]) [] specs c hfd
  have hcell_nonempty : ∀ grp : List (Level α),
      CellRelMany db substSpecs
        (lookupCell (evalItems db ([lv] ++ [grp.headD []]) grp aggItems))
        (lookupCell (rowOf grp)) := by
    intro grp
    constructor
    · intro al ee hfd
      obtain ⟨e0, he0, hlk⟩ := lookupCell_find_specs db ([lv] ++ [grp.headD []]) grp specs hspecs al ee hfd
      have hal_mem : al ∈ specs.map (fun (_, a, _) => a) := by
        have hmem := List.mem_of_find?_eq_some hfd
        simp only [substSpecs, List.mem_map] at hmem ⊢
        obtain ⟨⟨e', a', ee'⟩, hm, heq⟩ := hmem
        simp only [Prod.mk.injEq] at heq
        exact ⟨(e', a', ee'), hm, heq.1⟩
      have hlk_row : lookupCell (rowOf grp) al = lookupCell (evalItems db ([lv] ++ [grp.headD []]) grp aggItems) al := by
        unfold rowOf
        rw [lookupCell_append_eq _ _ al]
        intro x hx hxa
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
        exact hkdisj pr.2 (List.of_mem_zip hpr).2 al hal_mem hxa
      rw [hlk_row, hlk]
      have hsome := (emptyAgg_props db ([lv] ++ [grp.headD []]) [] he0).2.1 grp
      cases hval : evalExpr db ([lv] ++ [grp.headD []]) grp e0 with
      | none => rw [hval] at hsome; cases hsome
      | some v => rfl
    · intro c hfd
      exact lookupCell_none_specs db ([lv] ++ [grp.headD []]) grp specs c hfd
  rw [hevF]
  simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil, hms]
  by_cases hall : corr.all (fun t => (lookupCol [lv] 0 t.qo t.co).isSome) = true
  · let K := ovOf lv corr
    have hM : ∀ c, M c = decide (keyOf lv c corr = K) := by intro c; simp [M, hall, K]
    have hgk := groupBy_filter_key (fun c => keyOf lv c corr) K [] kept.length kept (Nat.le_refl _)
    have hfilt : (groupBy (fun c => keyOf lv c corr) kept).filter (fun grp => M (grp.headD [])) =
        (groupBy (fun c => keyOf lv c corr) kept).filter (fun grp => decide (keyOf lv (grp.headD []) corr = K)) :=
      List.filter_congr fun grp _ => hM _
    have hkeptM : kept.filter M = kept.filter (fun c => decide (keyOf lv c corr = K)) :=
      List.filter_congr fun c _ => hM c
    rw [hfilt, hgk, hkeptM]
    by_cases hY : (kept.filter fun c => decide (keyOf lv c corr = K)).isEmpty = true
    · have hnil : kept.filter (fun c => decide (keyOf lv c corr = K)) = [] := List.isEmpty_iff.mp hY
      simp only [hY, ↓reduceIte, List.map_nil, List.isEmpty_nil, List.map_cons, hnil, List.headD_nil]
      exact .cons ⟨lv, [], _, nullRow, rfl, (List.append_nil _).symm, (List.append_nil _).symm, hcell_empty⟩ .nil
    · simp only [hY, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.isEmpty_cons]
      exact .cons ⟨lv, [], _, _, rfl, (List.append_nil _).symm, (List.append_nil _).symm, hcell_nonempty _⟩ .nil
  · have hM : ∀ c, M c = false := by intro c; simp [M, hall]
    have hfilt : (groupBy (fun c => keyOf lv c corr) kept).filter (fun grp => M (grp.headD [])) = [] :=
      List.filter_eq_nil_iff.mpr fun grp _ => by simp [hM]
    have hkeptM : kept.filter M = [] := List.filter_eq_nil_iff.mpr fun c _ => by simp [hM]
    rw [hfilt, hkeptM]
    simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte, List.map_cons, List.headD_nil]
    exact .cons ⟨lv, [], _, nullRow, rfl, (List.append_nil _).symm, (List.append_nil _).symm, hcell_empty⟩ .nil

theorem fromSplits_spec : ∀ {froms : List From} {L : List From} {f : From} {R : List From},
    (L, f, R) ∈ fromSplits froms → froms = L ++ [f] ++ R
  | [], _, _, _, h => by simp [fromSplits] at h
  | x :: rest, L, f, R, h => by
    simp only [fromSplits, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨⟨L', f', R'⟩, hm, rfl, rfl, rfl⟩
    · rfl
    · simp only [List.cons_append, List.cons.injEq, true_and]
      exact fromSplits_spec hm

theorem tryLatAggSplit_sound (db : Tables α) {d items filter grp ord off lim L f R q'}
    (h : tryLatAggSplit d items filter grp ord off lim L f R = some q') :
    evalSelect db [] q' = evalSelect db [] (.mk d items (L ++ [f] ++ R) filter grp ord off lim) := by
  unfold tryLatAggSplit at h
  cases hf : matchAggLateral f with
  | none => simp [hf] at h
  | some mres =>
    rcases mres with ⟨specs, F, conds⟩
    simp only [hf, Option.bind_eq_bind, Option.some_bind] at h
    cases hsplit : splitConds (width L) conds with
    | none => simp [hsplit] at h
    | some sres =>
      rcases sres with ⟨locals, corr⟩
      simp only [hsplit, Option.some_bind] at h
      split at h
      · rename_i hok
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨hcorr, hF⟩, hR⟩, hnd⟩, hitems⟩, hfilt⟩, hgrp⟩ := hok
        let p := width L
        let substSpecs := specs.map fun x => (x.2.1, x.2.2)
        let aggItems := specs.map fun x => (x.1, x.2.1)
        let g := (groupedLatAgg aggItems F locals corr).shiftDown 0
        have hindep : ∀ pr ∈ substSpecs, ∀ S gr, evalExpr db S gr pr.2 = evalExpr db [] [] pr.2 := by
          intro pr hmem S gr
          simp only [substSpecs, List.mem_map] at hmem
          obtain ⟨⟨e0, a0, ee0⟩, hm, rfl⟩ := hmem
          have he0 : emptyAggExpr e0 = some ee0 := by
            unfold matchAggLateral at hf
            split at hf <;> (try cases hf)
            all_goals
              split at hf
              · cases hf
              · rename_i qItems _ _ _
                cases hmapM : qItems.mapM (fun (it : Expr × String) => (emptyAggExpr it.1).map fun ee => (it.1, it.2, ee)) with
                | none => simp [hmapM] at hf
                | some ss =>
                  simp only [hmapM, Option.map_some', Option.some.injEq, Prod.mk.injEq] at hf
                  obtain ⟨rfl, _, _⟩ := hf
                  exact (mapM_emptyAgg_spec qItems ss hmapM).1 (e0, a0, ee0) hm
          exact (emptyAgg_props db [] S he0).2.2.2 gr
        have hmid : Forall2 (LevRelMany db p substSpecs)
            (evalFroms db [] (L ++ [f]) [[]])
            (evalFroms db [] (L ++ [.leftJoin [.derived g] (joinOn p corr)]) [[]]) := by
          rw [evalFroms_append, evalFroms_append]
          have hflat : ∀ (fr : From) (xs : List (Level α)),
              evalFroms db [] [fr] xs = xs.flatMap fun lv => evalFroms db [] [fr] [lv] := by
            intro fr xs; cases fr <;> simp [evalFroms]
          rw [hflat f, hflat (.leftJoin [.derived g] (joinOn p corr))]
          apply Forall2.flatMap_same
          intro lv hlv
          obtain ⟨ext, hext, hlen⟩ := evalFroms_prefix db [] L [] lv hlv
          have hl : lv.length = p := by rw [hext, List.nil_append, hlen]
          have h1 := evalFroms_latAgg_single db lv f specs F conds locals corr hf (by simpa [hl] using hsplit) hcorr hF hnd
          simpa [hl] using h1
        have hrows : Forall2 (LevRelMany db p substSpecs)
            (evalFroms db [] (L ++ [f] ++ R) [[]])
            (evalFroms db [] (L ++ [.leftJoin [.derived g] (joinOn p corr)] ++ R) [[]]) := by
          have ha := evalFroms_append db [] (L ++ [f]) R [[]]
          have hb := evalFroms_append db [] (L ++ [.leftJoin [.derived g] (joinOn p corr)]) R [[]]
          rw [ha, hb]
          exact evalFroms_top_noColMany db R hR hmid
        have hkept := Forall2.filter (p := fun lv => holdsAll db ([] ++ [lv]) filter)
          (q := fun lv => holdsAll db ([] ++ [lv]) (exprsSubstLatAgg p substSpecs filter))
          (fun a b hab => (holdsAll_substLatAgg db hindep hfilt hab).symm) hrows
        rcases grp with _ | _ | ⟨k, ks⟩
        · unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
          simp only [Option.map, List.map_map, List.nil_append]
          exact (Forall2.map_eq' (R := LevRelMany db p substSpecs) (fun a b hab =>
            (evalItems_substLatAgg db hindep hitems hab (.cons hab .nil)).symm) hkept).symm
        · unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
          simp only [latAggGrpOk, Bool.and_eq_true] at hgrp
          simp only [Option.map, exprsSubstLatAgg, exprsFlatMapCols, List.nil_append]
          simp only [List.nil_append] at hkept
          generalize hk1 : ((evalFroms db [] (L ++ [f] ++ R) [[]]).filter fun lv => holdsAll db [lv] filter) = k1 at hkept ⊢
          generalize hk2 : ((evalFroms db [] (L ++ [.leftJoin [.derived g] (joinOn p corr)] ++ R) [[]]).filter fun lv =>
            holdsAll db [lv] (exprsSubstLatAgg p substSpecs filter)) = k2 at hkept ⊢
          cases hkept with
          | nil =>
            simp only [List.headD, List.map_cons, List.map_nil, List.nil_append]
            congr 1
            exact evalItems_substLatAgg_empty db hgrp.1
          | cons h1 hrest =>
            simp only [List.headD, List.map_cons, List.map_nil, List.nil_append]
            congr 1
            exact evalItems_substLatAgg db hindep hitems h1 (.cons h1 hrest)
        · simp only [Option.map, exprsSubstLatAgg, exprsFlatMapCols]
          unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
          simp only [latAggGrpOk] at hgrp
          simp only [List.map_map]
          have hg := Forall2.groupBy (kG := fun cur => evalKeys db ([] ++ [cur]) (k :: ks))
            (kS := fun cur => evalKeys db ([] ++ [cur]) (exprsSubstLatAgg p substSpecs (k :: ks)))
            (fun a b c e hab hce => by
              simp only [List.nil_append, evalKeys_substLatAgg db hindep hgrp hab, evalKeys_substLatAgg db hindep hgrp hce])
            _ (Nat.le_refl _) hkept
          have hg' := hg.imp_mem fun gO gN hmem hrel => And.intro hrel
            (groupBy_nonempty _ _ gN hmem)
          exact (Forall2.map_eq' (fun gO gN hrel => by
            obtain ⟨hrel, hne⟩ := hrel
            cases hrel with
            | nil => exact absurd rfl hne
            | cons hab hrest =>
              simp only [Function.comp_def, List.headD_cons, List.nil_append]
              exact (evalItems_substLatAgg db hindep hitems hab (.cons hab hrest)).symm) hg').symm
      · cases h

theorem tryLatAggSplit_outputNames {d items filter grp ord off lim L f R q'}
    (h : tryLatAggSplit d items filter grp ord off lim L f R = some q') :
    q'.outputNames = items.map Prod.snd := by
  unfold tryLatAggSplit at h
  cases hf : matchAggLateral f with
  | none => simp [hf] at h
  | some mres =>
    simp only [hf, Option.bind_eq_bind, Option.some_bind] at h
    cases hsplit : splitConds (width L) mres.2.2 with
    | none => simp [hsplit] at h
    | some sres =>
      simp only [hsplit, Option.some_bind] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp [Select.outputNames]
      · cases h

theorem latAggStep_sound (db : Tables α) :
    ∀ {q q' : Select}, latAggStep q = some q' → evalSelect db [] q' = evalSelect db [] q
  | .unionAll .., _, h => by simp [latAggStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [latAggStep] at h
    obtain ⟨⟨L, f, R⟩, hmem, htry⟩ := findSome?_some h
    rw [fromSplits_spec hmem]
    exact tryLatAggSplit_sound db htry

theorem latAggStep_outputNames :
    ∀ {q q' : Select}, latAggStep q = some q' → q'.outputNames = q.outputNames
  | .unionAll .., _, h => by simp [latAggStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [latAggStep] at h
    obtain ⟨⟨L, f, R⟩, _, htry⟩ := findSome?_some h
    exact tryLatAggSplit_outputNames htry

theorem latAggIter_sound (db : Tables α) : ∀ (n : Nat) (q : Select),
    evalSelect db [] (latAggIter n q) = evalSelect db [] q
  | 0, _ => rfl
  | n + 1, q => by
    unfold latAggIter
    cases h : latAggStep q with
    | none => rfl
    | some q' => rw [latAggIter_sound db n q', latAggStep_sound db h]

theorem latAggIter_outputNames : ∀ (n : Nat) (q : Select),
    (latAggIter n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold latAggIter
    cases h : latAggStep q with
    | none => rfl
    | some q' => rw [latAggIter_outputNames n q', latAggStep_outputNames h]

/-- **`lateralAggDecorrelate_sound`**: multi-aggregate `LEFT JOIN LATERAL` / `CROSS JOIN LATERAL`
decorrelation preserves exact SQL evaluation on every database. -/
theorem lateralAggDecorrelate_sound (db : Tables α) (q : Query) :
    evalQuery db (lateralAggDecorrelate q) = evalQuery db q :=
  evalSelect_transformDerived (onSelect := latAggSelect) (fun q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact latAggIter_sound db froms.length _
    | unionAll _ _ _ => rfl) q

theorem lateralAggDecorrelate_outputNames (q : Query) :
    (lateralAggDecorrelate q).outputNames = q.outputNames :=
  q.transformDerived_outputNames latAggSelect fun q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact latAggIter_outputNames froms.length _
    | unionAll _ _ _ => rfl

end Sound

end CypherLean.Sql
