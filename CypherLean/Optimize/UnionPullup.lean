import CypherLean.Optimize.PullupDecorrelate

/-!
# Formally Verified `UNION ALL` `LATERAL` Decorrelation

Rewrites correlated `CROSS JOIN LATERAL (q₁ UNION ALL q₂ UNION ALL …)` subqueries —
specifically bounded variable-length hops (`*min..max` with `1 ≤ min < max`) whose
branches have already been flattened by `pullupDecorrelate` — into a single uncorrelated
`UNION ALL` derived table with lifted outer equality filters:

```sql
FROM L
CROSS JOIN LATERAL (
  SELECT items₁ FROM F₁ WHERE locals₁ AND outer.k = inner₁.c
  UNION ALL
  SELECT items₂ FROM F₂ WHERE locals₂ AND outer.k = inner₂.c
) AS t
```

becomes:

```sql
FROM L
CROSS JOIN (
  SELECT items₁, inner₁.c AS __uk0 FROM F₁ WHERE locals₁
  UNION ALL
  SELECT items₂, inner₂.c AS __uk0 FROM F₂ WHERE locals₂
) AS t
WHERE outer.k = t.__uk0
```

`unionPullup_sound` proves exact preservation of rows, multiplicities, NULLs, and order
on every database.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- Recognize `outer.(lvl, qo, co) = inner.(lvl + 1, qi, ci)` (either side first),
with `qo < p`. -/
def matchUnionCorr (lvl p : Nat) : Expr → Option ((Nat × String) × (Nat × String))
  | .cmp .eq (.col l qo co) (.col li qi ci) =>
    if l == lvl && qo < p && li == lvl + 1 then some ((qo, co), (qi, ci))
    else if li == lvl && qi < p && l == lvl + 1 then some ((qi, ci), (qo, co))
    else none
  | _ => none

/-- Split a branch's `WHERE` conjuncts into local conditions (`noLevel lvl`) and
correlation equalities `outer.(lvl, qo, co) = inner.(lvl + 1, qi, ci)`. -/
def splitUnionConds (lvl p : Nat) : List Expr → Option (List Expr × List ((Nat × String) × (Nat × String)))
  | [] => some ([], [])
  | c :: cs =>
    match splitUnionConds lvl p cs with
    | none => none
    | some (ls, eqs) =>
      if c.noLevel lvl then some (c :: ls, eqs)
      else match matchUnionCorr lvl p c with
        | some pr => some (ls, pr :: eqs)
        | none => none

/-- Extract the outer correlation keys `(qo, co)` from the leftmost branch of a `UNION ALL`. -/
def leftmostOuterKeys (lvl p : Nat) : Select → Option (List (Nat × String))
  | .unionAll _ a _ => leftmostOuterKeys lvl p a
  | .mk false _ _ qConds none [] 0 none =>
    match splitUnionConds lvl p qConds with
    | some (_, eqs) => some (eqs.map Prod.fst)
    | none => none
  | _ => none

def unionAliases (n : Nat) : List String := (List.range n).map fun i => s!"__uk{i}"

def unionKeyItems (lvl : Nat) (innerCols : List (Nat × String)) (aliases : List String) :
    List (Expr × String) :=
  (innerCols.zip aliases).map fun pr => (.col (lvl + 1) pr.1.1 pr.1.2, pr.2)

/-- Rewrite a `UNION ALL` tree by removing each branch's correlation equalities and
appending its corresponding inner key columns under `aliases`. Returns the rewritten
`Select` (which has `noLevel lvl = true`) and the original column count. -/
def rewriteUnionTree (lvl p : Nat) (outerKeys : List (Nat × String)) (aliases : List String) :
    Select → Option (Select × Nat)
  | .mk false qItems qFroms qConds none [] 0 none =>
    if fromsNoLevel lvl qFroms && itemsNoLevel lvl qItems then
      match splitUnionConds lvl p qConds with
      | none => none
      | some (locals, eqs) =>
        if eqs.map Prod.fst == outerKeys && decide ((qItems.map Prod.snd ++ aliases).Nodup) then
          some (.mk false (qItems ++ unionKeyItems lvl (eqs.map Prod.snd) aliases) qFroms locals none [] 0 none,
            qItems.length)
        else none
    else none
  | .unionAll names a b =>
    match rewriteUnionTree lvl p outerKeys aliases a, rewriteUnionTree lvl p outerKeys aliases b with
    | some (a', na), some (b', nb) =>
      if na == names.length && nb == names.length && decide ((names ++ aliases).Nodup) then
        some (.unionAll (names ++ aliases) a' b', names.length)
      else none
    | _, _ => none
  | _ => none

/-- Build outer equality filters `outer.(lvl, qo, co) = t.(lvl, p, __uk_i)`. -/
def unionLiftedFilters (lvl p : Nat) (outerKeys : List (Nat × String)) (aliases : List String) :
    List Expr :=
  (outerKeys.zip aliases).map fun pr => .cmp .eq (.col lvl pr.1.1 pr.1.2) (.col lvl p pr.2)

/-- Try pulling up correlation equalities from a `LATERAL (… UNION ALL …)` at split `(L, i, R)`. -/
def tryUnionPullupSplit (lvl : Nat) (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) (L : List From) (i : Item) (R : List From) : Option Select :=
  match i with
  | .lateral (qUnion@(.unionAll _ _ _)) =>
    let p := width L
    match leftmostOuterKeys lvl p qUnion with
    | none => none
    | some outerKeys =>
      if !outerKeys.isEmpty && outerKeys.all (fun k => decide (k.1 < p)) then
        let aliases := unionAliases outerKeys.length
        match rewriteUnionTree lvl p outerKeys aliases qUnion with
        | none => none
        | some (qUnion', _) =>
          if fromsNoColNames lvl p aliases R &&
              itemsNoColNames lvl p aliases items &&
              exprsNoColNames lvl p aliases filter &&
              optExprsNoColNames lvl p aliases grp then
            let qDer := qUnion'.shiftDown lvl
            let lifted := unionLiftedFilters lvl p outerKeys aliases
            some (.mk d items (L ++ [.item (.derived qDer)] ++ R) (filter ++ lifted) grp ord off lim)
          else none
      else none
  | _ => none

def unionPullupStep (lvl : Nat) : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    (itemSplits froms).findSome? fun (L, i, R) =>
      tryUnionPullupSplit lvl d items filter grp ord off lim L i R
  | .unionAll .. => none

def unionPullupIter (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q => match unionPullupStep lvl q with
    | some q' => unionPullupIter lvl n q'
    | none => q

mutual
def unionPullupFroms : List From → List From
  | [] => []
  | .item (.derived q) :: rest => .item (.derived (unionPullup q)) :: unionPullupFroms rest
  | .item i :: rest => .item i :: unionPullupFroms rest
  | .leftJoin is on :: rest => .leftJoin (unionPullupItems is) on :: unionPullupFroms rest

def unionPullupItems : List Item → List Item
  | [] => []
  | .derived q :: rest => .derived (unionPullup q) :: unionPullupItems rest
  | i :: rest => i :: unionPullupItems rest

/-- Top-level `UNION ALL` `LATERAL` decorrelation pass (recurses into `.derived` and `.unionAll`). -/
def unionPullup : Query → Query
  | .unionAll names a b => .unionAll names (unionPullup a) (unionPullup b)
  | .mk d items froms filter grp ord off lim =>
    let q' := Select.mk d items (unionPullupFroms froms) filter grp ord off lim
    unionPullupIter 0 froms.length q'
end

/-! ## Soundness -/

section Sound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem cmpCell_eq_comm_u (a b : Option α) : cmpCell .eq a b = cmpCell .eq b a := by
  cases a <;> cases b <;> simp [cmpCell, cmpVal, eq_comm]

private theorem all_congr_u {β : Type} {l : List β} {f g : β → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem flatMap_congr_u {β γ : Type} {xs : List β} {f g : β → List γ}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem Forall2_flatMap_same_u {β γ : Type} {R : γ → γ → Prop} {f g : β → List γ} :
    ∀ {xs : List β}, (∀ x ∈ xs, Forall2 R (f x) (g x)) → Forall2 R (xs.flatMap f) (xs.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact Forall2.append (h x (List.mem_cons_self ..)) (Forall2_flatMap_same_u fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem Forall2_map_same_u {β γ : Type} {R : γ → γ → Prop} {f g : β → γ}
    (h : ∀ x, R (f x) (g x)) : ∀ xs : List β, Forall2 R (xs.map f) (xs.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (Forall2_map_same_u h xs)

private theorem findSome?_some_u {β γ : Type} {f : β → Option γ} {y : γ} :
    ∀ {xs : List β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | none =>
      rw [hx] at h
      obtain ⟨z, hz, hfz⟩ := findSome?_some_u h
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    | some v =>
      rw [hx] at h
      cases h
      exact ⟨x, List.mem_cons_self .., hx⟩

private theorem matchUnionCorr_spec {lvl p : Nat} {c : Expr} {ko ki : Nat × String}
    (h : matchUnionCorr lvl p c = some (ko, ki)) :
    ko.1 < p ∧
    ∀ (db : Tables α) (T : Stack α),
      evalExpr db T [] c = evalExpr db T [] (.cmp .eq (.col lvl ko.1 ko.2) (.col (lvl + 1) ki.1 ki.2)) := by
  unfold matchUnionCorr at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hq⟩, rfl⟩ := hc
      exact ⟨hq, fun _ _ => rfl⟩
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, hq⟩, rfl⟩ := hc
        refine ⟨hq, fun db T => ?_⟩
        simp only [evalExpr]
        exact cmpCell_eq_comm_u _ _
      · cases h
  · cases h

private theorem splitUnionConds_spec {lvl p : Nat} :
    ∀ {conds locals : List Expr} {eqs : List ((Nat × String) × (Nat × String))},
      splitUnionConds lvl p conds = some (locals, eqs) →
      exprsNoLevel lvl locals = true ∧
      (∀ pr ∈ eqs, pr.1.1 < p) ∧
      ∀ (db : Tables α) (T : Stack α),
        holdsAll db T conds =
          (holdsAll db T locals &&
            eqs.all fun pr => isTrue (evalExpr db T [] (.cmp .eq (.col lvl pr.1.1 pr.1.2) (.col (lvl + 1) pr.2.1 pr.2.2))))
  | [], locals, eqs, h => by
    simp only [splitUnionConds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, (fun _ hm => by cases hm), (fun _ _ => by simp [holdsAll])⟩
  | c :: cs, locals, eqs, h => by
    simp only [splitUnionConds] at h
    split at h
    · cases h
    · rename_i ls ks hrec
      obtain ⟨hl, heq, hh⟩ := splitUnionConds_spec hrec
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [exprsNoLevel, hc, hl], heq, fun db T => ?_⟩
        simp only [holdsAll, hh db T, Bool.and_assoc]
      · split at h
        · rename_i pr hpr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hq, hev⟩ := matchUnionCorr_spec (α := α) hpr
          refine ⟨hl, ?_, fun db T => ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hq
            · exact heq x hx
          · simp only [holdsAll, hh db T, List.all_cons, hev db T]
            cases isTrue (evalExpr db T [] (.cmp .eq (.col lvl pr.1.1 pr.1.2) (.col (lvl + 1) pr.2.1 pr.2.2))) <;> simp
        · cases h

private theorem itemsNoLevel_unionKeyItems (lvl : Nat) :
    ∀ (ics : List (Nat × String)) (als : List String),
      itemsNoLevel lvl (unionKeyItems lvl ics als) = true
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: rest, _ :: als => by
    have hne : (lvl + 1 != lvl) = true := by simp
    simp only [unionKeyItems, List.zip_cons_cons, List.map_cons, itemsNoLevel, Expr.noLevel, hne, Bool.true_and]
    exact itemsNoLevel_unionKeyItems lvl rest als

private theorem itemsNoLevel_append_u {lvl : Nat} :
    ∀ (xs ys : List (Expr × String)),
      itemsNoLevel lvl xs = true → itemsNoLevel lvl ys = true → itemsNoLevel lvl (xs ++ ys) = true
  | [], _, _, hy => hy
  | (_, _) :: rest, ys, hx, hy => by
    simp only [itemsNoLevel, Bool.and_eq_true] at hx
    simp only [List.cons_append, itemsNoLevel, hx.1, itemsNoLevel_append_u rest ys hx.2 hy, Bool.and_self]

private theorem evalItems_append_u (db : Tables α) (T : Stack α) (g : List (Level α)) :
    ∀ xs ys : List (Expr × String), evalItems db T g (xs ++ ys) = evalItems db T g xs ++ evalItems db T g ys
  | [], _ => rfl
  | (_, _) :: rest, ys => by simp [evalItems, evalItems_append_u db T g rest ys]

private theorem evalItems_length_u (db : Tables α) (T : Stack α) (g : List (Level α)) :
    ∀ xs : List (Expr × String), (evalItems db T g xs).length = xs.length
  | [] => rfl
  | (_, _) :: rest => by simp [evalItems, evalItems_length_u db T g rest]

private theorem evalItems_map_fst_u (db : Tables α) (T : Stack α) (g : List (Level α)) :
    ∀ xs : List (Expr × String), (evalItems db T g xs).map Prod.fst = xs.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [evalItems, evalItems_map_fst_u db T g rest]

private theorem evalItems_unionKeyItems (db : Tables α) (T : Stack α) (g : List (Level α)) (lvl : Nat) :
    ∀ (ics : List (Nat × String)) (als : List String),
      evalItems db T g (unionKeyItems lvl ics als) =
        (ics.zip als).map fun pr => (pr.2, lookupCol T (lvl + 1) pr.1.1 pr.1.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: rest, _ :: als => by
    simp only [unionKeyItems, List.zip_cons_cons, List.map_cons, evalItems, evalExpr]
    exact congrArg (_ :: ·) (evalItems_unionKeyItems db T g lvl rest als)

private theorem orderRows_nil_u (rows : List (OutRow α)) : orderRows [] rows = rows := sortBy_never rows

private theorem lookupCell_append_right_u (xs ys : OutRow α) (nm : String)
    (h : ∀ p ∈ xs, p.1 ≠ nm) : lookupCell (xs ++ ys) nm = lookupCell ys nm := by
  unfold lookupCell
  rw [List.find?_append, List.find?_eq_none.mpr (fun x hx => by simpa using h x hx)]
  rfl

private theorem lookupCell_nodup_u :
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
      exact lookupCell_nodup_u hnd.2 h

private theorem rowAgree_append_u (orig extra : OutRow α) (aliases : List String)
    (hextra : extra.map Prod.fst = aliases) :
    RowAgree aliases (lookupCell orig) (lookupCell (orig ++ extra)) := by
  intro col hnot
  unfold lookupCell
  rw [List.find?_append]
  cases orig.find? (·.1 == col) with
  | some _ => rfl
  | none =>
    have hnone : extra.find? (·.1 == col) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simp only [beq_iff_eq]
      intro heq
      have hmem : col ∈ aliases := by rw [← hextra]; exact List.mem_map.mpr ⟨x, hx, heq⟩
      have hcon : aliases.contains col = true := List.contains_iff_mem.mpr hmem
      rw [hcon] at hnot
      simp at hnot
    rw [hnone]; rfl

private theorem holdsAll_unionLifted_eq (db : Tables α) (S : Stack α) (lv : Level α)
    (r : Row α) (ext : Level α) :
    ∀ (ks : List (Nat × String)) (als : List String),
      (∀ k ∈ ks, k.1 < lv.length) →
      holdsAll db (S ++ [lv ++ [r] ++ ext]) (unionLiftedFilters S.length lv.length ks als) =
        (ks.zip als).all fun pr =>
          isTrue (cmpCell .eq (lookupCol (S ++ [lv]) S.length pr.1.1 pr.1.2) (r pr.2))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, a :: als, hlt => by
    have hk : k.1 < lv.length := hlt k (List.mem_cons_self ..)
    have hrest := holdsAll_unionLifted_eq db S lv r ext ks als (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    have hstep : unionLiftedFilters S.length lv.length (k :: ks) (a :: als) =
        .cmp .eq (.col S.length k.1 k.2) (.col S.length lv.length a) :: unionLiftedFilters S.length lv.length ks als := rfl
    rw [hstep, holdsAll, hrest]
    simp only [List.zip_cons_cons, List.all_cons, evalExpr]
    have h1 : lookupCol (S ++ [lv ++ [r] ++ ext]) S.length k.1 k.2 = lookupCol (S ++ [lv]) S.length k.1 k.2 := by
      simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_left hk]
    have h2 : lookupCol (S ++ [lv ++ [r] ++ ext]) S.length lv.length a = r a := by
      simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
        List.cons_append]
    rw [h1, h2]

private theorem zip_all_lookup_u (db : Tables α) (S : Stack α) (lv c : Level α)
    (orig : OutRow α) :
    ∀ (eqs : List ((Nat × String) × (Nat × String))) (als : List String),
      als.length = eqs.length → als.Nodup → (∀ x ∈ orig, x.1 ∉ als) →
      ((eqs.map Prod.fst).zip als).all (fun pr =>
        isTrue (cmpCell .eq (lookupCol (S ++ [lv]) S.length pr.1.1 pr.1.2)
          (lookupCell (orig ++ ((eqs.map Prod.snd).zip als).map fun q =>
            (q.2, lookupCol (S ++ [lv, c]) (S.length + 1) q.1.1 q.1.2)) pr.2))) =
      eqs.all (fun pr => isTrue (evalExpr db (S ++ [lv, c]) []
        (.cmp .eq (.col S.length pr.1.1 pr.1.2) (.col (S.length + 1) pr.2.1 pr.2.2))))
  | [], _, _, _, _ => by simp
  | _ :: _, [], hl, _, _ => by simp at hl
  | pr :: rest, a :: als, hl, hnd, hdisj => by
    have ha_not : a ∉ als := (List.nodup_cons.mp hnd).1
    have hals_nd : als.Nodup := (List.nodup_cons.mp hnd).2
    have hhead : lookupCell (orig ++ (a, lookupCol (S ++ [lv, c]) (S.length + 1) pr.2.1 pr.2.2) ::
        ((rest.map Prod.snd).zip als).map fun q =>
          (q.2, lookupCol (S ++ [lv, c]) (S.length + 1) q.1.1 q.1.2)) a =
        lookupCol (S ++ [lv, c]) (S.length + 1) pr.2.1 pr.2.2 := by
      rw [lookupCell_append_right_u orig _ a (fun x hx heq => hdisj x hx (heq ▸ List.mem_cons_self ..))]
      simp [lookupCell]
    have houter : lookupCol (S ++ [lv]) S.length pr.1.1 pr.1.2 =
        lookupCol (S ++ [lv, c]) S.length pr.1.1 pr.1.2 := by
      have hss : S ++ [lv, c] = (S ++ [lv]) ++ [c] := by simp [List.append_assoc]
      rw [hss]
      simp only [lookupCol, List.getElem?_append_left (show S.length < (S ++ [lv]).length by simp)]
    have hrest := zip_all_lookup_u db S lv c
      (orig ++ [(a, lookupCol (S ++ [lv, c]) (S.length + 1) pr.2.1 pr.2.2)])
      rest als (by simpa using hl) hals_nd
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact fun hm => hdisj x hx (List.mem_cons_of_mem _ hm)
        · simp at hx; subst hx; exact ha_not)
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, evalExpr]
    rw [hhead, houter]
    simp only [List.append_assoc, List.singleton_append] at hrest
    rw [hrest]
    simp only [evalExpr]

/-- Key structural invariant for `rewriteUnionTree`: every output row of `q'` has
length `n + aliases.length`, its column names end with `aliases` (disjoint from the first `n` names),
`q'.noLevel S.length = true`, and filtering `evalSelect db (S ++ [lv]) q'` by `unionLiftedFilters`
matches `evalSelect db (S ++ [lv]) q` row-for-row via `rO = rN.take n`. -/
private theorem rewriteUnionTree_spec (db : Tables α) (S : Stack α) (lv : Level α)
    (outerKeys : List (Nat × String)) (aliases : List String)
    (hlen_al : aliases.length = outerKeys.length)
    (hlt_keys : ∀ k ∈ outerKeys, k.1 < lv.length) :
    ∀ {q q' : Select} {n : Nat},
      rewriteUnionTree S.length lv.length outerKeys aliases q = some (q', n) →
      q'.noLevel S.length = true ∧
      (∀ row ∈ evalSelect db (S ++ [lv]) q',
        row.length = n + aliases.length ∧
        (row.drop n).map Prod.fst = aliases ∧
        ∀ x ∈ row.take n, x.1 ∉ aliases) ∧
      Forall2 (fun rO rN => rO = rN.take n)
        (evalSelect db (S ++ [lv]) q)
        ((evalSelect db (S ++ [lv]) q').filter fun rN =>
          holdsAll db (S ++ [lv ++ [lookupCell rN]]) (unionLiftedFilters S.length lv.length outerKeys aliases))
  | .mk true .., _, _, h => by simp [rewriteUnionTree] at h
  | .mk false _ _ _ (some _) .., _, _, h => by simp [rewriteUnionTree] at h
  | .mk false _ _ _ none (_ :: _) .., _, _, h => by simp [rewriteUnionTree] at h
  | .mk false _ _ _ none [] (_ + 1) _, _, _, h => by simp [rewriteUnionTree] at h
  | .mk false _ _ _ none [] 0 (some _), _, _, h => by simp [rewriteUnionTree] at h
  | .mk false qItems qFroms qConds none [] 0 none, q', n, h => by
    simp only [rewriteUnionTree] at h
    split at h
    · rename_i hFI
      split at h
      · cases h
      · rename_i locals eqs hsp
        split at h
        · rename_i hok
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFI hok
          obtain ⟨hF, hQI⟩ := hFI
          obtain ⟨heqs_keys, hnd⟩ := hok
          obtain ⟨hloc_no, _, hconds_eq⟩ := splitUnionConds_spec (α := α) hsp
          have hal_nd : aliases.Nodup := (List.pairwise_append.mp hnd).2.1
          have hdisj_names : ∀ x ∈ qItems.map Prod.snd, x ∉ aliases := fun x hx hm =>
            (List.pairwise_append.mp hnd).2.2 x hx x hm rfl
          have heqs_len : aliases.length = eqs.length := by
            rw [hlen_al, ← heqs_keys, List.length_map]
          have hno : (Select.mk false (qItems ++ unionKeyItems S.length (eqs.map Prod.snd) aliases)
              qFroms locals none [] 0 none).noLevel S.length = true := by
            simp only [Select.noLevel, optExprsNoLevel, hF, hloc_no,
              itemsNoLevel_append_u _ _ hQI (itemsNoLevel_unionKeyItems S.length _ _), Bool.and_self]
          have hss : ∀ c : Level α, S ++ [lv] ++ [c] = S ++ [lv, c] := fun c => by simp [List.append_assoc]
          refine ⟨hno, ?_, ?_⟩
          · intro row hrow
            simp only [evalSelect, window, orderRows_nil_u, List.drop_zero, Bool.false_eq_true, if_false,
              List.map_map, Function.comp_def, hss, List.mem_map] at hrow
            obtain ⟨c, _, rfl⟩ := hrow
            rw [evalItems_append_u, evalItems_unionKeyItems]
            have hlen1 : (evalItems db (S ++ [lv, c]) [c] qItems).length = qItems.length :=
              evalItems_length_u ..
            have hlen2 : (((eqs.map Prod.snd).zip aliases).map fun pr =>
                (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)).length = aliases.length := by
              simp [heqs_len]
            refine ⟨by rw [List.length_append, hlen1, hlen2], ?_, ?_⟩
            · rw [← hlen1, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append, List.map_map]
              have : (Prod.fst ∘ fun pr : (Nat × String) × String =>
                (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)) = Prod.snd := rfl
              rw [this, List.map_snd_zip (by simp [heqs_len])]
            · rw [← hlen1, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              intro x hx
              have : x.1 ∈ qItems.map Prod.snd := by
                rw [← evalItems_map_fst_u db (S ++ [lv, c]) [c] qItems]
                exact List.mem_map.mpr ⟨x, hx, rfl⟩
              exact hdisj_names x.1 this
          · simp only [evalSelect, window, orderRows_nil_u, List.drop_zero, Bool.false_eq_true, if_false,
              List.map_map, Function.comp_def, hss, List.filter_map]
            let keptLoc := (evalFroms db (S ++ [lv]) qFroms [[]]).filter fun c => holdsAll db (S ++ [lv, c]) locals
            have hlat_f : (evalFroms db (S ++ [lv]) qFroms [[]]).filter (fun c => holdsAll db (S ++ [lv, c]) qConds) =
                keptLoc.filter fun c => eqs.all fun pr =>
                  isTrue (evalExpr db (S ++ [lv, c]) [] (.cmp .eq (.col S.length pr.1.1 pr.1.2) (.col (S.length + 1) pr.2.1 pr.2.2))) := by
              rw [List.filter_filter]
              apply List.filter_congr
              intro c _
              rw [hconds_eq db (S ++ [lv, c]), Bool.and_comm]
            have hder_f : keptLoc.filter (fun c =>
                holdsAll db (S ++ [lv ++ [lookupCell (evalItems db (S ++ [lv, c]) [c]
                  (qItems ++ unionKeyItems S.length (eqs.map Prod.snd) aliases))]])
                  (unionLiftedFilters S.length lv.length outerKeys aliases)) =
                keptLoc.filter fun c => eqs.all fun pr =>
                  isTrue (evalExpr db (S ++ [lv, c]) [] (.cmp .eq (.col S.length pr.1.1 pr.1.2) (.col (S.length + 1) pr.2.1 pr.2.2))) := by
              apply List.filter_congr
              intro c _
              have hha := holdsAll_unionLifted_eq db S lv
                (lookupCell (evalItems db (S ++ [lv, c]) [c] (qItems ++ unionKeyItems S.length (eqs.map Prod.snd) aliases)))
                [] outerKeys aliases hlt_keys
              simp only [List.append_nil] at hha
              rw [hha, evalItems_append_u, evalItems_unionKeyItems, ← heqs_keys]
              apply zip_all_lookup_u db S lv c _ eqs aliases heqs_len hal_nd
              intro x hx
              have : x.1 ∈ qItems.map Prod.snd := by
                rw [← evalItems_map_fst_u db (S ++ [lv, c]) [c] qItems]
                exact List.mem_map.mpr ⟨x, hx, rfl⟩
              exact hdisj_names x.1 this
            rw [hlat_f, hder_f]
            apply Forall2_map_same_u
            intro c
            rw [evalItems_append_u]
            have hlen1 : (evalItems db (S ++ [lv, c]) [c] qItems).length = qItems.length :=
              evalItems_length_u ..
            rw [← hlen1, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        · cases h
    · cases h
  | .unionAll names a b, q', n, h => by
    simp only [rewriteUnionTree] at h
    split at h
    · rename_i a' na b' nb ha hb
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        obtain ⟨⟨hna, hnb⟩, hnd⟩ := hok
        subst hna; subst hnb
        obtain ⟨hnoA, hrowA, hrelA⟩ := rewriteUnionTree_spec db S lv outerKeys aliases hlen_al hlt_keys ha
        obtain ⟨hnoB, hrowB, hrelB⟩ := rewriteUnionTree_spec db S lv outerKeys aliases hlen_al hlt_keys hb
        have hdisj_names : ∀ x ∈ names, x ∉ aliases := fun x hx hm =>
          (List.pairwise_append.mp hnd).2.2 x hx x hm rfl
        have hrelabel_split : ∀ (r : OutRow α),
            r.length = names.length + aliases.length →
            (r.drop names.length).map Prod.fst = aliases →
            (names ++ aliases).zip (r.map Prod.snd) =
              names.zip ((r.take names.length).map Prod.snd) ++ r.drop names.length := by
          intro r hlen hdrop
          have hlt : (r.take names.length).length = names.length := by simp [hlen]
          have hzip_self : ∀ (xs : OutRow α), (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
            intro xs; induction xs with
            | nil => rfl
            | cons p rest ih => simp [ih]
          have hrm : r.map Prod.snd = (r.take names.length).map Prod.snd ++ (r.drop names.length).map Prod.snd := by
            rw [← List.map_append, List.take_append_drop]
          rw [hrm, List.zip_append (by rw [List.length_map, hlt]), ← hdrop, hzip_self]
        have hrelabel_filter : ∀ (rs : List (OutRow α)),
            (∀ r ∈ rs, r.length = names.length + aliases.length ∧ (r.drop names.length).map Prod.fst = aliases ∧
              ∀ x ∈ r.take names.length, x.1 ∉ aliases) →
            (rs.map (fun r => (names ++ aliases).zip (r.map Prod.snd))).filter
              (fun rN => holdsAll db (S ++ [lv ++ [lookupCell rN]]) (unionLiftedFilters S.length lv.length outerKeys aliases)) =
            (rs.filter (fun rN => holdsAll db (S ++ [lv ++ [lookupCell rN]]) (unionLiftedFilters S.length lv.length outerKeys aliases))).map
              (fun r => (names ++ aliases).zip (r.map Prod.snd)) := by
          intro rs hrs
          rw [List.filter_map]
          congr 1
          apply List.filter_congr
          intro r hr
          obtain ⟨hlen, hdrop, htake_disj⟩ := hrs r hr
          simp only [Function.comp_def]
          have h1 := holdsAll_unionLifted_eq db S lv (lookupCell ((names ++ aliases).zip (r.map Prod.snd))) [] outerKeys aliases hlt_keys
          have h2 := holdsAll_unionLifted_eq db S lv (lookupCell r) [] outerKeys aliases hlt_keys
          simp only [List.append_nil] at h1 h2
          rw [h1, h2]
          apply all_congr_u
          intro pr hpr
          have hal_mem : pr.2 ∈ aliases := (List.of_mem_zip hpr).2
          rw [hrelabel_split r hlen hdrop]
          have hl1 : lookupCell (names.zip ((r.take names.length).map Prod.snd) ++ r.drop names.length) pr.2 =
              lookupCell (r.drop names.length) pr.2 := by
            apply lookupCell_append_right_u
            intro x hx heq
            have : x.1 ∈ names := (List.of_mem_zip hx).1
            exact hdisj_names x.1 this (heq ▸ hal_mem)
          have hl2 : lookupCell r pr.2 = lookupCell (r.drop names.length) pr.2 := by
            have hr : r = r.take names.length ++ r.drop names.length := (List.take_append_drop names.length r).symm
            have := lookupCell_append_right_u (r.take names.length) (r.drop names.length) pr.2
              (fun x hx heq => htake_disj x hx (heq ▸ hal_mem))
            rwa [← hr] at this
          rw [hl1, hl2]
        have hrelabel_rel : ∀ {xs ys : List (OutRow α)},
            (∀ r ∈ ys, r.length = names.length + aliases.length ∧ (r.drop names.length).map Prod.fst = aliases ∧
              ∀ x ∈ r.take names.length, x.1 ∉ aliases) →
            Forall2 (fun rO rN => rO = rN.take names.length) xs ys →
            Forall2 (fun rO rN => rO = rN.take names.length)
              (xs.map fun r => names.zip (r.map Prod.snd))
              (ys.map fun r => (names ++ aliases).zip (r.map Prod.snd)) := by
          intro xs ys hys hrel
          induction hrel with
          | nil => exact .nil
          | @cons rO rN xs' ys' h1 hrest ih =>
            refine .cons ?_ (ih fun r hr => hys r (List.mem_cons_of_mem _ hr))
            obtain ⟨hlen, hdrop, _⟩ := hys rN (List.mem_cons_self ..)
            dsimp only
            rw [hrelabel_split rN hlen hdrop, h1]
            have hlt : (names.zip ((rN.take names.length).map Prod.snd)).length = names.length := by simp [hlen]
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (Nat.le_of_eq hlt)]
        refine ⟨by simp [Select.noLevel, hnoA, hnoB], ?_, ?_⟩
        · intro row hrow
          simp only [evalSelect, List.mem_append, List.mem_map] at hrow
          rcases hrow with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
          · obtain ⟨hlen, hdrop, _⟩ := hrowA r hr
            rw [hrelabel_split r hlen hdrop]
            have hlt : (names.zip ((r.take names.length).map Prod.snd)).length = names.length := by simp [hlen]
            have hld : (r.drop names.length).length = aliases.length := by simp [hlen]; omega
            refine ⟨by rw [List.length_append, hlt, hld], ?_, ?_⟩
            · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, hdrop]
            · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              intro x hx; exact hdisj_names x.1 (List.of_mem_zip hx).1
          · obtain ⟨hlen, hdrop, _⟩ := hrowB r hr
            rw [hrelabel_split r hlen hdrop]
            have hlt : (names.zip ((r.take names.length).map Prod.snd)).length = names.length := by simp [hlen]
            have hld : (r.drop names.length).length = aliases.length := by simp [hlen]; omega
            refine ⟨by rw [List.length_append, hlt, hld], ?_, ?_⟩
            · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, hdrop]
            · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              intro x hx; exact hdisj_names x.1 (List.of_mem_zip hx).1
        · simp only [evalSelect, List.filter_append]
          rw [hrelabel_filter _ hrowA, hrelabel_filter _ hrowB]
          exact Forall2.append
            (hrelabel_rel (fun r hr => hrowA r (List.mem_filter.mp hr).1) hrelA)
            (hrelabel_rel (fun r hr => hrowB r (List.mem_filter.mp hr).1) hrelB)
      · cases h
    · cases h

theorem tryUnionPullupSplit_sound (db : Tables α) (S : Stack α)
    {d items filter grp ord off lim L i R q'}
    (h : tryUnionPullupSplit S.length d items filter grp ord off lim L i R = some q') :
    evalSelect db S q' = evalSelect db S (.mk d items (L ++ [.item i] ++ R) filter grp ord off lim) := by
  unfold tryUnionPullupSplit at h
  split at h
  · rename_i qUnion names a b
    dsimp only at h
    split at h
    · cases h
    rename_i outerKeys hleft
    split at h
    · rename_i hkeys_ok
      split at h
      · cases h
      rename_i qUnion' n hrew
      split at h
      · rename_i hnc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkeys_ok hnc
        have hlt_keys : ∀ k ∈ outerKeys, k.1 < width L := fun k hk =>
          of_decide_eq_true (List.all_eq_true.mp hkeys_ok.2 k hk)
        let aliases := unionAliases outerKeys.length
        have hal_len : aliases.length = outerKeys.length := by simp [aliases, unionAliases]
        let qDer := qUnion'.shiftDown S.length
        let lifted := unionLiftedFilters S.length (width L) outerKeys aliases
        apply evalSelect_from_mid_agree db S d items L R
          (.lateral (.unionAll names a b)) (.derived qDer) filter lifted grp ord off lim aliases
          ?_ ?_ hnc.1.1.1 hnc.1.1.2 hnc.1.2 hnc.2
        · -- `hmid`
          rw [evalFroms_append, evalFroms_append]
          simp only [evalFroms, List.filter_flatMap]
          apply Forall2_flatMap_same_u
          intro lv hlv
          obtain ⟨ext0, hext0, hlen0⟩ := evalFroms_prefix db S L [] lv hlv
          have hl : lv.length = width L := by rw [hext0, List.nil_append, hlen0]
          have hrew' : rewriteUnionTree S.length lv.length outerKeys aliases (.unionAll names a b) = some (qUnion', n) := by
            simpa [hl] using hrew
          have hlt' : ∀ k ∈ outerKeys, k.1 < lv.length := by simpa [hl] using hlt_keys
          obtain ⟨hno, hrows, hrel⟩ := rewriteUnionTree_spec db S lv outerKeys aliases hal_len hlt' hrew'
          have hshift := evalSelect_shiftDown db qUnion' S [] lv hno
          simp only [List.append_nil] at hshift
          simp only [evalItem, qDer, ← hshift, List.map_map, List.filter_map, Function.comp_def]
          have hlifted_eq : lifted = unionLiftedFilters S.length lv.length outerKeys aliases := by simp [lifted, hl]
          rw [hlifted_eq]
          have hrel_ag : Forall2 (LevAgree (width L) aliases)
              ((evalSelect db (S ++ [lv]) (.unionAll names a b)).map fun r => lv ++ [lookupCell r])
              (((evalSelect db (S ++ [lv]) qUnion').filter fun rN =>
                holdsAll db (S ++ [lv ++ [lookupCell rN]]) (unionLiftedFilters S.length lv.length outerKeys aliases)).map
                fun r => lv ++ [lookupCell r]) := by
            have hrel' := hrel.imp_mem fun rO rN hmem heq =>
              And.intro heq (hrows rN (List.mem_filter.mp hmem).1)
            clear hrel
            generalize hl1 : evalSelect db (S ++ [lv]) (.unionAll names a b) = l1 at hrel' ⊢
            generalize hl2 : (evalSelect db (S ++ [lv]) qUnion').filter (fun rN =>
              holdsAll db (S ++ [lv ++ [lookupCell rN]]) (unionLiftedFilters S.length lv.length outerKeys aliases)) = l2 at hrel' ⊢
            clear hl1 hl2
            induction hrel' with
            | nil => exact .nil
            | @cons rO rN xs ys h1 hrest ih =>
              refine .cons ?_ ih
              obtain ⟨rfl, _, hdrop, _⟩ := h1
              refine ⟨lv, [], lookupCell (rN.take n), lookupCell rN, hl,
                (List.append_nil _).symm, (List.append_nil _).symm, ?_⟩
              have hag := rowAgree_append_u (rN.take n) (rN.drop n) aliases hdrop
              rwa [List.take_append_drop] at hag
          exact hrel_ag
        · -- `hlifted_inv`
          intro cur hcur ext
          rw [evalFroms_append] at hcur
          simp only [evalFroms, List.mem_flatMap, List.mem_map] at hcur
          obtain ⟨lv, hlv, r, _, rfl⟩ := hcur
          obtain ⟨ext0, hext0, hlen0⟩ := evalFroms_prefix db S L [] lv hlv
          have hl : lv.length = width L := by rw [hext0, List.nil_append, hlen0]
          have hlt' : ∀ k ∈ outerKeys, k.1 < lv.length := by simpa [hl] using hlt_keys
          have hlifted_eq : lifted = unionLiftedFilters S.length lv.length outerKeys aliases := by simp [lifted, hl]
          rw [hlifted_eq]
          have h1 := holdsAll_unionLifted_eq db S lv r ext outerKeys aliases hlt'
          have h2 := holdsAll_unionLifted_eq db S lv r [] outerKeys aliases hlt'
          simp only [List.append_nil] at h2
          rw [h1, h2]
      · cases h
    · cases h
  · cases h

theorem tryUnionPullupSplit_outputNames {lvl d items filter grp ord off lim L i R q'}
    (h : tryUnionPullupSplit lvl d items filter grp ord off lim L i R = some q') :
    q'.outputNames = items.map Prod.snd := by
  unfold tryUnionPullupSplit at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

theorem unionPullupStep_sound (db : Tables α) (S : Stack α) :
    ∀ {q q' : Select}, unionPullupStep S.length q = some q' → evalSelect db S q' = evalSelect db S q
  | .unionAll .., _, h => by simp [unionPullupStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [unionPullupStep] at h
    obtain ⟨⟨L, i, R⟩, hmem, htry⟩ := findSome?_some_u h
    rw [itemSplits_spec hmem]
    exact tryUnionPullupSplit_sound db S htry

theorem unionPullupStep_outputNames {lvl : Nat} :
    ∀ {q q' : Select}, unionPullupStep lvl q = some q' → q'.outputNames = q.outputNames
  | .unionAll .., _, h => by simp [unionPullupStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [unionPullupStep] at h
    obtain ⟨⟨L, i, R⟩, _, htry⟩ := findSome?_some_u h
    exact tryUnionPullupSplit_outputNames htry

theorem unionPullupIter_sound (db : Tables α) (S : Stack α) : ∀ (n : Nat) (q : Select),
    evalSelect db S (unionPullupIter S.length n q) = evalSelect db S q
  | 0, _ => rfl
  | n + 1, q => by
    unfold unionPullupIter
    cases h : unionPullupStep S.length q with
    | none => rfl
    | some q' => rw [unionPullupIter_sound db S n q', unionPullupStep_sound db S h]

theorem unionPullupIter_outputNames (lvl : Nat) : ∀ (n : Nat) (q : Select),
    (unionPullupIter lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold unionPullupIter
    cases h : unionPullupStep lvl q with
    | none => rfl
    | some q' => rw [unionPullupIter_outputNames lvl n q', unionPullupStep_outputNames h]

private theorem unionPullupItems_map_nullRow :
    ∀ is : List Item, (unionPullupItems is).map (fun _ => nullRow (α := α)) =
      is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | .derived _ :: rest => by simp [unionPullupItems, unionPullupItems_map_nullRow rest]
  | .table _ :: rest => by simp [unionPullupItems, unionPullupItems_map_nullRow rest]
  | .lateral _ :: rest => by simp [unionPullupItems, unionPullupItems_map_nullRow rest]
  | .unnest _ :: rest => by simp [unionPullupItems, unionPullupItems_map_nullRow rest]
  | .recTrail .. :: rest => by simp [unionPullupItems, unionPullupItems_map_nullRow rest]
  | .magicRecTrail .. :: rest => by simp [unionPullupItems, unionPullupItems_map_nullRow rest]

private def UnionPullP (db : Tables α) (n : Nat) : Prop :=
  (∀ q : Select, sizeOf q ≤ n → evalSelect db [] (unionPullup q) = evalSelect db [] q) ∧
  (∀ (fs : List From) (acc : List (Level α)), sizeOf fs ≤ n →
    evalFroms db [] (unionPullupFroms fs) acc = evalFroms db [] fs acc) ∧
  (∀ (is : List Item) (acc : List (Level α)), sizeOf is ≤ n →
    crossItems db [] (unionPullupItems is) acc = crossItems db [] is acc)

private theorem unionPullup_aux (db : Tables α) : ∀ n, UnionPullP db n := fun n =>
  Nat.strongRecOn (motive := UnionPullP db) n fun n ih => by
    have ihQ := fun {m} (hm : m < n) => (ih m hm).1
    have ihF := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihI := fun {m} (hm : m < n) => (ih m hm).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro q hsz
      cases q with
      | unionAll names a b =>
        simp only [unionPullup, evalSelect,
          ihQ (by simp at hsz; omega) a (Nat.le_refl _),
          ihQ (by simp at hsz; omega) b (Nat.le_refl _)]
      | mk d items froms filter grp ord off lim =>
        simp only [unionPullup]
        have hiter := unionPullupIter_sound db [] froms.length
          (Select.mk d items (unionPullupFroms froms) filter grp ord off lim)
        simp only [List.length_nil] at hiter
        rw [hiter]
        apply evalSelect_mk_congr db [] [] d items items (unionPullupFroms froms) froms
          filter filter grp grp ord off lim
        · rw [ihF (by simp at hsz; omega) froms [[]] (Nat.le_refl _)]
        · intro _; rfl
        · intro _; rfl
    · intro fs acc hsz
      cases fs with
      | nil => rfl
      | cons f rest =>
        cases f with
        | item i =>
          cases i with
          | derived q =>
            simp only [unionPullupFroms, evalFroms]
            rw [ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)]
            congr 1
            apply flatMap_congr_u
            intro lv _
            simp only [evalItem, ihQ (by simp at hsz; omega) q (Nat.le_refl _)]
          | table _ =>
            simp only [unionPullupFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | lateral _ =>
            simp only [unionPullupFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | unnest _ =>
            simp only [unionPullupFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | recTrail _ _ _ _ _ _ _ _ _ _ _ _ =>
            simp only [unionPullupFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | magicRecTrail _ _ _ _ _ _ _ _ _ _ =>
            simp only [unionPullupFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | leftJoin is on =>
          simp only [unionPullupFroms, evalFroms]
          rw [ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)]
          congr 1
          apply flatMap_congr_u
          intro lv _
          rw [ihI (by simp at hsz; omega) is [lv] (Nat.le_refl _), unionPullupItems_map_nullRow]
    · intro is acc hsz
      cases is with
      | nil => rfl
      | cons i rest =>
        cases i with
        | derived q =>
          simp only [unionPullupItems, crossItems]
          rw [ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)]
          congr 1
          apply flatMap_congr_u
          intro lv _
          simp only [evalItem, ihQ (by simp at hsz; omega) q (Nat.le_refl _)]
        | table _ =>
          simp only [unionPullupItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | lateral _ =>
          simp only [unionPullupItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | unnest _ =>
          simp only [unionPullupItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | recTrail _ _ _ _ _ _ _ _ _ _ _ _ =>
          simp only [unionPullupItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | magicRecTrail _ _ _ _ _ _ _ _ _ _ =>
          simp only [unionPullupItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)

/-- **`unionPullup_sound`**: `UNION ALL` `LATERAL` decorrelation is exact on every database. -/
theorem unionPullup_sound (db : Tables α) (q : Query) :
    evalQuery db (unionPullup q) = evalQuery db q :=
  (unionPullup_aux db (sizeOf q)).1 q (Nat.le_refl _)

theorem unionPullup_outputNames : ∀ q : Query, (unionPullup q).outputNames = q.outputNames
  | .unionAll .. => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [unionPullup]
    rw [unionPullupIter_outputNames]
    rfl

end Sound

end CypherLean.Sql

