import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.ConstProp

/-!
# Verified PK-FK Join Elimination Inside `LEFT JOIN` and PK Self-Join Elimination

Two verified join-elimination passes extending `JoinElim.lean`:

1. **`leftJoinElim`**: Inside a `From.leftJoin is on`, when an edge table at position `i`
   is followed within the same `LEFT JOIN` by its endpoint node table at position `j > i`
   equated on the full FK/PK in `on`, and only key columns of `(lvl, j)` are read anywhere
   in the query, eliminate the node table from `is`, strip the eliminated FK/PK equalities
   from `on`, and remap `(lvl, j)` keys to `(lvl, i)` FKs (shifting `p > j` down by 1).
   In both the matched case (`nr pk = er fk` by `RefIntegrity` + `ValidDb`) and the
   unmatched NULL-padded case (`nullRow pk = none = nullRow fk`), `StackRemap` holds.

2. **`selfJoinElim`**: When two inner `.item (.table nodeTbl)` scans at positions `i < j`
   of a node table `nm.table` are equated on their full primary key `nm.key` in `WHERE`,
   `ValidDb` (`UniqueNodeKeys`) forces the two rows to be identical (`nr = er` on every
   column). Eliminate position `j`, drop the tautological PK equalities from `WHERE`, and
   remap every column of `(lvl, j)` to `(lvl, i)` (shifting `p > j` down by 1).

Main theorems:
- `leftJoinElim_sound`, `leftJoinElim_outputNames`
- `selfJoinElim_sound`, `selfJoinElim_outputNames`
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Part 1: PK-FK join elimination inside `LEFT JOIN` -/

/-- Flatten top-level `AND` conjuncts of an `ON` expression. -/
def flattenAndExpr : Expr → List Expr
  | .and a b => flattenAndExpr a ++ flattenAndExpr b
  | e => [e]

/-- Remove eliminated key equalities from an `ON` expression, simplifying `AND TRUE`. -/
def stripOnKeyEqs (lvl i j : Nat) (pairs : List (String × String)) : Expr → Expr
  | .and a b =>
    match stripOnKeyEqs lvl i j pairs a, stripOnKeyEqs lvl i j pairs b with
    | .lit (.bool true), b' => b'
    | a', .lit (.bool true) => a'
    | a', b' => .and a' b'
  | e => if isElimKeyEq lvl i j pairs e then .lit (.bool true) else e

/-- Collect `(pos, tableName)` pairs for `.table` items in a `LEFT JOIN` item list. -/
def itemTablePositions : Nat → List Item → List (Nat × String)
  | _, [] => []
  | pos, .table t :: rest => (pos, t) :: itemTablePositions (pos + 1) rest
  | pos, _ :: rest => itemTablePositions (pos + 1) rest

/-- Find an eliminable `(edgePos, pairs, preItems, postItems)` inside a single `LEFT JOIN`. -/
def findLeftJoinItemSplit (m : Mapping) (lvl basePos : Nat)
    (items : List (Expr × String)) (postFroms : List From)
    (on : Expr) (filter : List Expr) (gb : Option (List Expr))
    (preIts : List Item) : List Item → Option (Nat × List (String × String) × List Item × List Item)
  | [] => none
  | .table nodeTbl :: postIts =>
    let j := basePos + preIts.length
    let onFs := flattenAndExpr on
    let hit := (itemTablePositions basePos preIts).findSome? fun (i, edgeTbl) =>
      (findFkEdges m edgeTbl nodeTbl).findSome? fun pairs =>
        let pks := pairs.map Prod.fst
        if hasAllKeyEqs lvl i j onFs pairs &&
           onlyKeyItems lvl j lvl pks postIts &&
           onlyKeyExpr lvl j (lvl + 1) pks on &&
           onlyKeyFroms lvl j lvl pks postFroms &&
           onlyKeyOutItems lvl j (lvl + 1) pks items &&
           onlyKeyExprs lvl j (lvl + 1) pks filter &&
           onlyKeyOptExprs lvl j (lvl + 1) pks gb then
          some (i, pairs, preIts, postIts)
        else none
    match hit with
    | some res => some res
    | none => findLeftJoinItemSplit m lvl basePos items postFroms on filter gb (preIts ++ [.table nodeTbl]) postIts
  | it :: postIts =>
    findLeftJoinItemSplit m lvl basePos items postFroms on filter gb (preIts ++ [it]) postIts

/-- Find a `LEFT JOIN` entry in `froms` containing an eliminable PK-FK node table. -/
def findLeftJoinElimSplit (m : Mapping) (lvl : Nat)
    (items : List (Expr × String)) (filter : List Expr) (gb : Option (List Expr))
    (preFroms : List From) : List From →
    Option (Nat × List (String × String) × List From × List Item × List Item × Expr × List From)
  | [] => none
  | .leftJoin is on :: postFroms =>
    let basePos := fromsWidth preFroms
    match findLeftJoinItemSplit m lvl basePos items postFroms on filter gb [] is with
    | some (i, pairs, preIts, postIts) => some (i, pairs, preFroms, preIts, postIts, on, postFroms)
    | none => findLeftJoinElimSplit m lvl items filter gb (preFroms ++ [.leftJoin is on]) postFroms
  | f :: postFroms =>
    findLeftJoinElimSplit m lvl items filter gb (preFroms ++ [f]) postFroms

/-- One step of PK-FK join elimination inside a `LEFT JOIN`. -/
def leftJoinElimStep (m : Mapping) (lvl : Nat) : Select → Option Select
  | .mk dis items froms filter gb ob off lim =>
    match findLeftJoinElimSplit m lvl items filter gb [] froms with
    | some (i, pairs, preFroms, preIts, postIts, on, postFroms) =>
      let j := fromsWidth preFroms + preIts.length
      let is' := preIts ++ remapItems lvl j i lvl pairs postIts
      let on' := remapExpr lvl j i (lvl + 1) pairs (stripOnKeyEqs lvl i j pairs on)
      some (.mk dis
        (remapOutItems lvl j i (lvl + 1) pairs items)
        (preFroms ++ [.leftJoin is' on'] ++ remapFroms lvl j i lvl pairs postFroms)
        (remapExprs lvl j i (lvl + 1) pairs filter)
        (remapOptExprs lvl j i (lvl + 1) pairs gb)
        ob off lim)
    | none => none
  | .unionAll .. => none

def leftJoinElimLoop (m : Mapping) (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match leftJoinElimStep m lvl q with
    | some q' => leftJoinElimLoop m lvl n q'
    | none => q

def leftJoinElimOnSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => leftJoinElimLoop m lvl (fromsWidth froms) q
  | q => q

/-- Certified PK-FK join elimination inside `LEFT JOIN` blocks across a full SQL query. -/
def leftJoinElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (leftJoinElimOnSelect m) 0

private theorem leftJoinElimStep_outputNames (m : Mapping) (lvl : Nat) :
    ∀ {q q' : Select}, leftJoinElimStep m lvl q = some q' → q'.outputNames = q.outputNames
  | .mk dis items froms filter gb ob off lim, q', h => by
    simp only [leftJoinElimStep] at h
    split at h
    · cases h; simp [Select.outputNames, itemsMapCols_names]
    · cases h
  | .unionAll .., _, h => by simp [leftJoinElimStep] at h

private theorem leftJoinElimLoop_outputNames (m : Mapping) (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (leftJoinElimLoop m lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold leftJoinElimLoop
    cases h : leftJoinElimStep m lvl q with
    | none => rfl
    | some q' => rw [leftJoinElimLoop_outputNames m lvl n q', leftJoinElimStep_outputNames m lvl h]

theorem leftJoinElim_outputNames (m : Mapping) (q : Query) :
    (leftJoinElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact leftJoinElimLoop_outputNames m lvl (fromsWidth froms) _
    | unionAll _ _ _ => rfl) 0 q

/-! ## Soundness of `leftJoinElim` -/

section LeftJoinSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem isTrue_andCell' (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases a.bind Scalar.truth with
  | none =>
    cases b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

private theorem isTrue_eq_holdsAll_flattenAnd (db : Tables α) (S : Stack α) :
    ∀ (e : Expr), isTrue (evalExpr db S [] e) = holdsAll db S (flattenAndExpr e)
  | .and a b => by
    simp only [flattenAndExpr, evalExpr, isTrue_andCell', holdsAll_append,
      isTrue_eq_holdsAll_flattenAnd db S a, isTrue_eq_holdsAll_flattenAnd db S b]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .or _ _ | .not _
  | .isNull _ | .isNotNull _ | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _
  | .fn _ _ | .countStar | .agg _ _ | .exists _ | .sub _ | .array _ => by
    simp [flattenAndExpr, holdsAll]

private theorem isTrue_stripOnKeyEqs (db : Tables α) (S : Stack α) (lv : Level α)
    {i j : Nat} {er nr : Row α} {pairs : List (String × String)}
    (hi : lv[i]? = some er) (hj : lv[j]? = some nr)
    (hkv : ∀ pk fk, (pk, fk) ∈ pairs → ∃ v, nr pk = some v ∧ er fk = some v) :
    ∀ (e : Expr),
      isTrue (evalExpr db (S ++ [lv]) [] (stripOnKeyEqs S.length i j pairs e)) =
      isTrue (evalExpr db (S ++ [lv]) [] e)
  | .and a b => by
    have iha := isTrue_stripOnKeyEqs db S lv hi hj hkv a
    have ihb := isTrue_stripOnKeyEqs db S lv hi hj hkv b
    simp only [stripOnKeyEqs]
    have htrue : isTrue (evalExpr db (S ++ [lv]) [] (.lit (.bool true))) = true := by
      simp [evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
    split
    · rename_i ha'
      simp only [evalExpr, isTrue_andCell']
      rw [← iha, ← ihb, ha', htrue, Bool.true_and]
    · rename_i hb' _
      simp only [evalExpr, isTrue_andCell']
      rw [← iha, ← ihb, hb', htrue, Bool.and_true]
    · rename_i a' b' _ _
      simp only [evalExpr, isTrue_andCell']
      rw [← iha, ← ihb]
  | .cmp op x y => by
    simp only [stripOnKeyEqs]
    split
    · rename_i helim
      have htrue : isTrue (evalExpr db (S ++ [lv]) [] (.lit (.bool true))) = true := by
        simp [evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
      rw [htrue]; symm
      simp only [isElimKeyEq, List.any_eq_true] at helim
      obtain ⟨⟨pk, fk⟩, hmem, hkeq⟩ := helim
      obtain ⟨v, hnr, her⟩ := hkv pk fk hmem
      have hgetS : (S ++ [lv])[S.length]? = some lv := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      cases op with
      | eq =>
        cases x with
        | col l1 p1 c1 =>
          cases y with
          | col l2 p2 c2 =>
            simp only [isKeyEqExpr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkeq
            rcases hkeq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            · simp [evalExpr, lookupCol, hgetS, hi, hj, her, hnr, cmpCell, cmpVal, isTrue_ofBool]
            · simp [evalExpr, lookupCol, hgetS, hi, hj, her, hnr, cmpCell, cmpVal, isTrue_ofBool]
          | _ => simp [isKeyEqExpr] at hkeq
        | _ => simp [isKeyEqExpr] at hkeq
      | _ => simp [isKeyEqExpr] at hkeq
    · rfl
  | .col _ _ _ | .lit _ | .arith _ _ _ | .or _ _ | .not _
  | .isNull _ | .isNotNull _ | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _
  | .fn _ _ | .countStar | .agg _ _ | .exists _ | .sub _ | .array _ => by
    simp [stripOnKeyEqs, isElimKeyEq, isKeyEqExpr]

private theorem onlyKeyExpr_stripOnKeyEqs (lvl i j d : Nat) (pks : List String)
    (pairs : List (String × String)) :
    ∀ (e : Expr), onlyKeyExpr lvl j d pks e = true →
      onlyKeyExpr lvl j d pks (stripOnKeyEqs lvl i j pairs e) = true
  | .and a b, h => by
    simp only [onlyKeyExpr, Expr.allCols, Bool.and_eq_true] at h
    have ha := onlyKeyExpr_stripOnKeyEqs lvl i j d pks pairs a h.1
    have hb := onlyKeyExpr_stripOnKeyEqs lvl i j d pks pairs b h.2
    simp only [stripOnKeyEqs]
    split
    · exact hb
    · exact ha
    · simp [onlyKeyExpr, Expr.allCols, ha, hb]
  | .cmp _ _ _, h => by
    simp only [stripOnKeyEqs]
    split
    · rfl
    · exact h
  | .col _ _ _, h | .lit _, h | .arith _ _ _, h | .or _ _, h | .not _, h
  | .isNull _, h | .isNotNull _, h | .caseWhen _ _, h | .size _, h | .abs _, h | .strPred _ _ _, h
  | .fn _ _, h | .countStar, h | .agg _ _, h | .exists _, h | .sub _, h | .array _, h => by
    simp only [stripOnKeyEqs]
    split
    · rfl
    · exact h

private theorem crossItems_tablePositions (db : Tables α) (S : Stack α) :
    ∀ (its : List Item) (pos : Nat) (acc : List (Level α)),
      (∀ a ∈ acc, a.length = pos) →
      ∀ i t, (i, t) ∈ itemTablePositions pos its →
      i < pos + its.length ∧
      ∀ lv ∈ crossItems db S its acc, ∃ r ∈ db t, lv[i]? = some r
  | [], _, _, _, _, _, h => by simp [itemTablePositions] at h
  | it :: rest, pos, acc, hacc, i, t, hmem => by
    have hacc' : ∀ b ∈ acc.flatMap (fun lv => (evalItem db S lv it).map (fun row => lv ++ [row])),
        b.length = pos + 1 := by
      intro b hb
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨a, ha, row, _, rfl⟩ := hb; simp [hacc a ha]
    have hstep : (i, t) ∈ itemTablePositions (pos + 1) rest →
        i < pos + (it :: rest).length ∧
        ∀ lv ∈ crossItems db S (it :: rest) acc, ∃ r ∈ db t, lv[i]? = some r := fun hmem' => by
      have ⟨hlt, hget⟩ := crossItems_tablePositions db S rest (pos + 1) _ hacc' i t hmem'
      exact ⟨by simp at hlt ⊢; omega, by simpa [crossItems] using hget⟩
    cases it with
    | table t0 =>
      simp only [itemTablePositions, List.mem_cons] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · refine ⟨by simp, fun lv hlv => ?_⟩
        simp only [crossItems] at hlv
        rw [crossItems_flatMap] at hlv
        simp only [List.mem_flatMap] at hlv
        obtain ⟨a, ha, hlv'⟩ := hlv
        obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S rest a lv hlv'
        simp only [List.mem_flatMap, List.mem_map] at ha
        obtain ⟨a0, ha0, row, hrow, rfl⟩ := ha
        have hal : a0.length = pos := hacc a0 ha0
        refine ⟨row, hrow, ?_⟩
        rw [List.append_assoc, List.getElem?_append_right (by omega), show pos - a0.length = 0 by omega]
        simp
      · exact hstep hmem'
    | _ =>
      simp only [itemTablePositions] at hmem
      exact hstep hmem

private theorem findLeftJoinItemSplit_spec {m : Mapping} {lvl basePos : Nat}
    {items : List (Expr × String)} {postFroms : List From}
    {on : Expr} {filter : List Expr} {gb : Option (List Expr)} :
    ∀ {rest pre0 : List Item} {i : Nat} {pairs : List (String × String)} {preIts postIts : List Item},
      findLeftJoinItemSplit m lvl basePos items postFroms on filter gb pre0 rest =
        some (i, pairs, preIts, postIts) →
      ∃ edgeTbl nodeTbl,
        pre0 ++ rest = preIts ++ [.table nodeTbl] ++ postIts ∧
        (i, edgeTbl) ∈ itemTablePositions basePos preIts ∧
        pairs ∈ findFkEdges m edgeTbl nodeTbl ∧
        hasAllKeyEqs lvl i (basePos + preIts.length) (flattenAndExpr on) pairs = true ∧
        onlyKeyItems lvl (basePos + preIts.length) lvl (pairs.map Prod.fst) postIts = true ∧
        onlyKeyExpr lvl (basePos + preIts.length) (lvl + 1) (pairs.map Prod.fst) on = true ∧
        onlyKeyFroms lvl (basePos + preIts.length) lvl (pairs.map Prod.fst) postFroms = true ∧
        onlyKeyOutItems lvl (basePos + preIts.length) (lvl + 1) (pairs.map Prod.fst) items = true ∧
        onlyKeyExprs lvl (basePos + preIts.length) (lvl + 1) (pairs.map Prod.fst) filter = true ∧
        onlyKeyOptExprs lvl (basePos + preIts.length) (lvl + 1) (pairs.map Prod.fst) gb = true := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; simp [findLeftJoinItemSplit] at h
  | cons it post0 ih =>
    intro pre0 i pairs preIts postIts h
    cases it with
    | table nodeTbl =>
      simp only [findLeftJoinItemSplit] at h
      cases hhit : ((itemTablePositions basePos pre0).findSome? fun x =>
        (findFkEdges m x.2 nodeTbl).findSome? fun pairs =>
          let pks := pairs.map Prod.fst
          if hasAllKeyEqs lvl x.1 (basePos + pre0.length) (flattenAndExpr on) pairs &&
             onlyKeyItems lvl (basePos + pre0.length) lvl pks post0 &&
             onlyKeyExpr lvl (basePos + pre0.length) (lvl + 1) pks on &&
             onlyKeyFroms lvl (basePos + pre0.length) lvl pks postFroms &&
             onlyKeyOutItems lvl (basePos + pre0.length) (lvl + 1) pks items &&
             onlyKeyExprs lvl (basePos + pre0.length) (lvl + 1) pks filter &&
             onlyKeyOptExprs lvl (basePos + pre0.length) (lvl + 1) pks gb then
            some (x.1, pairs, pre0, post0)
          else none) with
      | some res =>
        simp only [hhit, Option.some.injEq] at h
        subst h
        rw [List.findSome?_eq_some_iff] at hhit
        obtain ⟨_, ⟨i', edgeTbl⟩, _, hpos_eq, hmatch, _⟩ := hhit
        have hpos_mem : (i', edgeTbl) ∈ itemTablePositions basePos pre0 := by rw [hpos_eq]; simp
        rw [List.findSome?_eq_some_iff] at hmatch
        obtain ⟨_, pairs', _, hfk_eq, hpair_match, _⟩ := hmatch
        have hfk_mem : pairs' ∈ findFkEdges m edgeTbl nodeTbl := by rw [hfk_eq]; simp
        dsimp only at hpair_match
        split at hpair_match
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hpair_match
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair_match
          simp only [Bool.and_eq_true] at hcond
          exact ⟨edgeTbl, nodeTbl, by simp, hpos_mem, hfk_mem,
            hcond.1.1.1.1.1.1, hcond.1.1.1.1.1.2, hcond.1.1.1.1.2, hcond.1.1.1.2,
            hcond.1.1.2, hcond.1.2, hcond.2⟩
        · cases hpair_match
      | none =>
        simp only [hhit] at h
        have := ih h; simpa [List.append_assoc] using this
    | _ =>
      simp only [findLeftJoinItemSplit] at h
      have := ih h; simpa [List.append_assoc] using this

private theorem findLeftJoinElimSplit_spec {m : Mapping} {lvl : Nat}
    {items : List (Expr × String)} {filter : List Expr} {gb : Option (List Expr)} :
    ∀ {rest pre0 : List From} {i : Nat} {pairs : List (String × String)}
      {preFroms postFroms : List From} {preIts postIts : List Item} {on : Expr},
      findLeftJoinElimSplit m lvl items filter gb pre0 rest =
        some (i, pairs, preFroms, preIts, postIts, on, postFroms) →
      ∃ edgeTbl nodeTbl,
        pre0 ++ rest = preFroms ++ [.leftJoin (preIts ++ [.table nodeTbl] ++ postIts) on] ++ postFroms ∧
        (i, edgeTbl) ∈ itemTablePositions (fromsWidth preFroms) preIts ∧
        pairs ∈ findFkEdges m edgeTbl nodeTbl ∧
        hasAllKeyEqs lvl i (fromsWidth preFroms + preIts.length) (flattenAndExpr on) pairs = true ∧
        onlyKeyItems lvl (fromsWidth preFroms + preIts.length) lvl (pairs.map Prod.fst) postIts = true ∧
        onlyKeyExpr lvl (fromsWidth preFroms + preIts.length) (lvl + 1) (pairs.map Prod.fst) on = true ∧
        onlyKeyFroms lvl (fromsWidth preFroms + preIts.length) lvl (pairs.map Prod.fst) postFroms = true ∧
        onlyKeyOutItems lvl (fromsWidth preFroms + preIts.length) (lvl + 1) (pairs.map Prod.fst) items = true ∧
        onlyKeyExprs lvl (fromsWidth preFroms + preIts.length) (lvl + 1) (pairs.map Prod.fst) filter = true ∧
        onlyKeyOptExprs lvl (fromsWidth preFroms + preIts.length) (lvl + 1) (pairs.map Prod.fst) gb = true := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ _ h; simp [findLeftJoinElimSplit] at h
  | cons f post0 ih =>
    intro pre0 i pairs preFroms postFroms preIts postIts on h
    cases f with
    | item it =>
      simp only [findLeftJoinElimSplit] at h
      have := ih h; simpa [List.append_assoc] using this
    | leftJoin is on0 =>
      simp only [findLeftJoinElimSplit] at h
      cases hhit : findLeftJoinItemSplit m lvl (fromsWidth pre0) items post0 on0 filter gb [] is with
      | some res =>
        rcases res with ⟨i', pairs', preIts', postIts'⟩
        simp only [hhit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨et, nt, his, hpos, hfk, h1, h2, h3, h4, h5, h6, h7⟩ :=
          findLeftJoinItemSplit_spec hhit
        simp only [List.nil_append] at his
        exact ⟨et, nt, by rw [his]; simp, hpos, hfk, h1, h2, h3, h4, h5, h6, h7⟩
      | none =>
        simp only [hhit] at h
        have := ih h; simpa [List.append_assoc] using this

/-- Helper: collapse a `flatMap` over a `Pairwise`-unique node table when only `nr0` survives. -/
private theorem flatMap_collapse_unique {β : Type} (f : Row α → List β) {rows : List (Row α)}
    {nr0 : Row α} {R : Row α → Row α → Prop}
    (hpw : rows.Pairwise R) (hmem : nr0 ∈ rows)
    (huniq : ∀ nr ∈ rows, f nr ≠ [] → nr = nr0)
    (hirrefl : ∀ r, ¬ R r r) :
    rows.flatMap f = f nr0 := by
  induction rows with
  | nil => cases hmem
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hrest : rest.flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        cases hfr : f r with
        | nil => rfl
        | cons _ _ =>
          exfalso
          have heq := huniq r (List.mem_cons_of_mem _ hr) (by rw [hfr]; simp)
          subst heq
          exact hirrefl r (hpw.1 r hr)
      rw [hrest, List.append_nil]
    · have ha : f a = [] := by
        cases hfa : f a with
        | nil => rfl
        | cons _ _ =>
          exfalso
          have heq := huniq a (List.mem_cons_self ..) (by rw [hfa]; simp)
          subst heq
          exact hirrefl a (hpw.1 a hmem')
      rw [ha, List.nil_append]
      exact ih hpw.2 hmem' (fun nr hnr => huniq nr (List.mem_cons_of_mem _ hnr))

private theorem crossItems_append (db : Tables α) (S : Stack α) :
    ∀ (a b : List Item) (acc : List (Level α)),
      crossItems db S (a ++ b) acc = crossItems db S b (crossItems db S a acc)
  | [], _, _ => rfl
  | _ :: rest, b, acc => by simp only [List.cons_append, crossItems]; exact crossItems_append db S rest b _

private theorem crossItems_filter_flatMap {β γ : Type} (l : List β) (p : γ → Bool) (f : β → List γ) :
    (l.flatMap f).filter p = l.flatMap (fun x => (f x).filter p) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.filter_append, ih]

/-- Core soundness of one step of `leftJoinElim`. -/
theorem leftJoinElimStep_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) {S : Stack α} {q q' : Select}
    (h : leftJoinElimStep m S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => simp [leftJoinElimStep] at h
  | mk dis items froms filter gb ob off lim =>
    simp only [leftJoinElimStep] at h
    cases hsplit : findLeftJoinElimSplit m S.length items filter gb [] froms with
    | none => simp [hsplit] at h
    | some res =>
      rcases res with ⟨i, pairs, preFroms, preIts, postIts, on, postFroms⟩
      simp only [hsplit, Option.some.injEq] at h
      subst h
      let lvl := S.length
      obtain ⟨edgeTbl, nodeTbl, hfroms_eq, hpos_mem, hfk_mem, hkeys, hok_postIts, hok_on,
              hok_postFroms, hok_its, hok_filt, hok_gb⟩ := findLeftJoinElimSplit_spec hsplit
      simp only [List.nil_append] at hfroms_eq
      obtain ⟨hnd, nm, hnm, em, hem, hntbl, hetbl, _, hdir⟩ := findFkEdges_spec hfk_mem
      let basePos := fromsWidth preFroms
      let j := basePos + preIts.length
      let onStripped := stripOnKeyEqs lvl i j pairs on
      let on' := remapExpr lvl j i (lvl + 1) pairs onStripped
      let postIts' := remapItems lvl j i lvl pairs postIts
      let is1 := preIts ++ [.table nodeTbl] ++ postIts
      let is2 := preIts ++ postIts'
      have hok_onS : onlyKeyExpr lvl j (lvl + 1) (pairs.map Prod.fst) onStripped = true :=
        onlyKeyExpr_stripOnKeyEqs lvl i j (lvl + 1) (pairs.map Prod.fst) pairs on hok_on
      -- Define the non-empty witness relation for `LEFT JOIN` outputs.
      let RowRel (lv1 lv2 : Level α) : Prop :=
        ∃ pre nr post0 er,
          lv1 = pre ++ [nr] ++ post0 ∧ lv2 = pre ++ post0 ∧
          pre.length = j ∧ i < j ∧ pre[i]? = some er ∧
          ∀ pk fk, (pk, fk) ∈ pairs → nr pk = er fk
      have hRowRel_to_SR : ∀ lv1 lv2, RowRel lv1 lv2 →
          StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]) := by
        rintro _ _ ⟨pre, nr, post0, er, rfl, rfl, hpre_len, hij, her, hkv⟩
        exact StackRemap.append_at rfl hpre_len hij her hkv
      -- Relate the rows produced by the `LEFT JOIN` for any `lv0` of length `basePos`.
      have hlj_one : ∀ lv0 : Level α, lv0.length = basePos →
          let ms1 := (crossItems db S is1 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          let ms2 := (crossItems db S is2 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')
          Forall2 RowRel
            (if ms1.isEmpty then [lv0 ++ is1.map fun _ => nullRow] else ms1)
            (if ms2.isEmpty then [lv0 ++ is2.map fun _ => nullRow] else ms2) := by
        intro lv0 hlv0
        have hpreIts_all : ∀ a ∈ crossItems db S preIts [lv0],
            a.length = j ∧ i < j ∧ ∃ er ∈ db edgeTbl, a[i]? = some er := by
          intro a ha
          have hlen : a.length = j := by
            obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S preIts lv0 a ha
            simp [j, hlv0, hext]
          have ⟨hlt, hget⟩ := crossItems_tablePositions db S preIts basePos [lv0]
            (fun x hx => by simp at hx; subst hx; exact hlv0) i edgeTbl hpos_mem
          exact ⟨hlen, hlt, hget a ha⟩
        have hms_rel : Forall2 RowRel
            ((crossItems db S is1 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
            ((crossItems db S is2 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) := by
          simp only [is1, is2, crossItems_append]
          have hmid : crossItems db S [.table nodeTbl] (crossItems db S preIts [lv0]) =
              (crossItems db S preIts [lv0]).flatMap fun lv_pre =>
                (db nodeTbl).map fun nr => lv_pre ++ [nr] := by
            simp [crossItems, evalItem]
          rw [hmid, crossItems_flatMap db S postIts, crossItems_flatMap db S postIts',
              List.flatMap_assoc, crossItems_filter_flatMap, crossItems_filter_flatMap]
          have hgo : ∀ xs : List (Level α),
              (∀ a ∈ xs, a.length = j ∧ i < j ∧ ∃ er ∈ db edgeTbl, a[i]? = some er) →
              Forall2 RowRel
                (xs.flatMap fun lv_pre =>
                  ((db nodeTbl).map fun nr => lv_pre ++ [nr]).flatMap fun x =>
                    (crossItems db S postIts [x]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
                (xs.flatMap fun lv_pre =>
                  (crossItems db S postIts' [lv_pre]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) := by
            intro xs hxs
            induction xs with
            | nil => exact .nil
            | cons lv_pre rest ih =>
              simp only [List.flatMap_cons]
              apply Forall2.append _ (ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)))
              obtain ⟨hlv_len, hij, er, her_mem, her_get⟩ := hxs lv_pre (List.mem_cons_self ..)
              have ⟨fkCols, hlen_fk, hpairs_eq, nr0, hnr0_mem, hnr0_keq⟩ :
                  ∃ fkCols, nm.key.length = fkCols.length ∧ pairs = nm.key.zip fkCols ∧
                    ∃ nr0 ∈ db nm.table, keyEq (nm.key.map nr0) (fkCols.map er) = true := by
                have hri := href em hem er (hetbl ▸ her_mem)
                rcases hdir with ⟨hlbl, hlen, hp⟩ | ⟨hlbl, hlen, hp⟩
                · obtain ⟨ns, hns, hns_lbl, nr0, hnr0, hkeq⟩ := hri.1
                  have heq : ns = nm := unique_node_by_label hnd hns hnm (by rw [hns_lbl, hlbl])
                  subst heq; exact ⟨em.sourceKey, hlen, hp, nr0, hnr0, hkeq⟩
                · obtain ⟨nt, hnt, hnt_lbl, nr0, hnr0, hkeq⟩ := hri.2
                  have heq : nt = nm := unique_node_by_label hnd hnt hnm (by rw [hnt_lbl, hlbl])
                  subst heq; exact ⟨em.targetKey, hlen, hp, nr0, hnr0, hkeq⟩
              have hkv_some : ∀ pk fk, (pk, fk) ∈ pairs → ∃ v, nr0 pk = some v ∧ er fk = some v := by
                rw [hpairs_eq]
                have ⟨hmap_eq, hsome_all⟩ := (keyEq_eq_iff _ _).mp hnr0_keq
                have hzip : ∀ (ks fks : List String), ks.length = fks.length →
                    ks.map nr0 = fks.map er → (∀ c ∈ ks.map nr0, c.isSome = true) →
                    ∀ pk fk, (pk, fk) ∈ ks.zip fks → ∃ v, nr0 pk = some v ∧ er fk = some v := by
                  intro ks; induction ks with
                  | nil => intro fks _ _ _ _ _ h; cases h
                  | cons k ks ihz =>
                    intro fks hlf hm hs pk fk hmem
                    cases fks with
                    | nil => cases hlf
                    | cons f fs =>
                      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlf
                      simp only [List.map_cons, List.cons.injEq] at hm
                      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
                      rcases hmem with ⟨rfl, rfl⟩ | hmem
                      · have hk_some : (nr0 pk).isSome = true := hs (nr0 pk) (by simp)
                        cases hv0 : nr0 pk with
                        | none => simp [hv0] at hk_some
                        | some v => exact ⟨v, rfl, hm.1.symm.trans hv0⟩
                      · exact ihz fs hlf hm.2 (fun c hc => hs c (by simp [hc])) pk fk hmem
                exact hzip nm.key fkCols hlen_fk hmap_eq hsome_all
              have hkv : ∀ pk fk, (pk, fk) ∈ pairs → nr0 pk = er fk := fun pk fk h => by
                obtain ⟨v, h1, h2⟩ := hkv_some pk fk h; rw [h1, h2]
              have hpw_nm := (hv.1 nm hnm).2
              rw [← hntbl, List.flatMap_map]
              have hcollapse :
                  (db nm.table).flatMap (fun nr =>
                    (crossItems db S postIts [lv_pre ++ [nr]]).filter fun lv' =>
                      isTrue (evalExpr db (S ++ [lv']) [] on)) =
                  (crossItems db S postIts [lv_pre ++ [nr0]]).filter fun lv' =>
                    isTrue (evalExpr db (S ++ [lv']) [] on) := by
                apply flatMap_collapse_unique _ hpw_nm hnr0_mem _ (fun r h => h rfl)
                intro nr hnr hne
                obtain ⟨lv, hlv⟩ := List.exists_mem_of_ne_nil _ hne
                simp only [List.mem_filter] at hlv
                obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S postIts _ lv hlv.1
                have hi_ext : (lv_pre ++ [nr] ++ ext)[i]? = some er := by
                  rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact her_get
                have hj_ext : (lv_pre ++ [nr] ++ ext)[j]? = some nr := by
                  rw [List.append_assoc, List.getElem?_append_right (by omega), show j - lv_pre.length = 0 by omega]
                  simp
                have hholds : holdsAll db (S ++ [lv_pre ++ [nr] ++ ext]) (flattenAndExpr on) = true := by
                  rw [← isTrue_eq_holdsAll_flattenAnd]; exact hlv.2
                have hkeq_nr := hasAllKeyEqs_implies_keyEq hi_ext hj_ext hholds hlen_fk (hpairs_eq ▸ hkeys)
                have h1 := ((keyEq_eq_iff _ _).mp hkeq_nr).1
                have h0 := ((keyEq_eq_iff _ _).mp hnr0_keq).1
                exact pairwise_unique hpw_nm hnr hnr0_mem (fun h => h (h1.trans h0.symm)) (fun h => h (h0.trans h1.symm))
              rw [hcollapse]
              have hexts := remapItems_eval db lvl j i pairs postIts S (lv_pre ++ [nr0]) lv_pre rfl (by simp)
                (by simpa using StackRemap.append_at (post := []) rfl hlv_len hij her_get hkv) hok_postIts
              have hpair_raw : Forall2 (fun lv1 lv2 =>
                  ∃ ext, lv1 = lv_pre ++ [nr0] ++ ext ∧ lv2 = lv_pre ++ ext)
                  (crossItems db S postIts [lv_pre ++ [nr0]])
                  (crossItems db S postIts' [lv_pre]) := by
                have hmap1 : crossItems db S postIts [lv_pre ++ [nr0]] =
                    ((crossItems db S postIts [lv_pre ++ [nr0]]).map fun r => r.drop (lv_pre ++ [nr0]).length).map
                      fun ext => lv_pre ++ [nr0] ++ ext := by
                  rw [List.map_map]
                  have hid : ∀ r ∈ crossItems db S postIts [lv_pre ++ [nr0]],
                      lv_pre ++ [nr0] ++ r.drop (lv_pre ++ [nr0]).length = r := by
                    intro r hr; obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S postIts _ r hr; simp
                  exact ((List.map_congr_left hid).trans (List.map_id _)).symm
                have hmap2 : crossItems db S postIts' [lv_pre] =
                    ((crossItems db S postIts' [lv_pre]).map fun r => r.drop lv_pre.length).map
                      fun ext => lv_pre ++ ext := by
                  rw [List.map_map]
                  have hid : ∀ r ∈ crossItems db S postIts' [lv_pre],
                      lv_pre ++ r.drop lv_pre.length = r := by
                    intro r hr; obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S postIts' _ r hr; simp
                  exact ((List.map_congr_left hid).trans (List.map_id _)).symm
                rw [hmap1, hmap2, hexts]
                exact Forall2.of_map (R := fun lv1 lv2 => ∃ ext, lv1 = lv_pre ++ [nr0] ++ ext ∧ lv2 = lv_pre ++ ext)
                  fun ext _ => ⟨ext, rfl, rfl⟩
              have hfilt := hpair_raw.filter (p := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
                (q := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) (by
                  intro lv1 lv2 hrel
                  obtain ⟨ext, rfl, rfl⟩ := hrel
                  have hi_ext : (lv_pre ++ [nr0] ++ ext)[i]? = some er := by
                    rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact her_get
                  have hj_ext : (lv_pre ++ [nr0] ++ ext)[j]? = some nr0 := by
                    rw [List.append_assoc, List.getElem?_append_right (by omega), show j - lv_pre.length = 0 by omega]
                    simp
                  have hsr : StackRemap lvl j i pairs (S ++ [lv_pre ++ [nr0] ++ ext]) (S ++ [lv_pre ++ ext]) :=
                    StackRemap.append_at rfl hlv_len hij her_get hkv
                  have hR : RemapRel lvl j i pairs (lvl + 1) (S ++ [lv_pre ++ [nr0] ++ ext]) (S ++ [lv_pre ++ ext]) :=
                    ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
                  have hmap := evalExpr_mapCols (remap_spec db lvl j i pairs) hR .nil onStripped hok_onS
                  dsimp only
                  rw [← isTrue_stripOnKeyEqs db S (lv_pre ++ [nr0] ++ ext) hi_ext hj_ext hkv_some on]
                  exact congrArg isTrue hmap.symm)
              have hweaken : ∀ {xs ys},
                  Forall2 (fun lv1 lv2 => ∃ ext, lv1 = lv_pre ++ [nr0] ++ ext ∧ lv2 = lv_pre ++ ext) xs ys →
                  Forall2 RowRel xs ys := by
                intro xs ys hrel
                induction hrel with
                | nil => exact .nil
                | cons h1 _ ih =>
                  obtain ⟨ext, rfl, rfl⟩ := h1
                  exact .cons ⟨lv_pre, nr0, ext, er, rfl, rfl, hlv_len, hij, her_get, hkv⟩ ih
              exact hweaken hfilt
          have h1 := hgo (crossItems db S preIts [lv0]) hpreIts_all
          simpa only [crossItems_filter_flatMap] using h1
        have hempty : ((crossItems db S is1 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty =
            ((crossItems db S is2 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')).isEmpty := by
          have hlen := Forall2.length hms_rel
          rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hlen]
        dsimp only
        rw [hempty]
        split
        · refine .cons ?_ .nil
          have hmap1 : is1.map (fun _ => (nullRow : Row α)) =
              (preIts.map fun _ => nullRow) ++ [nullRow] ++ (postIts.map fun _ => nullRow) := by
            simp [is1]
          have hmap2 : is2.map (fun _ => (nullRow : Row α)) =
              (preIts.map fun _ => nullRow) ++ (postIts.map fun _ => nullRow) := by
            have hnr : postIts'.map (fun _ => (nullRow : Row α)) = postIts.map (fun _ => (nullRow : Row α)) :=
              itemListMapCols_map_nullRow _ _ _ postIts
            simp [is2, hnr]
          rw [hmap1, hmap2]
          have hpre_len : (lv0 ++ preIts.map fun _ => (nullRow : Row α)).length = j := by
            simp [j, hlv0]
          have ⟨hlt, _⟩ := crossItems_tablePositions db S preIts basePos [lv0]
            (fun x hx => by simp at hx; subst hx; exact hlv0) i edgeTbl hpos_mem
          have hget_i : (lv0 ++ preIts.map fun _ => (nullRow : Row α))[i]? = some (nullRow : Row α) := by
            have hge : basePos ≤ i := by
              have haux : ∀ (pos : Nat) (its : List Item), (i, edgeTbl) ∈ itemTablePositions pos its → pos ≤ i := by
                intro pos its; induction its generalizing pos with
                | nil => intro h; simp [itemTablePositions] at h
                | cons it rest ih =>
                  cases it with
                  | table t =>
                    intro h; simp only [itemTablePositions, List.mem_cons] at h
                    rcases h with ⟨rfl, _⟩ | h'
                    · exact Nat.le_refl _
                    · have := ih (pos + 1) h'; omega
                  | _ =>
                    intro h; simp only [itemTablePositions] at h
                    have := ih (pos + 1) h; omega
              exact haux basePos preIts hpos_mem
            rw [List.getElem?_append_right (by omega)]
            simp [hlv0, show i - basePos < preIts.length by omega]
          exact ⟨lv0 ++ preIts.map fun _ => nullRow, nullRow, postIts.map fun _ => nullRow, nullRow,
            by simp [List.append_assoc], by simp [List.append_assoc], hpre_len, hlt, hget_i, fun _ _ _ => rfl⟩
        · exact hms_rel
      -- Chain `preFroms`, the `LEFT JOIN`, `postFroms`, `filter`, `gb`, and `items`.
      rw [hfroms_eq]
      have hfroms_rel : Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))
          (evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]])
          (evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ remapFroms lvl j i lvl pairs postFroms) [[]]) := by
        rw [evalFroms_append, evalFroms_append, evalFroms_append, evalFroms_append]
        have hlj_all : Forall2 RowRel
            (evalFroms db S [.leftJoin is1 on] (evalFroms db S preFroms [[]]))
            (evalFroms db S [.leftJoin is2 on'] (evalFroms db S preFroms [[]])) := by
          simp only [evalFroms]
          apply Forall2.flatMap_same
          intro lv0 hlv0
          have hlen0 : lv0.length = basePos := by
            obtain ⟨a, ha, ext, rfl, hext⟩ := evalFroms_prefix_acc db S preFroms [[]] lv0 hlv0
            simp only [List.mem_singleton] at ha; subst ha; simp [basePos, hext]
          exact hlj_one lv0 hlen0
        have hpost_step : ∀ {xs ys : List (Level α)},
            Forall2 RowRel xs ys →
            Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))
              (evalFroms db S postFroms xs)
              (evalFroms db S (remapFroms lvl j i lvl pairs postFroms) ys) := by
          intro xs ys hrel
          rw [evalFroms_flatMap, evalFroms_flatMap]
          induction hrel with
          | nil => exact .nil
          | cons h1 _ ih =>
            simp only [List.flatMap_cons]
            apply Forall2.append _ ih
            obtain ⟨pre, nr, post0, er, rfl, rfl, hpre_len, hij, her, hkv⟩ := h1
            have hexts := remapPost_eval_aux db lvl j i pairs S pre nr er rfl hpre_len hij her hkv
              postFroms post0 hok_postFroms
            have hmap1 : evalFroms db S postFroms [pre ++ [nr] ++ post0] =
                ((evalFroms db S postFroms [pre ++ [nr] ++ post0]).map fun r => r.drop (pre ++ [nr] ++ post0).length).map
                  fun ext => pre ++ [nr] ++ (post0 ++ ext) := by
              rw [List.map_map]
              have hid : ∀ r ∈ evalFroms db S postFroms [pre ++ [nr] ++ post0],
                  pre ++ [nr] ++ (post0 ++ r.drop (pre ++ [nr] ++ post0).length) = r := by
                intro r hr
                obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S postFroms _ r hr
                simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
              exact ((List.map_congr_left hid).trans (List.map_id _)).symm
            have hmap2 : evalFroms db S (remapFroms lvl j i lvl pairs postFroms) [pre ++ post0] =
                ((evalFroms db S (remapFroms lvl j i lvl pairs postFroms) [pre ++ post0]).map fun r => r.drop (pre ++ post0).length).map
                  fun ext => pre ++ (post0 ++ ext) := by
              rw [List.map_map]
              have hid : ∀ r ∈ evalFroms db S (remapFroms lvl j i lvl pairs postFroms) [pre ++ post0],
                  pre ++ (post0 ++ r.drop (pre ++ post0).length) = r := by
                intro r hr
                obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S (remapFroms lvl j i lvl pairs postFroms) _ r hr
                simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
              exact ((List.map_congr_left hid).trans (List.map_id _)).symm
            rw [hmap1, hmap2, hexts]
            exact Forall2.of_map fun ext _ => StackRemap.append_at rfl hpre_len hij her hkv
        exact hpost_step hlj_all
      -- Filter step
      have hkept_rel : Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))
          ((evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
          ((evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ remapFroms lvl j i lvl pairs postFroms) [[]]).filter fun lv =>
            holdsAll db (S ++ [lv]) (remapExprs lvl j i (lvl + 1) pairs filter)) := by
        apply hfroms_rel.filter
        intro lv1 lv2 hsr
        have hR : RemapRel lvl j i pairs (lvl + 1) (S ++ [lv1]) (S ++ [lv2]) :=
          ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
          evalValues_mapCols (remap_spec db lvl j i pairs) hR .nil filter hok_filt]
      -- Output items + grouping
      have hout_eq : ∀ {g1 g2 : List (Level α × List (Level α))},
          Forall2 (fun p1 p2 =>
            StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
            Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2) g1 g2 →
          g2.map (fun p => evalItems db (S ++ [p.1]) p.2 (remapOutItems lvl j i (lvl + 1) pairs items)) =
          g1.map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        intro g1 g2 hg
        induction hg with
        | nil => rfl
        | @cons p1 p2 _ _ h1 _ ihg =>
          simp only [List.map_cons, ihg]
          congr 1
          have hRp : RemapRel lvl j i pairs (lvl + 1) (S ++ [p1.1]) (S ++ [p2.1]) :=
            ⟨by simp [lvl], by omega, fun h => by omega, fun _ => h1.1⟩
          have hfor : Forall2 (fun lv1 lv2 =>
              RemapRel lvl j i pairs (lvl + 1) ((S ++ [p1.1]).dropLast ++ [lv1]) ((S ++ [p2.1]).dropLast ++ [lv2])) p1.2 p2.2 := by
            have hconv : ∀ {xs ys : List (Level α)},
                Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) xs ys →
                Forall2 (fun lv1 lv2 => RemapRel lvl j i pairs (lvl + 1) ((S ++ [p1.1]).dropLast ++ [lv1]) ((S ++ [p2.1]).dropLast ++ [lv2])) xs ys := by
              intro xs ys h; induction h with
              | nil => exact .nil
              | cons ha _ iha =>
                refine .cons ?_ iha
                simp only [List.dropLast_concat]
                exact ⟨by simp [lvl], by omega, fun h => by omega, fun _ => ha⟩
            exact hconv h1.2
          exact evalItems_mapCols (remap_spec db lvl j i pairs) hRp hfor items hok_its
      have hheadD_for : ∀ {l1 l2 : List (Level α)},
          Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
          StackRemap lvl j i pairs (S ++ [l1.headD []]) (S ++ [l2.headD []]) := by
        intro l1 l2 hrel
        cases hrel with
        | nil => exact StackRemap.append_nil rfl
        | cons h1 _ => exact h1
      cases gb with
      | none =>
        have hmk_none : ∀ {l1 l2 : List (Level α)},
            Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
            Forall2 (fun p1 p2 =>
              StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              (l1.map fun lv => (lv, [lv])) (l2.map fun lv => (lv, [lv])) := by
          intro l1 l2 h; induction h with
          | nil => exact .nil
          | cons h1 _ ih => exact .cons ⟨h1, .cons h1 .nil⟩ ih
        have hpre := hout_eq (hmk_none hkept_rel)
        unfold evalSelect; simp only [optExprsMapCols]; rw [hpre]
      | some ks =>
        cases ks with
        | nil =>
          have hgs : Forall2 (fun p1 p2 =>
              StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              [(((evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
                (evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
              [(((evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ remapFroms lvl j i lvl pairs postFroms) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (remapExprs lvl j i (lvl + 1) pairs filter)).headD [],
                (evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ remapFroms lvl j i lvl pairs postFroms) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (remapExprs lvl j i (lvl + 1) pairs filter))] :=
            .cons ⟨hheadD_for hkept_rel, hkept_rel⟩ .nil
          have hpre := hout_eq hgs
          unfold evalSelect; simp only [optExprsMapCols, exprsMapCols]; rw [hpre]
        | cons k rest =>
          have hkey_eq : ∀ lv1 lv2,
              StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]) →
              evalKeys db (S ++ [lv2]) (remapExpr lvl j i (lvl + 1) pairs k :: remapExprs lvl j i (lvl + 1) pairs rest) =
              evalKeys db (S ++ [lv1]) (k :: rest) := by
            intro lv1 lv2 hsr
            have hRk : RemapRel lvl j i pairs (lvl + 1) (S ++ [lv1]) (S ++ [lv2]) :=
              ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
            change evalKeys db (S ++ [lv2]) (remapExprs lvl j i (lvl + 1) pairs (k :: rest)) =
              evalKeys db (S ++ [lv1]) (k :: rest)
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues,
              evalValues_mapCols (remap_spec db lvl j i pairs) hRk .nil (k :: rest) hok_gb]
          have hgb_for := hkept_rel.groupBy_eq (fun a b hab => (hkey_eq a b hab).symm)
          have hmk_some : ∀ {g1 g2 : List (List (Level α))},
              Forall2 (Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))) g1 g2 →
              Forall2 (fun p1 p2 =>
                StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
                Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
                (g1.map fun g => (g.headD [], g)) (g2.map fun g => (g.headD [], g)) := by
            intro g1 g2 h; induction h with
            | nil => exact .nil
            | cons h1 _ ih => exact .cons ⟨hheadD_for h1, h1⟩ ih
          have hpre := hout_eq (hmk_some hgb_for)
          unfold evalSelect; simp only [optExprsMapCols, exprsMapCols]; rw [hpre]

theorem leftJoinElimLoop_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (n : Nat) (S : Stack α) (q : Select),
      evalSelect db S (leftJoinElimLoop m S.length n q) = evalSelect db S q
  | 0, _, _ => rfl
  | n + 1, S, q => by
    unfold leftJoinElimLoop
    cases h : leftJoinElimStep m S.length q with
    | none => rfl
    | some q' =>
      rw [leftJoinElimLoop_sound hv href n S q', leftJoinElimStep_sound hv href h]

/-- **`leftJoinElim_sound`**: PK-FK join elimination inside `LEFT JOIN` blocks preserves
`evalQuery db` row-for-row on valid databases with referential integrity. -/
theorem leftJoinElim_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (leftJoinElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact leftJoinElimLoop_sound hv href (fromsWidth froms) S _
    | unionAll _ _ _ => rfl) [] q

end LeftJoinSoundness

/-! ## Part 2: PK self-join elimination -/

/-- Remap every column of `(lvl, j)` to `(lvl, i)` and shift `p > j` down by 1. -/
abbrev selfRemapCol (lvl j i : Nat) (l p : Nat) (c : String) : Expr :=
  if l == lvl then
    if p == j then .col l i c
    else if p > j then .col l (p - 1) c
    else .col l p c
  else .col l p c

abbrev selfRemapExpr (lvl j i d : Nat) (e : Expr) : Expr :=
  e.mapCols (some lvl) (selfRemapCol lvl j i) d
abbrev selfRemapExprs (lvl j i d : Nat) (es : List Expr) : List Expr :=
  exprsMapCols (some lvl) (selfRemapCol lvl j i) d es
abbrev selfRemapOutItems (lvl j i d : Nat) (its : List (Expr × String)) : List (Expr × String) :=
  itemsMapCols (some lvl) (selfRemapCol lvl j i) d its
abbrev selfRemapItems (lvl j i d : Nat) (its : List Item) : List Item :=
  itemListMapCols (some lvl) (selfRemapCol lvl j i) d its
abbrev selfRemapFroms (lvl j i d : Nat) (fs : List From) : List From :=
  fromsMapCols (some lvl) (selfRemapCol lvl j i) d fs
abbrev selfRemapOptExprs (lvl j i d : Nat) (opt : Option (List Expr)) : Option (List Expr) :=
  optExprsMapCols (some lvl) (selfRemapCol lvl j i) d opt

/-- Return the primary key columns for a node table `nodeTbl` in `m`, if declared and non-empty. -/
def findNodeKeys (m : Mapping) (nodeTbl : String) : List (List String) :=
  m.nodes.filterMap fun nm =>
    if nm.table == nodeTbl && !nm.key.isEmpty then some nm.key else none

/-- Find an eliminable PK self-join `(i, pairs, pre, post)` where both `i` and `j = fromsWidth pre`
scan the same node table `nodeTbl` and `filter` equates all primary key columns. -/
def findSelfJoinSplit (m : Mapping) (lvl : Nat) (filter : List Expr)
    (pre : List From) : List From → Option (Nat × List (String × String) × List From × List From)
  | [] => none
  | .item (.table nodeTbl) :: post =>
    let j := fromsWidth pre
    let hit := (tablePositions 0 pre).findSome? fun (i, tbl) =>
      if tbl == nodeTbl then
        (findNodeKeys m nodeTbl).findSome? fun ks =>
          let pairs := ks.map fun k => (k, k)
          if hasAllKeyEqs lvl i j filter pairs then some (i, pairs, pre, post)
          else none
      else none
    match hit with
    | some res => some res
    | none => findSelfJoinSplit m lvl filter (pre ++ [.item (.table nodeTbl)]) post
  | f :: post => findSelfJoinSplit m lvl filter (pre ++ [f]) post

/-- One step of PK self-join elimination. -/
def selfJoinElimStep (m : Mapping) (lvl : Nat) : Select → Option Select
  | .mk dis items froms filter gb ob off lim =>
    match findSelfJoinSplit m lvl filter [] froms with
    | some (i, pairs, pre, post) =>
      let j := fromsWidth pre
      let filter' := filter.filter fun e => !isElimKeyEq lvl i j pairs e
      some (.mk dis
        (selfRemapOutItems lvl j i (lvl + 1) items)
        (pre ++ selfRemapFroms lvl j i lvl post)
        (selfRemapExprs lvl j i (lvl + 1) filter')
        (selfRemapOptExprs lvl j i (lvl + 1) gb)
        ob off lim)
    | none => none
  | .unionAll .. => none

def selfJoinElimLoop (m : Mapping) (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match selfJoinElimStep m lvl q with
    | some q' => selfJoinElimLoop m lvl n q'
    | none => q

def selfJoinElimOnSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => selfJoinElimLoop m lvl froms.length q
  | q => q

/-- Certified PK self-join elimination on a full SQL query. -/
def selfJoinElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (selfJoinElimOnSelect m) 0

private theorem selfJoinElimStep_outputNames (m : Mapping) (lvl : Nat) :
    ∀ {q q' : Select}, selfJoinElimStep m lvl q = some q' → q'.outputNames = q.outputNames
  | .mk .., _, h => by
    simp only [selfJoinElimStep] at h
    split at h
    · cases h; simp [Select.outputNames, itemsMapCols_names]
    · cases h
  | .unionAll .., _, h => by simp [selfJoinElimStep] at h

private theorem selfJoinElimLoop_outputNames (m : Mapping) (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (selfJoinElimLoop m lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold selfJoinElimLoop
    cases h : selfJoinElimStep m lvl q with
    | none => rfl
    | some q' => rw [selfJoinElimLoop_outputNames m lvl n q', selfJoinElimStep_outputNames m lvl h]

theorem selfJoinElim_outputNames (m : Mapping) (q : Query) :
    (selfJoinElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact selfJoinElimLoop_outputNames m lvl froms.length _
    | unionAll _ _ _ => rfl) 0 q

section SelfJoinSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Stack relation for PK self-join elimination: row at `(lvl, j)` is identical to row at `(lvl, i)`. -/
def StackSelfRemap (lvl j i : Nat) (S1 S2 : Stack α) : Prop :=
  S1.length = S2.length ∧
  (∀ l, l ≠ lvl → S1[l]? = S2[l]?) ∧
  (∀ lv1, S1[lvl]? = some lv1 →
    ∃ lv2, S2[lvl]? = some lv2 ∧
      ((lv1 = [] ∧ lv2 = []) ∨
       ∃ pre post er,
         lv1 = pre ++ [er] ++ post ∧ lv2 = pre ++ post ∧
         pre.length = j ∧ i < j ∧ pre[i]? = some er))

private theorem StackSelfRemap.push {lvl j i : Nat} {S1 S2 : Stack α}
    (hs : StackSelfRemap lvl j i S1 S2) (hgt : lvl < S1.length) (lv : Level α) :
    StackSelfRemap lvl j i (S1 ++ [lv]) (S2 ++ [lv]) := by
  obtain ⟨hlen, hne, hlvl⟩ := hs
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro l hl
    by_cases hlt : l < S1.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]; exact hne l hl
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
  · intro lv1 h1
    rw [List.getElem?_append_left hgt] at h1
    obtain ⟨lv2, h2, hcase⟩ := hlvl lv1 h1
    exact ⟨lv2, by rw [List.getElem?_append_left (by omega)]; exact h2, hcase⟩

private theorem StackSelfRemap.append_at {lvl j i : Nat} {S : Stack α}
    (hlvl : S.length = lvl) {pre post : Level α} {er : Row α}
    (hp : pre.length = j) (hij : i < j) (her : pre[i]? = some er) :
    StackSelfRemap lvl j i (S ++ [pre ++ [er] ++ post]) (S ++ [pre ++ post]) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro l hl
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have : l - S.length ≠ 0 := by omega
      cases hd : l - S.length with
      | zero => omega
      | succ _ => rfl
  · intro lv1 h1
    rw [← hlvl, List.getElem?_append_right (Nat.le_refl _)] at h1
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    refine ⟨pre ++ post, ?_, Or.inr ⟨pre, post, er, rfl, rfl, hp, hij, her⟩⟩
    rw [← hlvl, List.getElem?_append_right (Nat.le_refl _)]; simp

private theorem StackSelfRemap.append_nil {lvl j i : Nat} {S : Stack α}
    (hlvl : S.length = lvl) : StackSelfRemap lvl j i (S ++ [[]]) (S ++ [[]]) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro l _; rfl
  · intro lv1 h1
    rw [← hlvl, List.getElem?_append_right (Nat.le_refl _)] at h1
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    exact ⟨[], by rw [← hlvl, List.getElem?_append_right (Nat.le_refl _)]; simp, Or.inl ⟨rfl, rfl⟩⟩

private def SelfRemapRel (lvl j i : Nat) (d : Nat) (S1 S2 : Stack α) : Prop :=
  S1.length = d ∧ lvl ≤ d ∧
  (d = lvl → S1 = S2) ∧
  (lvl < d → StackSelfRemap lvl j i S1 S2)

private theorem lookupCol_selfRemap (db : Tables α) {lvl j i : Nat} {S1 S2 : Stack α}
    (hs : StackSelfRemap lvl j i S1 S2) (grp2 : List (Level α)) (l pos : Nat) (c : String) :
    evalExpr db S2 grp2 (selfRemapCol lvl j i l pos c) = lookupCol S1 l pos c := by
  obtain ⟨hlen, hne, hlvl⟩ := hs
  by_cases hl : l = lvl
  · subst hl
    simp only [selfRemapCol, beq_self_eq_true, ↓reduceIte]
    cases hget1 : S1[l]? with
    | none =>
      have hget2 : S2[l]? = none := by
        have hge : S1.length ≤ l := List.getElem?_eq_none_iff.mp hget1
        exact List.getElem?_eq_none (by omega)
      split
      · simp [evalExpr, lookupCol, hget1, hget2]
      · split <;> simp [evalExpr, lookupCol, hget1, hget2]
    | some lv1 =>
      obtain ⟨lv2, hget2, hcase⟩ := hlvl lv1 hget1
      rcases hcase with ⟨rfl, rfl⟩ | ⟨pre, post, er, rfl, rfl, hpre_len, hij, her⟩
      · split
        · simp [evalExpr, lookupCol, hget1, hget2]
        · split <;> simp [evalExpr, lookupCol, hget1, hget2]
      · split
        · rename_i hpj
          simp only [beq_iff_eq] at hpj; subst hpj
          have h1 : (pre ++ [er] ++ post)[pos]? = some er := by
            rw [List.append_assoc, List.getElem?_append_right (by omega), show pos - pre.length = 0 by omega]; simp
          have h2 : (pre ++ post)[i]? = some er := by
            rw [List.getElem?_append_left (by omega), her]
          simp only [evalExpr, lookupCol, hget1, hget2, h1, h2]
        · rename_i hpj
          simp only [beq_iff_eq] at hpj
          split
          · rename_i hpgt
            simp only [evalExpr, lookupCol, hget1, hget2]
            rw [List.append_assoc, List.getElem?_append_right (by omega),
                List.getElem?_append_right (by omega)]
            cases hd : pos - pre.length with
            | zero => omega
            | succ m =>
              have : pos - 1 - pre.length = m := by omega
              rw [this]; simp
          · rename_i hple
            simp only [evalExpr, lookupCol, hget1, hget2]
            rw [List.append_assoc, List.getElem?_append_left (by omega),
                List.getElem?_append_left (by omega)]
  · simp only [selfRemapCol, beq_iff_eq, hl, ↓reduceIte, evalExpr, lookupCol, hne l hl]

private theorem selfRemap_spec (db : Tables α) (lvl j i : Nat) :
    MapColsSpec db (some lvl) (fun _ _ _ => true) (selfRemapCol lvl j i) (SelfRemapRel lvl j i) where
  push d S1 S2 lv hR hns := by
    obtain ⟨hlen, hle, _, hlt⟩ := hR
    have hne : d ≠ lvl := by intro h; subst h; simp at hns
    have hgt : lvl < d := by omega
    dsimp only [nextDepth]
    exact ⟨by simp [hlen], by omega, fun h => by omega, fun _ => (hlt hgt).push (by omega) lv⟩
  onStop d S1 S2 hR hst := by
    have hd : d = lvl := ((by simpa using hst : lvl = d)).symm
    exact hR.2.2.1 hd
  onCol d S1 S2 _ grp2 l p c hR _ _ := by
    obtain ⟨hlen, hle, heq, hlt⟩ := hR
    have hs : StackSelfRemap lvl j i S1 S2 := by
      by_cases hd : d = lvl
      · subst hd
        have hS2 : S1 = S2 := heq rfl
        subst hS2
        exact ⟨rfl, fun _ _ => rfl, fun lv1 h1 => by rw [List.getElem?_eq_none (by omega)] at h1; cases h1⟩
      · exact hlt (by omega)
    exact lookupCol_selfRemap db hs grp2 l p c

mutual
private theorem expr_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (e : Expr), e.allCols stop (fun _ _ _ => true) d = true
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp [Expr.allCols, expr_allCols_true stop d a, expr_allCols_true stop d b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => expr_allCols_true stop d a
  | .caseWhen arms e => by simp [Expr.allCols, arms_allCols_true stop d arms, expr_allCols_true stop d e]
  | .array xs | .fn _ xs => exprs_allCols_true stop d xs
  | .exists q | .sub q => select_allCols_true stop d q

private theorem arms_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (xs : List (Expr × Expr)), armsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (a, b) :: rest => by
    simp [armsAllCols, expr_allCols_true stop d a, expr_allCols_true stop d b, arms_allCols_true stop d rest]

private theorem exprs_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (xs : List Expr), exprsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | x :: rest => by simp [exprsAllCols, expr_allCols_true stop d x, exprs_allCols_true stop d rest]

private theorem exprLists_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (xs : List (List Expr)), exprListsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | x :: rest => by simp [exprListsAllCols, exprs_allCols_true stop d x, exprLists_allCols_true stop d rest]

private theorem namedExprs_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (xs : List (String × Expr)), namedExprsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (_, e) :: rest => by simp [namedExprsAllCols, expr_allCols_true stop d e, namedExprs_allCols_true stop d rest]

private theorem keyFilters_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (xs : List (Nat × Expr)), keyFiltersAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (_, e) :: rest => by simp [keyFiltersAllCols, expr_allCols_true stop d e, keyFilters_allCols_true stop d rest]

private theorem items_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (xs : List (Expr × String)), itemsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (e, _) :: rest => by simp [itemsAllCols, expr_allCols_true stop d e, items_allCols_true stop d rest]

private theorem optExprs_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (opt : Option (List Expr)), optExprsAllCols stop (fun _ _ _ => true) d opt = true
  | none => rfl
  | some xs => exprs_allCols_true stop d xs

private theorem item_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (it : Item), it.allCols stop (fun _ _ _ => true) d = true
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp [Item.allCols, select_allCols_true stop d q]
  | .lateral q => select_allCols_true stop (nextDepth stop d) q
  | .unnest e => expr_allCols_true stop (nextDepth stop d) e
  | .recTrail _ _ _ _ _ _ _ _ sk sc pr kf => by
    simp [Item.allCols, exprs_allCols_true stop (nextDepth stop d) sk,
      namedExprs_allCols_true stop (nextDepth stop d) sc,
      exprLists_allCols_true stop (nextDepth stop d) pr,
      keyFilters_allCols_true stop (nextDepth stop d) kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp [Item.allCols, select_allCols_true stop d seed,
      keyFilters_allCols_true stop d kf]
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => exprs_allCols_true stop (nextDepth stop d) sk

private theorem itemList_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (its : List Item), itemListAllCols stop (fun _ _ _ => true) d its = true
  | [] => rfl
  | it :: rest => by simp [itemListAllCols, item_allCols_true stop d it, itemList_allCols_true stop d rest]

private theorem froms_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (fs : List From), fromsAllCols stop (fun _ _ _ => true) d fs = true
  | [] => rfl
  | .item it :: rest => by simp [fromsAllCols, item_allCols_true stop d it, froms_allCols_true stop d rest]
  | .leftJoin its on :: rest => by
    simp [fromsAllCols, itemList_allCols_true stop d its, expr_allCols_true stop (nextDepth stop d) on,
      froms_allCols_true stop d rest]

private theorem select_allCols_true (stop : Option Nat) (d : Nat) :
    ∀ (q : Select), q.allCols stop (fun _ _ _ => true) d = true
  | .mk _ its froms filt grp _ _ _ => by
    simp [Select.allCols, items_allCols_true stop (nextDepth stop d) its,
      froms_allCols_true stop d froms,
      exprs_allCols_true stop (nextDepth stop d) filt,
      optExprs_allCols_true stop (nextDepth stop d) grp]
  | .unionAll _ a b => by
    simp [Select.allCols, select_allCols_true stop d a, select_allCols_true stop d b]
end

private theorem selfRemapItems_eval (db : Tables α) (lvl j i : Nat) (S : Stack α)
    (pre : Level α) (er : Row α) (hS : S.length = lvl) (hpre : pre.length = j)
    (hij : i < j) (her : pre[i]? = some er) :
    ∀ (its : List Item) (ext0 : Level α),
      (crossItems db S (selfRemapItems lvl j i lvl its) [pre ++ ext0]).map (fun r => r.drop (pre ++ ext0).length) =
      (crossItems db S its [pre ++ [er] ++ ext0]).map (fun r => r.drop (pre ++ [er] ++ ext0).length)
  | [], _ => by simp [selfRemapItems, itemListMapCols, crossItems]
  | it :: rest, ext0 => by
    simp only [selfRemapItems, itemListMapCols, crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hR : SelfRemapRel lvl j i lvl S S := ⟨hS, Nat.le_refl _, fun _ => rfl, fun h => by omega⟩
    have hR' : SelfRemapRel lvl j i (lvl + 1) (S ++ [pre ++ [er] ++ ext0]) (S ++ [pre ++ ext0]) :=
      ⟨by simp [hS], by omega, fun h => by omega, fun _ => StackSelfRemap.append_at hS hpre hij her⟩
    have hit_eq : evalItem db S (pre ++ ext0) (it.mapCols (some lvl) (selfRemapCol lvl j i) lvl) =
        evalItem db S (pre ++ [er] ++ ext0) it :=
      evalItem_mapCols (selfRemap_spec db lvl j i) hR hR' it (item_allCols_true _ _ it)
    rw [hit_eq]
    have hfm1 : (crossItems db S rest ((evalItem db S (pre ++ [er] ++ ext0) it).map fun r => pre ++ [er] ++ ext0 ++ [r])).map
        (fun x => x.drop (pre ++ [er] ++ ext0).length) =
        (evalItem db S (pre ++ [er] ++ ext0) it).flatMap fun r =>
          ((crossItems db S rest [pre ++ [er] ++ (ext0 ++ [r])]).map
            fun x => x.drop (pre ++ [er] ++ (ext0 ++ [r])).length).map (r :: ·) := by
      rw [crossItems_flatMap, List.flatMap_map, List.map_flatMap]
      apply flatMap_congr'; intro r _
      simp only [List.append_assoc]
      rw [List.map_map]; apply List.map_congr_left; intro x hx
      obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S rest _ x hx
      simp [List.append_assoc]
    have hfm2 : (crossItems db S (selfRemapItems lvl j i lvl rest)
        ((evalItem db S (pre ++ [er] ++ ext0) it).map fun r => pre ++ ext0 ++ [r])).map
        (fun x => x.drop (pre ++ ext0).length) =
        (evalItem db S (pre ++ [er] ++ ext0) it).flatMap fun r =>
          ((crossItems db S (selfRemapItems lvl j i lvl rest) [pre ++ (ext0 ++ [r])]).map
            fun x => x.drop (pre ++ (ext0 ++ [r])).length).map (r :: ·) := by
      rw [crossItems_flatMap, List.flatMap_map, List.map_flatMap]
      apply flatMap_congr'; intro r _
      simp only [List.append_assoc]
      rw [List.map_map]; apply List.map_congr_left; intro x hx
      obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S (selfRemapItems lvl j i lvl rest) _ x hx
      simp [List.append_assoc]
    rw [hfm1, hfm2]
    apply flatMap_congr'; intro r _
    congr 1
    exact selfRemapItems_eval db lvl j i S pre er hS hpre hij her rest (ext0 ++ [r])

private theorem selfRemapPost_eval_aux (db : Tables α) (lvl j i : Nat) (S : Stack α)
    (pre : Level α) (er : Row α) (hS : S.length = lvl) (hpre : pre.length = j)
    (hij : i < j) (her : pre[i]? = some er) :
    ∀ (fs : List From) (ext0 : Level α),
      (evalFroms db S (selfRemapFroms lvl j i lvl fs) [pre ++ ext0]).map (fun r => r.drop (pre ++ ext0).length) =
      (evalFroms db S fs [pre ++ [er] ++ ext0]).map (fun r => r.drop (pre ++ [er] ++ ext0).length)
  | [], _ => by simp [selfRemapFroms, fromsMapCols, evalFroms]
  | .item it :: r0, ext0 => by
    simp only [selfRemapFroms, fromsMapCols, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hR : SelfRemapRel lvl j i lvl S S := ⟨hS, Nat.le_refl _, fun _ => rfl, fun h => by omega⟩
    have hR' : SelfRemapRel lvl j i (lvl + 1) (S ++ [pre ++ [er] ++ ext0]) (S ++ [pre ++ ext0]) :=
      ⟨by simp [hS], by omega, fun h => by omega, fun _ => StackSelfRemap.append_at hS hpre hij her⟩
    have hit_eq : evalItem db S (pre ++ ext0) (it.mapCols (some lvl) (selfRemapCol lvl j i) lvl) =
        evalItem db S (pre ++ [er] ++ ext0) it :=
      evalItem_mapCols (selfRemap_spec db lvl j i) hR hR' it (item_allCols_true _ _ it)
    rw [hit_eq]
    have hfm1 : (evalFroms db S r0 ((evalItem db S (pre ++ [er] ++ ext0) it).map fun r => pre ++ [er] ++ ext0 ++ [r])).map
        (fun x => x.drop (pre ++ [er] ++ ext0).length) =
        (evalItem db S (pre ++ [er] ++ ext0) it).flatMap fun r =>
          ((evalFroms db S r0 [pre ++ [er] ++ (ext0 ++ [r])]).map
            fun x => x.drop (pre ++ [er] ++ (ext0 ++ [r])).length).map (r :: ·) := by
      rw [evalFroms_flatMap, List.flatMap_map, List.map_flatMap]
      apply flatMap_congr'; intro r _
      simp only [List.append_assoc]
      rw [List.map_map]; apply List.map_congr_left; intro x hx
      obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S r0 _ x hx
      simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
    have hfm2 : (evalFroms db S (selfRemapFroms lvl j i lvl r0)
        ((evalItem db S (pre ++ [er] ++ ext0) it).map fun r => pre ++ ext0 ++ [r])).map
        (fun x => x.drop (pre ++ ext0).length) =
        (evalItem db S (pre ++ [er] ++ ext0) it).flatMap fun r =>
          ((evalFroms db S (selfRemapFroms lvl j i lvl r0) [pre ++ (ext0 ++ [r])]).map
            fun x => x.drop (pre ++ (ext0 ++ [r])).length).map (r :: ·) := by
      rw [evalFroms_flatMap, List.flatMap_map, List.map_flatMap]
      apply flatMap_congr'; intro r _
      simp only [List.append_assoc]
      rw [List.map_map]; apply List.map_congr_left; intro x hx
      obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S (selfRemapFroms lvl j i lvl r0) _ x hx
      simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
    rw [hfm1, hfm2]
    apply flatMap_congr'; intro r _
    congr 1
    exact selfRemapPost_eval_aux db lvl j i S pre er hS hpre hij her r0 (ext0 ++ [r])
  | .leftJoin its0 on0 :: r0, ext0 => by
    simp only [selfRemapFroms, fromsMapCols, nextDepth, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hcross := selfRemapItems_eval db lvl j i S pre er hS hpre hij her its0 ext0
    have hms_ext :
        (((crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (selfRemapExpr lvl j i (lvl + 1) on0))).map
          fun r => r.drop (pre ++ ext0).length) =
        (((crossItems db S its0 [pre ++ [er] ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on0)).map
          fun r => r.drop (pre ++ [er] ++ ext0).length) := by
      have h1 : (crossItems db S its0 [pre ++ [er] ++ ext0]).filter
            (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on0)) =
          (((crossItems db S its0 [pre ++ [er] ++ ext0]).map fun r => r.drop (pre ++ [er] ++ ext0).length).filter
            fun e1 => isTrue (evalExpr db (S ++ [pre ++ [er] ++ (ext0 ++ e1)]) [] on0)).map
            fun e1 => pre ++ [er] ++ (ext0 ++ e1) := by
        rw [List.filter_map, List.map_map]
        have hcomp : ((crossItems db S its0 [pre ++ [er] ++ ext0]).filter
            (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on0))) =
            ((crossItems db S its0 [pre ++ [er] ++ ext0]).filter
              fun lv' => isTrue (evalExpr db (S ++ [pre ++ [er] ++ (ext0 ++ lv'.drop (pre ++ [er] ++ ext0).length)]) [] on0)) := by
          apply List.filter_congr; intro lv' hlv'
          obtain ⟨e1, rfl, _⟩ := crossItems_prefix db S its0 _ lv' hlv'
          simp [List.append_assoc]
        rw [hcomp]
        have hid : ∀ lv' ∈ (crossItems db S its0 [pre ++ [er] ++ ext0]).filter
            (fun lv' => isTrue (evalExpr db (S ++ [pre ++ [er] ++ (ext0 ++ lv'.drop (pre ++ [er] ++ ext0).length)]) [] on0)),
            pre ++ [er] ++ (ext0 ++ lv'.drop (pre ++ [er] ++ ext0).length) = lv' := by
          intro lv' hlv'
          obtain ⟨e1, rfl, _⟩ := crossItems_prefix db S its0 _ lv' (List.mem_filter.mp hlv').1
          simp [List.append_assoc]
        exact ((List.map_congr_left hid).trans (List.map_id _)).symm
      have h2 : (crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter
            (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (selfRemapExpr lvl j i (lvl + 1) on0))) =
          (((crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).map fun r => r.drop (pre ++ ext0).length).filter
            fun e1 => isTrue (evalExpr db (S ++ [pre ++ (ext0 ++ e1)]) [] (selfRemapExpr lvl j i (lvl + 1) on0))).map
            fun e1 => pre ++ (ext0 ++ e1) := by
        rw [List.filter_map, List.map_map]
        have hcomp : ((crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter
            (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (selfRemapExpr lvl j i (lvl + 1) on0)))) =
            ((crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter
              fun lv' => isTrue (evalExpr db (S ++ [pre ++ (ext0 ++ lv'.drop (pre ++ ext0).length)]) [] (selfRemapExpr lvl j i (lvl + 1) on0))) := by
          apply List.filter_congr; intro lv' hlv'
          obtain ⟨e1, rfl, _⟩ := crossItems_prefix db S (selfRemapItems lvl j i lvl its0) _ lv' hlv'
          simp [List.append_assoc]
        rw [hcomp]
        have hid : ∀ lv' ∈ (crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter
            (fun lv' => isTrue (evalExpr db (S ++ [pre ++ (ext0 ++ lv'.drop (pre ++ ext0).length)]) [] (selfRemapExpr lvl j i (lvl + 1) on0))),
            pre ++ (ext0 ++ lv'.drop (pre ++ ext0).length) = lv' := by
          intro lv' hlv'
          obtain ⟨e1, rfl, _⟩ := crossItems_prefix db S (selfRemapItems lvl j i lvl its0) _ lv' (List.mem_filter.mp hlv').1
          simp [List.append_assoc]
        exact ((List.map_congr_left hid).trans (List.map_id _)).symm
      rw [h1, h2, List.map_map, List.map_map]
      have hid1 : (fun x => x.drop (pre ++ [er] ++ ext0).length) ∘ (fun e1 => pre ++ [er] ++ (ext0 ++ e1)) = id := by
        funext e1; simp [List.append_assoc]
      have hid2 : (fun x => x.drop (pre ++ ext0).length) ∘ (fun e1 => pre ++ (ext0 ++ e1)) = id := by
        funext e1; simp [List.append_assoc]
      rw [hid1, hid2, List.map_id, List.map_id, hcross]
      apply List.filter_congr; intro e1 _
      have hR' : SelfRemapRel lvl j i (lvl + 1) (S ++ [pre ++ [er] ++ (ext0 ++ e1)]) (S ++ [pre ++ (ext0 ++ e1)]) :=
        ⟨by simp [hS], by omega, fun h => by omega, fun _ => StackSelfRemap.append_at hS hpre hij her⟩
      exact congrArg isTrue (evalExpr_mapCols (selfRemap_spec db lvl j i) hR' .nil on0 (expr_allCols_true _ _ on0))
    have hempty : ((crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] (selfRemapExpr lvl j i (lvl + 1) on0))).isEmpty =
        ((crossItems db S its0 [pre ++ [er] ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on0)).isEmpty := by
      have hlen := congrArg List.length hms_ext
      simp only [List.length_map] at hlen
      rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hlen]
    rw [hempty]
    split
    · have hnull : (selfRemapItems lvl j i lvl its0).map (fun _ => (nullRow : Row α)) =
          its0.map (fun _ => (nullRow : Row α)) := itemListMapCols_map_nullRow _ _ _ its0
      rw [hnull]
      let pad := its0.map (fun _ => (nullRow : Row α))
      have ih' := selfRemapPost_eval_aux db lvl j i S pre er hS hpre hij her r0 (ext0 ++ pad)
      have h1 : (evalFroms db S r0 [pre ++ [er] ++ ext0 ++ pad]).map (fun r => r.drop (pre ++ [er] ++ ext0).length) =
          ((evalFroms db S r0 [pre ++ [er] ++ (ext0 ++ pad)]).map (fun r => r.drop (pre ++ [er] ++ (ext0 ++ pad)).length)).map (pad ++ ·) := by
        rw [List.map_map]; simp only [List.append_assoc]; apply List.map_congr_left; intro r hr
        obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_acc db S r0 _ r hr
        simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
      have h2 : (evalFroms db S (selfRemapFroms lvl j i lvl r0) [pre ++ ext0 ++ pad]).map (fun r => r.drop (pre ++ ext0).length) =
          ((evalFroms db S (selfRemapFroms lvl j i lvl r0) [pre ++ (ext0 ++ pad)]).map (fun r => r.drop (pre ++ (ext0 ++ pad)).length)).map (pad ++ ·) := by
        rw [List.map_map]; simp only [List.append_assoc]; apply List.map_congr_left; intro r hr
        obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_acc db S (selfRemapFroms lvl j i lvl r0) _ r hr
        simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
      rw [h1, h2, ih']
    · rw [evalFroms_flatMap, evalFroms_flatMap, List.map_flatMap, List.map_flatMap]
      have hfm1 : ((crossItems db S its0 [pre ++ [er] ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on0)).flatMap
            (fun lv => (evalFroms db S r0 [lv]).map fun r => r.drop (pre ++ [er] ++ ext0).length) =
          (((crossItems db S its0 [pre ++ [er] ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on0)).map fun r => r.drop (pre ++ [er] ++ ext0).length).flatMap
            fun e1 => ((evalFroms db S r0 [pre ++ [er] ++ (ext0 ++ e1)]).map
              fun r => r.drop (pre ++ [er] ++ (ext0 ++ e1)).length).map (e1 ++ ·) := by
        rw [List.flatMap_map]; apply flatMap_congr'; intro lv hlv
        simp only [List.mem_filter] at hlv
        obtain ⟨e1, rfl, _⟩ := crossItems_prefix db S its0 _ lv hlv.1
        have hdrop : (pre ++ [er] ++ ext0 ++ e1).drop (pre ++ [er] ++ ext0).length = e1 := by simp
        rw [hdrop, List.map_map]
        simp only [List.append_assoc]
        apply List.map_congr_left; intro r hr
        obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_acc db S r0 _ r hr
        simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
      have hfm2 : ((crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (selfRemapExpr lvl j i (lvl + 1) on0))).flatMap
            (fun lv => (evalFroms db S (selfRemapFroms lvl j i lvl r0) [lv]).map fun r => r.drop (pre ++ ext0).length) =
          (((crossItems db S (selfRemapItems lvl j i lvl its0) [pre ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (selfRemapExpr lvl j i (lvl + 1) on0))).map fun r => r.drop (pre ++ ext0).length).flatMap
            fun e1 => ((evalFroms db S (selfRemapFroms lvl j i lvl r0) [pre ++ (ext0 ++ e1)]).map
              fun r => r.drop (pre ++ (ext0 ++ e1)).length).map (e1 ++ ·) := by
        rw [List.flatMap_map]; apply flatMap_congr'; intro lv hlv
        simp only [List.mem_filter] at hlv
        obtain ⟨e1, rfl, _⟩ := crossItems_prefix db S (selfRemapItems lvl j i lvl its0) _ lv hlv.1
        have hdrop : (pre ++ ext0 ++ e1).drop (pre ++ ext0).length = e1 := by simp
        rw [hdrop, List.map_map]
        simp only [List.append_assoc]
        apply List.map_congr_left; intro r hr
        obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_acc db S (selfRemapFroms lvl j i lvl r0) _ r hr
        simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
      rw [hfm1, hfm2, hms_ext]
      apply flatMap_congr'; intro e1 _
      congr 1
      exact selfRemapPost_eval_aux db lvl j i S pre er hS hpre hij her r0 (ext0 ++ e1)

private theorem findSelfJoinSplit_spec {m : Mapping} {lvl : Nat} {filter : List Expr} :
    ∀ {rest pre0 : List From} {i : Nat} {pairs : List (String × String)} {pre post : List From},
      findSelfJoinSplit m lvl filter pre0 rest = some (i, pairs, pre, post) →
      ∃ nodeTbl nm,
        pre0 ++ rest = pre ++ [.item (.table nodeTbl)] ++ post ∧
        (i, nodeTbl) ∈ tablePositions 0 pre ∧
        nm ∈ m.nodes ∧ nm.table = nodeTbl ∧ nm.key ≠ [] ∧
        pairs = nm.key.map (fun k => (k, k)) ∧
        hasAllKeyEqs lvl i (fromsWidth pre) filter pairs = true := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; simp [findSelfJoinSplit] at h
  | cons f post0 ih =>
    intro pre0 i pairs pre post h
    cases f with
    | leftJoin _ _ => simp only [findSelfJoinSplit] at h; have := ih h; simpa [List.append_assoc] using this
    | item it =>
      cases it with
      | table nodeTbl =>
        simp only [findSelfJoinSplit] at h
        cases hhit : ((tablePositions 0 pre0).findSome? fun x =>
          if x.2 == nodeTbl then
            (findNodeKeys m nodeTbl).findSome? fun ks =>
              let pairs := ks.map fun k => (k, k)
              if hasAllKeyEqs lvl x.1 (fromsWidth pre0) filter pairs then some (x.1, pairs, pre0, post0)
              else none
          else none) with
        | some res =>
          simp only [hhit, Option.some.injEq] at h; subst h
          rw [List.findSome?_eq_some_iff] at hhit
          obtain ⟨_, ⟨i', tbl⟩, _, hpos_eq, hmatch, _⟩ := hhit
          have hpos_mem : (i', tbl) ∈ tablePositions 0 pre0 := by rw [hpos_eq]; simp
          dsimp only at hmatch
          split at hmatch
          · rename_i htbl; simp only [beq_iff_eq] at htbl; subst htbl
            rw [List.findSome?_eq_some_iff] at hmatch
            obtain ⟨_, ks, _, hks_eq, hks_match, _⟩ := hmatch
            have hks_mem : ks ∈ findNodeKeys m tbl := by rw [hks_eq]; simp
            obtain ⟨nm, hnm_mem, hnm_opt⟩ := List.mem_filterMap.mp hks_mem
            split at hnm_opt
            · rename_i hnm_cond
              cases hnm_opt
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hnm_cond
              split at hks_match
              · rename_i hkeq
                simp only [Option.some.injEq, Prod.mk.injEq] at hks_match
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hks_match
                exact ⟨tbl, nm, by simp, hpos_mem, hnm_mem, hnm_cond.1, hnm_cond.2, rfl, hkeq⟩
              · cases hks_match
            · cases hnm_opt
          · cases hmatch
        | none => simp only [hhit] at h; have := ih h; simpa [List.append_assoc] using this
      | _ => simp only [findSelfJoinSplit] at h; have := ih h; simpa [List.append_assoc] using this

private theorem zip_self_eq_map (ks : List String) :
    ks.zip ks = ks.map (fun k => (k, k)) := by
  induction ks with
  | nil => rfl
  | cons k rest ih => simp [ih]

/-- Core soundness of one step of `selfJoinElim`. -/
theorem selfJoinElimStep_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) {S : Stack α} {q q' : Select}
    (h : selfJoinElimStep m S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => simp [selfJoinElimStep] at h
  | mk dis items froms filter gb ob off lim =>
    simp only [selfJoinElimStep] at h
    cases hsplit : findSelfJoinSplit m S.length filter [] froms with
    | none => simp [hsplit] at h
    | some res =>
      rcases res with ⟨i, pairs, pre, post⟩
      simp only [hsplit, Option.some.injEq] at h
      subst h
      let lvl := S.length
      obtain ⟨nodeTbl, nm, hfroms_eq, hpos_mem, hnm, hntbl, _, hpairs_eq, hkeys⟩ :=
        findSelfJoinSplit_spec hsplit
      simp only [List.nil_append] at hfroms_eq
      let j := fromsWidth pre
      let filter' := filter.filter fun e => !isElimKeyEq lvl i j pairs e
      rw [hfroms_eq]
      have hpre_all : ∀ a ∈ evalFroms db S pre [[]],
          a.length = j ∧ i < j ∧ ∃ er ∈ db nodeTbl, a[i]? = some er := by
        intro a ha
        have hlen : a.length = j := by
          obtain ⟨x, hx, ext, rfl, hext⟩ := evalFroms_prefix_acc db S pre [[]] a ha
          simp only [List.mem_singleton] at hx; subst hx; simp [j, hext]
        have ⟨hlt, hget⟩ := evalFroms_tablePositions db S pre 0 [[]]
          (fun x hx => by simp at hx; subst hx; rfl) i nodeTbl hpos_mem
        exact ⟨hlen, by simpa [j] using hlt, hget a ha⟩
      have hkept_rel : Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]))
          ((evalFroms db S (pre ++ [.item (.table nodeTbl)] ++ post) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
          ((evalFroms db S (pre ++ selfRemapFroms lvl j i lvl post) [[]]).filter fun lv =>
            holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter')) := by
        rw [evalFroms_append, evalFroms_append, evalFroms_append]
        have hmid : evalFroms db S [.item (.table nodeTbl)] (evalFroms db S pre [[]]) =
            (evalFroms db S pre [[]]).flatMap fun lv_pre => (db nodeTbl).map fun nr => lv_pre ++ [nr] := by
          simp [evalFroms, evalItem]
        rw [hmid, evalFroms_flatMap db S post, evalFroms_flatMap db S (selfRemapFroms lvl j i lvl post),
            List.flatMap_assoc, crossItems_filter_flatMap, crossItems_filter_flatMap]
        have hgo : ∀ xs : List (Level α),
            (∀ a ∈ xs, a.length = j ∧ i < j ∧ ∃ er ∈ db nodeTbl, a[i]? = some er) →
            Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]))
              (xs.flatMap fun lv_pre =>
                ((db nodeTbl).map fun nr => lv_pre ++ [nr]).flatMap fun x =>
                  (evalFroms db S post [x]).filter fun lv => holdsAll db (S ++ [lv]) filter)
              (xs.flatMap fun lv_pre =>
                (evalFroms db S (selfRemapFroms lvl j i lvl post) [lv_pre]).filter fun lv =>
                  holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter')) := by
          intro xs hxs
          induction xs with
          | nil => exact .nil
          | cons lv_pre rest ih =>
            simp only [List.flatMap_cons]
            apply Forall2.append _ (ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)))
            obtain ⟨hlv_len, hij, er, her_mem, her_get⟩ := hxs lv_pre (List.mem_cons_self ..)
            have her_nm : er ∈ db nm.table := hntbl ▸ her_mem
            have hpw_nm := (hv.1 nm hnm).2
            have hsome_er := (hv.1 nm hnm).1 er her_nm
            rw [← hntbl, List.flatMap_map]
            have hcollapse :
                (db nm.table).flatMap (fun nr =>
                  (evalFroms db S post [lv_pre ++ [nr]]).filter fun lv => holdsAll db (S ++ [lv]) filter) =
                (evalFroms db S post [lv_pre ++ [er]]).filter fun lv => holdsAll db (S ++ [lv]) filter := by
              apply flatMap_collapse_unique _ hpw_nm her_nm _ (fun r h => h rfl)
              intro nr hnr hne
              obtain ⟨lv, hlv⟩ := List.exists_mem_of_ne_nil _ hne
              simp only [List.mem_filter] at hlv
              obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S post _ lv hlv.1
              simp only [List.mem_singleton] at ha; subst ha
              have hi_ext : (lv_pre ++ [nr] ++ ext)[i]? = some er := by
                rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact her_get
              have hj_ext : (lv_pre ++ [nr] ++ ext)[j]? = some nr := by
                rw [List.append_assoc, List.getElem?_append_right (by omega), show j - lv_pre.length = 0 by omega]; simp
              have hkeys' : hasAllKeyEqs lvl i j filter (nm.key.zip nm.key) = true := by
                rw [zip_self_eq_map, ← hpairs_eq]; exact hkeys
              have hkeq := hasAllKeyEqs_implies_keyEq hi_ext hj_ext hlv.2 rfl hkeys'
              have h1 := ((keyEq_eq_iff _ _).mp hkeq).1
              exact pairwise_unique hpw_nm hnr her_nm (fun h => h h1) (fun h => h h1.symm)
            rw [hcollapse]
            have hexts := selfRemapPost_eval_aux db lvl j i S lv_pre er rfl hlv_len hij her_get post []
            have hpair_raw : Forall2 (fun lv1 lv2 =>
                ∃ ext, lv1 = lv_pre ++ [er] ++ ext ∧ lv2 = lv_pre ++ ext)
                (evalFroms db S post [lv_pre ++ [er]])
                (evalFroms db S (selfRemapFroms lvl j i lvl post) [lv_pre]) := by
              have hmap1 : evalFroms db S post [lv_pre ++ [er]] =
                  ((evalFroms db S post [lv_pre ++ [er]]).map fun r => r.drop (lv_pre ++ [er]).length).map
                    fun ext => lv_pre ++ [er] ++ ext := by
                rw [List.map_map]
                have hid : ∀ r ∈ evalFroms db S post [lv_pre ++ [er]],
                    lv_pre ++ [er] ++ r.drop (lv_pre ++ [er]).length = r := by
                  intro r hr; obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S post _ r hr
                  simp only [List.mem_singleton] at ha; subst ha; simp
                exact ((List.map_congr_left hid).trans (List.map_id _)).symm
              have hmap2 : evalFroms db S (selfRemapFroms lvl j i lvl post) [lv_pre] =
                  ((evalFroms db S (selfRemapFroms lvl j i lvl post) [lv_pre]).map fun r => r.drop lv_pre.length).map
                    fun ext => lv_pre ++ ext := by
                rw [List.map_map]
                have hid : ∀ r ∈ evalFroms db S (selfRemapFroms lvl j i lvl post) [lv_pre],
                    lv_pre ++ r.drop lv_pre.length = r := by
                  intro r hr; obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S (selfRemapFroms lvl j i lvl post) _ r hr
                  simp only [List.mem_singleton] at ha; subst ha; simp
                exact ((List.map_congr_left hid).trans (List.map_id _)).symm
              rw [hmap1, hmap2]
              simp only [List.append_nil] at hexts
              rw [hexts]
              exact Forall2.of_map (R := fun lv1 lv2 => ∃ ext, lv1 = lv_pre ++ [er] ++ ext ∧ lv2 = lv_pre ++ ext)
                fun ext _ => ⟨ext, rfl, rfl⟩
            have hfilt := hpair_raw.filter (p := fun lv => holdsAll db (S ++ [lv]) filter)
              (q := fun lv => holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter')) (by
                intro lv1 lv2 hrel
                obtain ⟨ext, rfl, rfl⟩ := hrel
                have hsr := StackSelfRemap.append_at (S := S) rfl hlv_len hij her_get (post := ext)
                have hR : SelfRemapRel lvl j i (lvl + 1) (S ++ [lv_pre ++ [er] ++ ext]) (S ++ [lv_pre ++ ext]) :=
                  ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
                dsimp only
                rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
                    evalValues_mapCols (selfRemap_spec db lvl j i) hR .nil filter' (exprs_allCols_true _ _ filter')]
                rw [← holdsAll_eq_evalValues, ← holdsAll_eq_evalValues]
                -- Show `holdsAll ... filter = holdsAll ... filter'` because every eliminated key eq is `er k = er k` (non-null!).
                have hdrop : ∀ e ∈ filter, isElimKeyEq lvl i j pairs e = true →
                    isTrue (evalExpr db (S ++ [lv_pre ++ [er] ++ ext]) [] e) = true := by
                  intro e _ helim
                  simp only [isElimKeyEq, List.any_eq_true] at helim
                  obtain ⟨⟨pk, fk⟩, hmem, hkeq⟩ := helim
                  rw [hpairs_eq, List.mem_map] at hmem
                  obtain ⟨k, hk_mem, hpf⟩ := hmem
                  cases hpf
                  have hk_some : (er pk).isSome = true := hsome_er pk hk_mem
                  cases hval : er pk with
                  | none => simp [hval] at hk_some
                  | some v =>
                    have hgetS : (S ++ [lv_pre ++ [er] ++ ext])[lvl]? = some (lv_pre ++ [er] ++ ext) := by
                      rw [List.getElem?_append_right (Nat.le_refl _)]; simp [lvl]
                    have hi_ext : (lv_pre ++ [er] ++ ext)[i]? = some er := by
                      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact her_get
                    have hj_ext : (lv_pre ++ [er] ++ ext)[j]? = some er := by
                      rw [List.append_assoc, List.getElem?_append_right (by omega), show j - lv_pre.length = 0 by omega]; simp
                    cases e with
                    | cmp op x y =>
                      cases op with
                      | eq =>
                        cases x with
                        | col l1 p1 c1 =>
                          cases y with
                          | col l2 p2 c2 =>
                            simp only [isKeyEqExpr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkeq
                            rcases hkeq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                            · simp only [evalExpr, lookupCol, hgetS, hi_ext, hj_ext, hval, cmpCell, cmpVal, decide_true, isTrue_ofBool]
                            · simp only [evalExpr, lookupCol, hgetS, hi_ext, hj_ext, hval, cmpCell, cmpVal, decide_true, isTrue_ofBool]
                          | _ => simp [isKeyEqExpr] at hkeq
                        | _ => simp [isKeyEqExpr] at hkeq
                      | _ => simp [isKeyEqExpr] at hkeq
                    | _ => simp [isKeyEqExpr] at hkeq
                have hfilt_eq : ∀ fs : List Expr,
                    (∀ e ∈ fs, isElimKeyEq lvl i j pairs e = true →
                      isTrue (evalExpr db (S ++ [lv_pre ++ [er] ++ ext]) [] e) = true) →
                    holdsAll db (S ++ [lv_pre ++ [er] ++ ext]) fs =
                    holdsAll db (S ++ [lv_pre ++ [er] ++ ext]) (fs.filter fun e => !isElimKeyEq lvl i j pairs e) := by
                  intro fs hfs
                  induction fs with
                  | nil => rfl
                  | cons e rest ihf =>
                    simp only [holdsAll, List.filter_cons]
                    cases he : isElimKeyEq lvl i j pairs e with
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [hfs e (List.mem_cons_self ..) he, Bool.true_and]
                      exact ihf (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
                    | false =>
                      simp only [Bool.not_false, ↓reduceIte, holdsAll]
                      rw [ihf (fun x hx => hfs x (List.mem_cons_of_mem _ hx))]
                exact hfilt_eq filter hdrop)
            have hweaken : ∀ {xs ys},
                Forall2 (fun lv1 lv2 => ∃ ext, lv1 = lv_pre ++ [er] ++ ext ∧ lv2 = lv_pre ++ ext) xs ys →
                Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) xs ys := by
              intro xs ys hrel
              induction hrel with
              | nil => exact .nil
              | cons h1 _ ih =>
                obtain ⟨ext, rfl, rfl⟩ := h1
                exact .cons (StackSelfRemap.append_at rfl hlv_len hij her_get) ih
            exact hweaken hfilt
        have h1 := hgo (evalFroms db S pre [[]]) hpre_all
        simpa only [crossItems_filter_flatMap] using h1
      -- Output items + grouping
      have hout_eq : ∀ {g1 g2 : List (Level α × List (Level α))},
          Forall2 (fun p1 p2 =>
            StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
            Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2) g1 g2 →
          g2.map (fun p => evalItems db (S ++ [p.1]) p.2 (selfRemapOutItems lvl j i (lvl + 1) items)) =
          g1.map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        intro g1 g2 hg
        induction hg with
        | nil => rfl
        | @cons p1 p2 _ _ h1 _ ihg =>
          simp only [List.map_cons, ihg]; congr 1
          have hRp : SelfRemapRel lvl j i (lvl + 1) (S ++ [p1.1]) (S ++ [p2.1]) :=
            ⟨by simp [lvl], by omega, fun h => by omega, fun _ => h1.1⟩
          have hfor : Forall2 (fun lv1 lv2 =>
              SelfRemapRel lvl j i (lvl + 1) ((S ++ [p1.1]).dropLast ++ [lv1]) ((S ++ [p2.1]).dropLast ++ [lv2])) p1.2 p2.2 := by
            have hconv : ∀ {xs ys : List (Level α)},
                Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) xs ys →
                Forall2 (fun lv1 lv2 => SelfRemapRel lvl j i (lvl + 1) ((S ++ [p1.1]).dropLast ++ [lv1]) ((S ++ [p2.1]).dropLast ++ [lv2])) xs ys := by
              intro xs ys h; induction h with
              | nil => exact .nil
              | cons ha _ iha =>
                refine .cons ?_ iha; simp only [List.dropLast_concat]
                exact ⟨by simp [lvl], by omega, fun h => by omega, fun _ => ha⟩
            exact hconv h1.2
          exact evalItems_mapCols (selfRemap_spec db lvl j i) hRp hfor items (items_allCols_true _ _ items)
      have hheadD_for : ∀ {l1 l2 : List (Level α)},
          Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
          StackSelfRemap lvl j i (S ++ [l1.headD []]) (S ++ [l2.headD []]) := by
        intro l1 l2 hrel; cases hrel with
        | nil => exact StackSelfRemap.append_nil rfl
        | cons h1 _ => exact h1
      cases gb with
      | none =>
        have hmk_none : ∀ {l1 l2 : List (Level α)},
            Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
            Forall2 (fun p1 p2 =>
              StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              (l1.map fun lv => (lv, [lv])) (l2.map fun lv => (lv, [lv])) := by
          intro l1 l2 h; induction h with
          | nil => exact .nil
          | cons h1 _ ih => exact .cons ⟨h1, .cons h1 .nil⟩ ih
        have hpre := hout_eq (hmk_none hkept_rel)
        unfold evalSelect; simp only [optExprsMapCols]; rw [hpre]
      | some ks =>
        cases ks with
        | nil =>
          have hgs : Forall2 (fun p1 p2 =>
              StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              [(((evalFroms db S (pre ++ [.item (.table nodeTbl)] ++ post) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
                (evalFroms db S (pre ++ [.item (.table nodeTbl)] ++ post) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
              [(((evalFroms db S (pre ++ selfRemapFroms lvl j i lvl post) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter')).headD [],
                (evalFroms db S (pre ++ selfRemapFroms lvl j i lvl post) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter'))] :=
            .cons ⟨hheadD_for hkept_rel, hkept_rel⟩ .nil
          have hpre := hout_eq hgs
          unfold evalSelect; simp only [optExprsMapCols, exprsMapCols]; rw [hpre]
        | cons k rest =>
          have hkey_eq : ∀ lv1 lv2,
              StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]) →
              evalKeys db (S ++ [lv2]) (selfRemapExpr lvl j i (lvl + 1) k :: selfRemapExprs lvl j i (lvl + 1) rest) =
              evalKeys db (S ++ [lv1]) (k :: rest) := by
            intro lv1 lv2 hsr
            have hRk : SelfRemapRel lvl j i (lvl + 1) (S ++ [lv1]) (S ++ [lv2]) :=
              ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
            change evalKeys db (S ++ [lv2]) (selfRemapExprs lvl j i (lvl + 1) (k :: rest)) =
              evalKeys db (S ++ [lv1]) (k :: rest)
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues,
              evalValues_mapCols (selfRemap_spec db lvl j i) hRk .nil (k :: rest) (exprs_allCols_true _ _ (k :: rest))]
          have hgb_for := hkept_rel.groupBy_eq (fun a b hab => (hkey_eq a b hab).symm)
          have hmk_some : ∀ {g1 g2 : List (List (Level α))},
              Forall2 (Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]))) g1 g2 →
              Forall2 (fun p1 p2 =>
                StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
                Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
                (g1.map fun g => (g.headD [], g)) (g2.map fun g => (g.headD [], g)) := by
            intro g1 g2 h; induction h with
            | nil => exact .nil
            | cons h1 _ ih => exact .cons ⟨hheadD_for h1, h1⟩ ih
          have hpre := hout_eq (hmk_some hgb_for)
          unfold evalSelect; simp only [optExprsMapCols, exprsMapCols]; rw [hpre]

theorem selfJoinElimLoop_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) :
    ∀ (n : Nat) (S : Stack α) (q : Select),
      evalSelect db S (selfJoinElimLoop m S.length n q) = evalSelect db S q
  | 0, _, _ => rfl
  | n + 1, S, q => by
    unfold selfJoinElimLoop
    cases h : selfJoinElimStep m S.length q with
    | none => rfl
    | some q' =>
      rw [selfJoinElimLoop_sound hv n S q', selfJoinElimStep_sound hv h]

/-- **`selfJoinElim_sound`**: PK self-join elimination preserves `evalQuery db` row-for-row
on every valid database. -/
theorem selfJoinElim_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (selfJoinElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact selfJoinElimLoop_sound hv froms.length S _
    | unionAll _ _ _ => rfl) [] q

end SelfJoinSoundness

/-! ## Part 3: PK self-join elimination inside `LEFT OUTER JOIN` blocks -/

/-- Find an eliminable PK self-join `(i, pairs, preItems, postItems)` inside a single
`LEFT JOIN` item list, where both `i` and `j = basePos + preIts.length` scan the same
node table `nodeTbl` and `on` equates all primary key columns. -/
def findLeftJoinSelfItemSplit (m : Mapping) (lvl basePos : Nat) (on : Expr)
    (preIts : List Item) : List Item → Option (Nat × List (String × String) × List Item × List Item)
  | [] => none
  | .table nodeTbl :: postIts =>
    let j := basePos + preIts.length
    let onFs := flattenAndExpr on
    let hit := (itemTablePositions basePos preIts).findSome? fun (i, tbl) =>
      if tbl == nodeTbl then
        (findNodeKeys m nodeTbl).findSome? fun ks =>
          let pairs := ks.map fun k => (k, k)
          if hasAllKeyEqs lvl i j onFs pairs then some (i, pairs, preIts, postIts)
          else none
      else none
    match hit with
    | some res => some res
    | none => findLeftJoinSelfItemSplit m lvl basePos on (preIts ++ [.table nodeTbl]) postIts
  | it :: postIts =>
    findLeftJoinSelfItemSplit m lvl basePos on (preIts ++ [it]) postIts

/-- Find a `LEFT JOIN` entry in `froms` containing an eliminable PK self-join. -/
def findLeftJoinSelfSplit (m : Mapping) (lvl : Nat)
    (preFroms : List From) : List From →
    Option (Nat × List (String × String) × List From × List Item × List Item × Expr × List From)
  | [] => none
  | .leftJoin is on :: postFroms =>
    let basePos := fromsWidth preFroms
    match findLeftJoinSelfItemSplit m lvl basePos on [] is with
    | some (i, pairs, preIts, postIts) => some (i, pairs, preFroms, preIts, postIts, on, postFroms)
    | none => findLeftJoinSelfSplit m lvl (preFroms ++ [.leftJoin is on]) postFroms
  | f :: postFroms =>
    findLeftJoinSelfSplit m lvl (preFroms ++ [f]) postFroms

/-- One step of PK self-join elimination inside a `LEFT JOIN`. -/
def leftJoinSelfJoinElimStep (m : Mapping) (lvl : Nat) : Select → Option Select
  | .mk dis items froms filter gb ob off lim =>
    match findLeftJoinSelfSplit m lvl [] froms with
    | some (i, pairs, preFroms, preIts, postIts, on, postFroms) =>
      let j := fromsWidth preFroms + preIts.length
      let is' := preIts ++ selfRemapItems lvl j i lvl postIts
      let on' := selfRemapExpr lvl j i (lvl + 1) (stripOnKeyEqs lvl i j pairs on)
      some (.mk dis
        (selfRemapOutItems lvl j i (lvl + 1) items)
        (preFroms ++ [.leftJoin is' on'] ++ selfRemapFroms lvl j i lvl postFroms)
        (selfRemapExprs lvl j i (lvl + 1) filter)
        (selfRemapOptExprs lvl j i (lvl + 1) gb)
        ob off lim)
    | none => none
  | .unionAll .. => none

def leftJoinSelfJoinElimLoop (m : Mapping) (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match leftJoinSelfJoinElimStep m lvl q with
    | some q' => leftJoinSelfJoinElimLoop m lvl n q'
    | none => q

def leftJoinSelfJoinElimOnSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => leftJoinSelfJoinElimLoop m lvl (fromsWidth froms) q
  | q => q

/-- Certified PK self-join elimination inside `LEFT OUTER JOIN` blocks across a full SQL query. -/
def leftJoinSelfJoinElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (leftJoinSelfJoinElimOnSelect m) 0

private theorem leftJoinSelfJoinElimStep_outputNames (m : Mapping) (lvl : Nat) :
    ∀ {q q' : Select}, leftJoinSelfJoinElimStep m lvl q = some q' → q'.outputNames = q.outputNames
  | .mk .., _, h => by
    simp only [leftJoinSelfJoinElimStep] at h
    split at h
    · cases h; simp [Select.outputNames, itemsMapCols_names]
    · cases h
  | .unionAll .., _, h => by simp [leftJoinSelfJoinElimStep] at h

private theorem leftJoinSelfJoinElimLoop_outputNames (m : Mapping) (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (leftJoinSelfJoinElimLoop m lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold leftJoinSelfJoinElimLoop
    cases h : leftJoinSelfJoinElimStep m lvl q with
    | none => rfl
    | some q' =>
      rw [leftJoinSelfJoinElimLoop_outputNames m lvl n q', leftJoinSelfJoinElimStep_outputNames m lvl h]

theorem leftJoinSelfJoinElim_outputNames (m : Mapping) (q : Query) :
    (leftJoinSelfJoinElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact leftJoinSelfJoinElimLoop_outputNames m lvl (fromsWidth froms) _
    | unionAll _ _ _ => rfl) 0 q

section LeftJoinSelfJoinSoundness

variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ljSelfRemapItems_eval (db : Tables α) (lvl j i : Nat) :
    ∀ (its : List Item) (S : Stack α) (lv1 lv2 : Level α),
      S.length = lvl → lv1.length = lv2.length + 1 →
      StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]) →
      (crossItems db S its [lv1]).map (fun r => r.drop lv1.length) =
      (crossItems db S (selfRemapItems lvl j i lvl its) [lv2]).map (fun r => r.drop lv2.length)
  | [], _, _, _, _, _, _ => by simp [crossItems, selfRemapItems, itemListMapCols]
  | it :: rest, S, lv1, lv2, hS, hlen, hsr => by
    simp only [crossItems, selfRemapItems, itemListMapCols]
    have hS_eq : SelfRemapRel lvl j i lvl S S :=
      ⟨hS, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
    have hR' : SelfRemapRel lvl j i (nextDepth (some lvl) lvl) (S ++ [lv1]) (S ++ [lv2]) := by
      simp only [nextDepth, beq_self_eq_true, ↓reduceIte]
      exact ⟨by simp [hS], by omega, fun h => by omega, fun _ => hsr⟩
    have hit : evalItem db S lv2 (it.mapCols (some lvl) (selfRemapCol lvl j i) lvl) =
               evalItem db S lv1 it :=
      evalItem_mapCols (selfRemap_spec db lvl j i) hS_eq hR' it (item_allCols_true _ _ it)
    have hflat1 : crossItems db S rest ((evalItem db S lv1 it).map fun r => lv1 ++ [r]) =
        (evalItem db S lv1 it).flatMap fun r => crossItems db S rest [lv1 ++ [r]] := by
      rw [crossItems_flatMap, List.flatMap_map]
    have hflat2 : crossItems db S (itemListMapCols (some lvl) (selfRemapCol lvl j i) lvl rest)
        ((evalItem db S lv2 (it.mapCols (some lvl) (selfRemapCol lvl j i) lvl)).map fun r => lv2 ++ [r]) =
        (evalItem db S lv1 it).flatMap fun r =>
          crossItems db S (itemListMapCols (some lvl) (selfRemapCol lvl j i) lvl rest) [lv2 ++ [r]] := by
      rw [hit, crossItems_flatMap, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hflat1, hflat2, List.map_flatMap, List.map_flatMap]
    congr 1; funext r
    have h1 : (crossItems db S rest [lv1 ++ [r]]).map (fun x => x.drop lv1.length) =
        ((crossItems db S rest [lv1 ++ [r]]).map (fun x => x.drop (lv1 ++ [r]).length)).map (fun ext => r :: ext) := by
      rw [List.map_map]; apply List.map_congr_left
      intro x hx; obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S rest _ x hx
      simp [List.append_assoc]
    have h2 : (crossItems db S (itemListMapCols (some lvl) (selfRemapCol lvl j i) lvl rest) [lv2 ++ [r]]).map (fun x => x.drop lv2.length) =
        ((crossItems db S (itemListMapCols (some lvl) (selfRemapCol lvl j i) lvl rest) [lv2 ++ [r]]).map (fun x => x.drop (lv2 ++ [r]).length)).map (fun ext => r :: ext) := by
      rw [List.map_map]; apply List.map_congr_left
      intro x hx; obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S _ _ x hx
      simp [List.append_assoc]
    rw [h1, h2]
    have hsr' : StackSelfRemap lvl j i (S ++ [lv1 ++ [r]]) (S ++ [lv2 ++ [r]]) := by
      refine ⟨by simp [hsr.1], fun l hl => by
        by_cases hlt : l < S.length
        · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have hge : 1 ≤ l - S.length := by omega
          rw [List.getElem?_eq_none (by simpa using hge), List.getElem?_eq_none (by simpa using hge)],
        fun lv1' hget1 => ?_⟩
      rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega] at hget1
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget1; subst hget1
      have h1 : (S ++ [lv1])[lvl]? = some lv1 := by
        rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega]; simp
      obtain ⟨lv2', h2, hcase⟩ := hsr.2.2 lv1 h1
      rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega] at h2
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
      refine ⟨lv2 ++ [r], by rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega]; simp, ?_⟩
      rcases hcase with ⟨rfl, rfl⟩ | ⟨pre, post, er, rfl, rfl, hpre_len, hij, her⟩
      · simp at hlen
      · exact Or.inr ⟨pre, post ++ [r], er, by simp [List.append_assoc], by simp [List.append_assoc], hpre_len, hij, her⟩
    exact congrArg (List.map (r :: ·))
      (ljSelfRemapItems_eval db lvl j i rest S (lv1 ++ [r]) (lv2 ++ [r]) hS (by simp [hlen]) hsr')

private theorem findLeftJoinSelfItemSplit_spec {m : Mapping} {lvl basePos : Nat} {on : Expr}
    {preIts rest : List Item} {i : Nat} {pairs : List (String × String)} {pre post : List Item}
    (h : findLeftJoinSelfItemSplit m lvl basePos on preIts rest = some (i, pairs, pre, post)) :
    ∃ nodeTbl nm, preIts ++ rest = pre ++ [.table nodeTbl] ++ post ∧
      (i, nodeTbl) ∈ itemTablePositions basePos pre ∧
      nm ∈ m.nodes ∧ nm.table = nodeTbl ∧ nm.key ≠ [] ∧
      pairs = nm.key.map (fun k => (k, k)) ∧
      hasAllKeyEqs lvl i (basePos + pre.length) (flattenAndExpr on) pairs = true := by
  induction rest generalizing preIts with
  | nil => simp [findLeftJoinSelfItemSplit] at h
  | cons it rest ih =>
    cases it with
    | table nodeTbl =>
      simp only [findLeftJoinSelfItemSplit] at h
      split at h
      · rename_i res hhit
        simp only [Option.some.injEq] at h; subst h
        rw [List.findSome?_eq_some_iff] at hhit
        obtain ⟨_, ⟨i', tbl⟩, _, hpos_eq, hfound, _⟩ := hhit
        have hpos : (i', tbl) ∈ itemTablePositions basePos preIts := by rw [hpos_eq]; simp
        dsimp only at hfound
        split at hfound
        · rename_i htbl
          simp only [beq_iff_eq] at htbl; subst htbl
          rw [List.findSome?_eq_some_iff] at hfound
          obtain ⟨_, ks, _, hks_eq, hks_hit, _⟩ := hfound
          have hks_mem : ks ∈ findNodeKeys m tbl := by rw [hks_eq]; simp
          simp only [findNodeKeys, List.mem_filterMap] at hks_mem
          obtain ⟨nm, hnm_mem, hnm_eq⟩ := hks_mem
          split at hnm_eq
          · rename_i hnm_cond
            simp only [Option.some.injEq] at hnm_eq; subst hnm_eq
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hnm_cond
            split at hks_hit
            · rename_i hall
              simp only [Option.some.injEq, Prod.mk.injEq] at hks_hit
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hks_hit
              exact ⟨tbl, nm, by simp, hpos, hnm_mem, hnm_cond.1, hnm_cond.2, rfl, hall⟩
            · simp at hks_hit
          · simp at hnm_eq
        · simp at hfound
      · obtain ⟨nodeTbl', nm, heq, hpos, hnm, hnt, hne, hp, hall⟩ := ih h
        exact ⟨nodeTbl', nm, by simpa [List.append_assoc] using heq, hpos, hnm, hnt, hne, hp, hall⟩
    | _ =>
      simp only [findLeftJoinSelfItemSplit] at h
      obtain ⟨nodeTbl', nm, heq, hpos, hnm, hnt, hne, hp, hall⟩ := ih h
      exact ⟨nodeTbl', nm, by simpa [List.append_assoc] using heq, hpos, hnm, hnt, hne, hp, hall⟩

private theorem findLeftJoinSelfSplit_spec {m : Mapping} {lvl : Nat}
    {preFroms rest : List From} {i : Nat} {pairs : List (String × String)}
    {preF postF : List From} {preIts postIts : List Item} {on : Expr}
    (h : findLeftJoinSelfSplit m lvl preFroms rest = some (i, pairs, preF, preIts, postIts, on, postF)) :
    ∃ nodeTbl nm, preFroms ++ rest = preF ++ [.leftJoin (preIts ++ [.table nodeTbl] ++ postIts) on] ++ postF ∧
      (i, nodeTbl) ∈ itemTablePositions (fromsWidth preF) preIts ∧
      nm ∈ m.nodes ∧ nm.table = nodeTbl ∧ nm.key ≠ [] ∧
      pairs = nm.key.map (fun k => (k, k)) ∧
      hasAllKeyEqs lvl i (fromsWidth preF + preIts.length) (flattenAndExpr on) pairs = true := by
  induction rest generalizing preFroms with
  | nil => simp [findLeftJoinSelfSplit] at h
  | cons f rest ih =>
    cases f with
    | leftJoin is on0 =>
      simp only [findLeftJoinSelfSplit] at h
      cases hhit : findLeftJoinSelfItemSplit m lvl (fromsWidth preFroms) on0 [] is with
      | some res =>
        rcases res with ⟨i0, pairs0, preI0, postI0⟩
        simp only [hhit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨nodeTbl, nm, his_eq, hpos, hnm, hnt, hne, hp, hall⟩ :=
          findLeftJoinSelfItemSplit_spec hhit
        simp only [List.nil_append] at his_eq
        exact ⟨nodeTbl, nm, by simp [his_eq], hpos, hnm, hnt, hne, hp, hall⟩
      | none =>
        simp only [hhit] at h
        obtain ⟨nodeTbl, nm, heq, hpos, hnm, hnt, hne, hp, hall⟩ := ih h
        exact ⟨nodeTbl, nm, by simpa [List.append_assoc] using heq, hpos, hnm, hnt, hne, hp, hall⟩
    | item _ =>
      simp only [findLeftJoinSelfSplit] at h
      obtain ⟨nodeTbl, nm, heq, hpos, hnm, hnt, hne, hp, hall⟩ := ih h
      exact ⟨nodeTbl, nm, by simpa [List.append_assoc] using heq, hpos, hnm, hnt, hne, hp, hall⟩

theorem leftJoinSelfJoinElimStep_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) :
    ∀ {S : Stack α} {q q' : Select},
      leftJoinSelfJoinElimStep m S.length q = some q' →
      evalSelect db S q' = evalSelect db S q
  | S, .unionAll .., _, h => by simp [leftJoinSelfJoinElimStep] at h
  | S, .mk dis items froms filter gb ob off lim, q', h => by
    simp only [leftJoinSelfJoinElimStep] at h
    cases hsplit : findLeftJoinSelfSplit m S.length [] froms with
    | none => simp [hsplit] at h
    | some res =>
      rcases res with ⟨i, pairs, preFroms, preIts, postIts, on, postFroms⟩
      simp only [hsplit, Option.some.injEq] at h
      subst h
      let lvl := S.length
      obtain ⟨nodeTbl, nm, hfroms_eq, hpos_mem, hnm, hntbl, _, hpairs_eq, hkeys⟩ :=
        findLeftJoinSelfSplit_spec hsplit
      simp only [List.nil_append] at hfroms_eq
      let basePos := fromsWidth preFroms
      let j := basePos + preIts.length
      let postIts' := selfRemapItems lvl j i lvl postIts
      let is1 := preIts ++ [.table nodeTbl] ++ postIts
      let is2 := preIts ++ postIts'
      let onStripped := stripOnKeyEqs lvl i j pairs on
      let on' := selfRemapExpr lvl j i (lvl + 1) onStripped
      let RowRel : Level α → Level α → Prop := fun lv1 lv2 =>
        ∃ pre er post0, lv1 = pre ++ [er] ++ post0 ∧ lv2 = pre ++ post0 ∧
          pre.length = j ∧ i < j ∧ pre[i]? = some er
      have hlj_one : ∀ lv0 : Level α, lv0.length = basePos →
          Forall2 RowRel
            (let ms := (crossItems db S is1 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
             if ms.isEmpty then [lv0 ++ is1.map fun _ => nullRow] else ms)
            (let ms := (crossItems db S is2 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')
             if ms.isEmpty then [lv0 ++ is2.map fun _ => nullRow] else ms) := by
        intro lv0 hlv0
        have hpreIts_all : ∀ a ∈ crossItems db S preIts [lv0],
            a.length = j ∧ i < j ∧ ∃ er ∈ db nodeTbl, a[i]? = some er := by
          intro a ha
          have hlen : a.length = j := by
            obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S preIts lv0 a ha
            simp [j, hlv0, hext]
          have ⟨hlt, hget⟩ := crossItems_tablePositions db S preIts basePos [lv0]
            (fun x hx => by simp at hx; subst hx; exact hlv0) i nodeTbl hpos_mem
          exact ⟨hlen, by simpa [j] using hlt, hget a ha⟩
        have hms_rel : Forall2 RowRel
            ((crossItems db S is1 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
            ((crossItems db S is2 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) := by
          simp only [is1, is2]
          rw [crossItems_append, crossItems_append, crossItems_append]
          have hmid : crossItems db S [.table nodeTbl] (crossItems db S preIts [lv0]) =
              (crossItems db S preIts [lv0]).flatMap fun lv_pre => (db nodeTbl).map fun nr => lv_pre ++ [nr] := by
            simp [crossItems, evalItem]
          rw [hmid, crossItems_flatMap db S postIts, crossItems_flatMap db S postIts',
              List.flatMap_assoc, crossItems_filter_flatMap, crossItems_filter_flatMap]
          have hgo : ∀ xs : List (Level α),
              (∀ a ∈ xs, a.length = j ∧ i < j ∧ ∃ er ∈ db nodeTbl, a[i]? = some er) →
              Forall2 RowRel
                (xs.flatMap fun lv_pre =>
                  ((db nodeTbl).map fun nr => lv_pre ++ [nr]).flatMap fun x =>
                    (crossItems db S postIts [x]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
                (xs.flatMap fun lv_pre =>
                  (crossItems db S postIts' [lv_pre]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) := by
            intro xs hxs
            induction xs with
            | nil => exact .nil
            | cons lv_pre rest ih =>
              simp only [List.flatMap_cons]
              apply Forall2.append _ (ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)))
              obtain ⟨hlv_len, hij, er, her_mem, her_get⟩ := hxs lv_pre (List.mem_cons_self ..)
              have her_nm : er ∈ db nm.table := hntbl ▸ her_mem
              have hpw_nm := (hv.1 nm hnm).2
              have hsome_er := (hv.1 nm hnm).1 er her_nm
              have hkv_some : ∀ pk fk, (pk, fk) ∈ pairs → ∃ v, er pk = some v ∧ er fk = some v := by
                intro pk fk hmem
                rw [hpairs_eq, List.mem_map] at hmem
                obtain ⟨k, hk, hpair⟩ := hmem
                simp only [Prod.mk.injEq] at hpair
                obtain ⟨rfl, rfl⟩ := hpair
                have hks : (er k).isSome = true := hsome_er k hk
                cases hv0 : er k with
                | none => simp [hv0] at hks
                | some v => exact ⟨v, rfl, rfl⟩
              rw [← hntbl, List.flatMap_map]
              have hcollapse :
                  (db nm.table).flatMap (fun nr =>
                    (crossItems db S postIts [lv_pre ++ [nr]]).filter fun lv' =>
                      isTrue (evalExpr db (S ++ [lv']) [] on)) =
                  (crossItems db S postIts [lv_pre ++ [er]]).filter fun lv' =>
                    isTrue (evalExpr db (S ++ [lv']) [] on) := by
                apply flatMap_collapse_unique _ hpw_nm her_nm _ (fun r h => h rfl)
                intro nr hnr hne
                obtain ⟨lv, hlv⟩ := List.exists_mem_of_ne_nil _ hne
                simp only [List.mem_filter] at hlv
                obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S postIts _ lv hlv.1
                have hi_ext : (lv_pre ++ [nr] ++ ext)[i]? = some er := by
                  rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact her_get
                have hj_ext : (lv_pre ++ [nr] ++ ext)[j]? = some nr := by
                  rw [List.append_assoc, List.getElem?_append_right (by omega), show j - lv_pre.length = 0 by omega]
                  simp
                have hholds : holdsAll db (S ++ [lv_pre ++ [nr] ++ ext]) (flattenAndExpr on) = true := by
                  rw [← isTrue_eq_holdsAll_flattenAnd]; exact hlv.2
                have hkeys' : hasAllKeyEqs lvl i j (flattenAndExpr on) (nm.key.zip nm.key) = true := by
                  rw [zip_self_eq_map, ← hpairs_eq]; exact hkeys
                have hkeq := hasAllKeyEqs_implies_keyEq hi_ext hj_ext hholds rfl hkeys'
                have h1 := ((keyEq_eq_iff _ _).mp hkeq).1
                exact pairwise_unique hpw_nm hnr her_nm (fun h => h h1) (fun h => h h1.symm)
              rw [hcollapse]
              have hexts := ljSelfRemapItems_eval db lvl j i postIts S (lv_pre ++ [er]) lv_pre rfl (by simp)
                (by simpa using StackSelfRemap.append_at (post := []) rfl hlv_len hij her_get)
              have hpair_raw : Forall2 (fun lv1 lv2 =>
                  ∃ ext, lv1 = lv_pre ++ [er] ++ ext ∧ lv2 = lv_pre ++ ext)
                  (crossItems db S postIts [lv_pre ++ [er]])
                  (crossItems db S postIts' [lv_pre]) := by
                have hmap1 : crossItems db S postIts [lv_pre ++ [er]] =
                    ((crossItems db S postIts [lv_pre ++ [er]]).map fun r => r.drop (lv_pre ++ [er]).length).map
                      fun ext => lv_pre ++ [er] ++ ext := by
                  rw [List.map_map]
                  have hid : ∀ r ∈ crossItems db S postIts [lv_pre ++ [er]],
                      lv_pre ++ [er] ++ r.drop (lv_pre ++ [er]).length = r := by
                    intro r hr; obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S postIts _ r hr; simp
                  exact ((List.map_congr_left hid).trans (List.map_id _)).symm
                have hmap2 : crossItems db S postIts' [lv_pre] =
                    ((crossItems db S postIts' [lv_pre]).map fun r => r.drop lv_pre.length).map
                      fun ext => lv_pre ++ ext := by
                  rw [List.map_map]
                  have hid : ∀ r ∈ crossItems db S postIts' [lv_pre],
                      lv_pre ++ r.drop lv_pre.length = r := by
                    intro r hr; obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S postIts' _ r hr; simp
                  exact ((List.map_congr_left hid).trans (List.map_id _)).symm
                rw [hmap1, hmap2, hexts]
                exact Forall2.of_map (R := fun lv1 lv2 => ∃ ext, lv1 = lv_pre ++ [er] ++ ext ∧ lv2 = lv_pre ++ ext)
                  fun ext _ => ⟨ext, rfl, rfl⟩
              have hfilt := hpair_raw.filter (p := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
                (q := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) (by
                  intro lv1 lv2 hrel
                  obtain ⟨ext, rfl, rfl⟩ := hrel
                  have hi_ext : (lv_pre ++ [er] ++ ext)[i]? = some er := by
                    rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact her_get
                  have hj_ext : (lv_pre ++ [er] ++ ext)[j]? = some er := by
                    rw [List.append_assoc, List.getElem?_append_right (by omega), show j - lv_pre.length = 0 by omega]
                    simp
                  have hsr : StackSelfRemap lvl j i (S ++ [lv_pre ++ [er] ++ ext]) (S ++ [lv_pre ++ ext]) :=
                    StackSelfRemap.append_at rfl hlv_len hij her_get
                  have hR : SelfRemapRel lvl j i (lvl + 1) (S ++ [lv_pre ++ [er] ++ ext]) (S ++ [lv_pre ++ ext]) :=
                    ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
                  have hmap := evalExpr_mapCols (selfRemap_spec db lvl j i) hR .nil onStripped (expr_allCols_true _ _ onStripped)
                  dsimp only
                  rw [← isTrue_stripOnKeyEqs db S (lv_pre ++ [er] ++ ext) hi_ext hj_ext hkv_some on]
                  exact congrArg isTrue hmap.symm)
              have hweaken : ∀ {xs ys},
                  Forall2 (fun lv1 lv2 => ∃ ext, lv1 = lv_pre ++ [er] ++ ext ∧ lv2 = lv_pre ++ ext) xs ys →
                  Forall2 RowRel xs ys := by
                intro xs ys hrel
                induction hrel with
                | nil => exact .nil
                | cons h1 _ ih =>
                  obtain ⟨ext, rfl, rfl⟩ := h1
                  exact .cons ⟨lv_pre, er, ext, rfl, rfl, hlv_len, hij, her_get⟩ ih
              exact hweaken hfilt
          have h1 := hgo (crossItems db S preIts [lv0]) hpreIts_all
          simpa only [crossItems_filter_flatMap] using h1
        have hempty : ((crossItems db S is1 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty =
            ((crossItems db S is2 [lv0]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')).isEmpty := by
          have hlen := Forall2.length hms_rel
          rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hlen]
        dsimp only
        rw [hempty]
        split
        · refine .cons ?_ .nil
          have hmap1 : is1.map (fun _ => (nullRow : Row α)) =
              (preIts.map fun _ => nullRow) ++ [nullRow] ++ (postIts.map fun _ => nullRow) := by
            simp [is1]
          have hmap2 : is2.map (fun _ => (nullRow : Row α)) =
              (preIts.map fun _ => nullRow) ++ (postIts.map fun _ => nullRow) := by
            have hnr : postIts'.map (fun _ => (nullRow : Row α)) = postIts.map (fun _ => (nullRow : Row α)) :=
              itemListMapCols_map_nullRow _ _ _ postIts
            simp [is2, hnr]
          rw [hmap1, hmap2]
          have hpre_len : (lv0 ++ preIts.map fun _ => (nullRow : Row α)).length = j := by
            simp [j, hlv0]
          have ⟨hlt, _⟩ := crossItems_tablePositions db S preIts basePos [lv0]
            (fun x hx => by simp at hx; subst hx; exact hlv0) i nodeTbl hpos_mem
          have hget_i : (lv0 ++ preIts.map fun _ => (nullRow : Row α))[i]? = some (nullRow : Row α) := by
            have hge : basePos ≤ i := by
              have haux : ∀ (pos : Nat) (its : List Item), (i, nodeTbl) ∈ itemTablePositions pos its → pos ≤ i := by
                intro pos its; induction its generalizing pos with
                | nil => intro h; simp [itemTablePositions] at h
                | cons it rest ih =>
                  cases it with
                  | table t =>
                    intro h; simp only [itemTablePositions, List.mem_cons] at h
                    rcases h with ⟨rfl, _⟩ | h'
                    · exact Nat.le_refl _
                    · have := ih (pos + 1) h'; omega
                  | _ =>
                    intro h; simp only [itemTablePositions] at h
                    have := ih (pos + 1) h; omega
              exact haux basePos preIts hpos_mem
            rw [List.getElem?_append_right (by omega)]
            simp [hlv0, show i - basePos < preIts.length by omega]
          exact ⟨lv0 ++ preIts.map fun _ => nullRow, nullRow, postIts.map fun _ => nullRow,
            by simp [List.append_assoc], by simp [List.append_assoc], hpre_len, hlt, hget_i⟩
        · exact hms_rel
      -- Chain `preFroms`, the `LEFT JOIN`, `postFroms`, `filter`, `gb`, and `items`.
      rw [hfroms_eq]
      have hfroms_rel : Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]))
          (evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]])
          (evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ selfRemapFroms lvl j i lvl postFroms) [[]]) := by
        rw [evalFroms_append, evalFroms_append, evalFroms_append, evalFroms_append]
        have hlj_all : Forall2 RowRel
            (evalFroms db S [.leftJoin is1 on] (evalFroms db S preFroms [[]]))
            (evalFroms db S [.leftJoin is2 on'] (evalFroms db S preFroms [[]])) := by
          simp only [evalFroms]
          apply Forall2.flatMap_same
          intro lv0 hlv0
          have hlen0 : lv0.length = basePos := by
            obtain ⟨a, ha, ext, rfl, hext⟩ := evalFroms_prefix_acc db S preFroms [[]] lv0 hlv0
            simp only [List.mem_singleton] at ha; subst ha; simp [basePos, hext]
          exact hlj_one lv0 hlen0
        have hpost_step : ∀ {xs ys : List (Level α)},
            Forall2 RowRel xs ys →
            Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]))
              (evalFroms db S postFroms xs)
              (evalFroms db S (selfRemapFroms lvl j i lvl postFroms) ys) := by
          intro xs ys hrel
          rw [evalFroms_flatMap, evalFroms_flatMap]
          induction hrel with
          | nil => exact .nil
          | cons h1 _ ih =>
            simp only [List.flatMap_cons]
            apply Forall2.append _ ih
            obtain ⟨pre, er, post0, rfl, rfl, hpre_len, hij, her⟩ := h1
            have hexts := selfRemapPost_eval_aux db lvl j i S pre er rfl hpre_len hij her postFroms post0
            have hmap1 : evalFroms db S postFroms [pre ++ [er] ++ post0] =
                ((evalFroms db S postFroms [pre ++ [er] ++ post0]).map fun r => r.drop (pre ++ [er] ++ post0).length).map
                  fun ext => pre ++ [er] ++ (post0 ++ ext) := by
              rw [List.map_map]
              have hid : ∀ r ∈ evalFroms db S postFroms [pre ++ [er] ++ post0],
                  pre ++ [er] ++ (post0 ++ r.drop (pre ++ [er] ++ post0).length) = r := by
                intro r hr
                obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S postFroms _ r hr
                simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
              exact ((List.map_congr_left hid).trans (List.map_id _)).symm
            have hmap2 : evalFroms db S (selfRemapFroms lvl j i lvl postFroms) [pre ++ post0] =
                ((evalFroms db S (selfRemapFroms lvl j i lvl postFroms) [pre ++ post0]).map fun r => r.drop (pre ++ post0).length).map
                  fun ext => pre ++ (post0 ++ ext) := by
              rw [List.map_map]
              have hid : ∀ r ∈ evalFroms db S (selfRemapFroms lvl j i lvl postFroms) [pre ++ post0],
                  pre ++ (post0 ++ r.drop (pre ++ post0).length) = r := by
                intro r hr
                obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_acc db S (selfRemapFroms lvl j i lvl postFroms) _ r hr
                simp only [List.mem_singleton] at ha; subst ha; simp [List.append_assoc]
              exact ((List.map_congr_left hid).trans (List.map_id _)).symm
            rw [hmap1, hmap2, hexts]
            exact Forall2.of_map fun ext _ => StackSelfRemap.append_at rfl hpre_len hij her
        exact hpost_step hlj_all
      have hkept_rel : Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]))
          ((evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
          ((evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ selfRemapFroms lvl j i lvl postFroms) [[]]).filter fun lv =>
            holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter)) :=
        hfroms_rel.filter (by
          intro lv1 lv2 hsr
          have hR : SelfRemapRel lvl j i (lvl + 1) (S ++ [lv1]) (S ++ [lv2]) :=
            ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
            evalValues_mapCols (selfRemap_spec db lvl j i) hR .nil filter (exprs_allCols_true _ _ filter)])
      have hout_eq : ∀ {g1 g2 : List (Level α × List (Level α))},
          Forall2 (fun p1 p2 =>
            StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
            Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2) g1 g2 →
          g2.map (fun g => evalItems db (S ++ [g.1]) g.2 (selfRemapOutItems lvl j i (lvl + 1) items)) =
          g1.map (fun g => evalItems db (S ++ [g.1]) g.2 items) := by
        intro g1 g2 hrel
        induction hrel with
        | nil => rfl
        | @cons p1 p2 _ _ h1 _ ih =>
          simp only [List.map_cons, ih]; congr 1
          have hRp : SelfRemapRel lvl j i (lvl + 1) (S ++ [p1.1]) (S ++ [p2.1]) :=
            ⟨by simp [lvl], by omega, fun h => by omega, fun _ => h1.1⟩
          have hfor : Forall2 (fun lv1 lv2 =>
              SelfRemapRel lvl j i (lvl + 1) ((S ++ [p1.1]).dropLast ++ [lv1]) ((S ++ [p2.1]).dropLast ++ [lv2])) p1.2 p2.2 := by
            have hconv : ∀ {xs ys : List (Level α)},
                Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) xs ys →
                Forall2 (fun lv1 lv2 => SelfRemapRel lvl j i (lvl + 1) ((S ++ [p1.1]).dropLast ++ [lv1]) ((S ++ [p2.1]).dropLast ++ [lv2])) xs ys := by
              intro xs ys h; induction h with
              | nil => exact .nil
              | cons ha _ iha =>
                refine .cons ?_ iha; simp only [List.dropLast_concat]
                exact ⟨by simp [lvl], by omega, fun h => by omega, fun _ => ha⟩
            exact hconv h1.2
          exact evalItems_mapCols (selfRemap_spec db lvl j i) hRp hfor items (items_allCols_true _ _ items)
      have hheadD_for : ∀ {l1 l2 : List (Level α)},
          Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
          StackSelfRemap lvl j i (S ++ [l1.headD []]) (S ++ [l2.headD []]) := by
        intro l1 l2 hrel; cases hrel with
        | nil => exact StackSelfRemap.append_nil rfl
        | cons h1 _ => exact h1
      cases gb with
      | none =>
        have hmk_none : ∀ {l1 l2 : List (Level α)},
            Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
            Forall2 (fun p1 p2 =>
              StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              (l1.map fun lv => (lv, [lv])) (l2.map fun lv => (lv, [lv])) := by
          intro l1 l2 h; induction h with
          | nil => exact .nil
          | cons h1 _ ih => exact .cons ⟨h1, .cons h1 .nil⟩ ih
        have hpre := hout_eq (hmk_none hkept_rel)
        unfold evalSelect; simp only [optExprsMapCols]; rw [hpre]
      | some ks =>
        cases ks with
        | nil =>
          have hgs : Forall2 (fun p1 p2 =>
              StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              [(((evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
                (evalFroms db S (preFroms ++ [.leftJoin is1 on] ++ postFroms) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
              [(((evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ selfRemapFroms lvl j i lvl postFroms) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter)).headD [],
                (evalFroms db S (preFroms ++ [.leftJoin is2 on'] ++ selfRemapFroms lvl j i lvl postFroms) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (selfRemapExprs lvl j i (lvl + 1) filter))] :=
            .cons ⟨hheadD_for hkept_rel, hkept_rel⟩ .nil
          have hpre := hout_eq hgs
          unfold evalSelect; simp only [optExprsMapCols, exprsMapCols]; rw [hpre]
        | cons k rest =>
          have hkey_eq : ∀ lv1 lv2,
              StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]) →
              evalKeys db (S ++ [lv2]) (selfRemapExpr lvl j i (lvl + 1) k :: selfRemapExprs lvl j i (lvl + 1) rest) =
              evalKeys db (S ++ [lv1]) (k :: rest) := by
            intro lv1 lv2 hsr
            have hRk : SelfRemapRel lvl j i (lvl + 1) (S ++ [lv1]) (S ++ [lv2]) :=
              ⟨by simp [lvl], by omega, fun h => by omega, fun _ => hsr⟩
            change evalKeys db (S ++ [lv2]) (selfRemapExprs lvl j i (lvl + 1) (k :: rest)) =
              evalKeys db (S ++ [lv1]) (k :: rest)
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues,
              evalValues_mapCols (selfRemap_spec db lvl j i) hRk .nil (k :: rest) (exprs_allCols_true _ _ (k :: rest))]
          have hgb_for := hkept_rel.groupBy_eq (fun a b hab => (hkey_eq a b hab).symm)
          have hmk_some : ∀ {g1 g2 : List (List (Level α))},
              Forall2 (Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2]))) g1 g2 →
              Forall2 (fun p1 p2 =>
                StackSelfRemap lvl j i (S ++ [p1.1]) (S ++ [p2.1]) ∧
                Forall2 (fun lv1 lv2 => StackSelfRemap lvl j i (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
                (g1.map fun g => (g.headD [], g)) (g2.map fun g => (g.headD [], g)) := by
            intro g1 g2 h; induction h with
            | nil => exact .nil
            | cons h1 _ ih => exact .cons ⟨hheadD_for h1, h1⟩ ih
          have hpre := hout_eq (hmk_some hgb_for)
          unfold evalSelect; simp only [optExprsMapCols, exprsMapCols]; rw [hpre]

theorem leftJoinSelfJoinElimLoop_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) :
    ∀ (n : Nat) (S : Stack α) (q : Select),
      evalSelect db S (leftJoinSelfJoinElimLoop m S.length n q) = evalSelect db S q
  | 0, _, _ => rfl
  | n + 1, S, q => by
    unfold leftJoinSelfJoinElimLoop
    cases h : leftJoinSelfJoinElimStep m S.length q with
    | none => rfl
    | some q' =>
      rw [leftJoinSelfJoinElimLoop_sound hv n S q', leftJoinSelfJoinElimStep_sound hv h]

/-- **`leftJoinSelfJoinElim_sound`**: PK self-join elimination inside `LEFT OUTER JOIN`
blocks preserves `evalQuery db` row-for-row on every valid database. -/
theorem leftJoinSelfJoinElim_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (leftJoinSelfJoinElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact leftJoinSelfJoinElimLoop_sound hv (fromsWidth froms) S _
    | unionAll _ _ _ => rfl) [] q

end LeftJoinSelfJoinSoundness

end CypherLean.Sql

