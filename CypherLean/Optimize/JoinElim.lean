import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Proof.WellFormed
import CypherLean.Proof.Output

/-!
# Verified PK-FK Join Elimination

When a `SELECT` at scope level `lvl` joins a relationship table `em.table` at FROM
position `i` with one of its endpoint node tables `nm.table` at a later FROM
position `j > i` on the full foreign-key / primary-key equality, and no non-key
column of `(lvl, j)` is read anywhere in the query:

- By `RefIntegrity m db`, every row in `em.table` has a matching row in `nm.table`
  with identical key values.
- By `ValidDb m db` and unique node labels, that matching row is unique.

Hence the inner join to `nm.table` produces exactly one row per left-hand row,
preserving exact row order and multiplicities. We eliminate `.item (.table nm.table)`
at position `j`, rewrite every `col lvl j pk` to `col lvl i fk`, and shift every
`col lvl p c` with `p > j` to `p - 1`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Checking that position `(lvl, j)` is only read via `pkCols` and remapping to `(lvl, i)` -/

abbrev onlyKeyPred (lvl j : Nat) (pkCols : List String) (l p : Nat) (c : String) : Bool :=
  !(l == lvl && p == j) || pkCols.contains c

def lookupFk (pairs : List (String × String)) (c : String) : String :=
  match pairs.find? (fun p => p.1 == c) with
  | some (_, fk) => fk
  | none => c

abbrev remapCol (lvl j i : Nat) (pairs : List (String × String)) (l p : Nat) (c : String) : Expr :=
  if l == lvl then
    if p == j then .col l i (lookupFk pairs c)
    else if p > j then .col l (p - 1) c
    else .col l p c
  else .col l p c

abbrev onlyKeyExpr (lvl j d : Nat) (pkCols : List String) (e : Expr) : Bool :=
  e.allCols (some lvl) (onlyKeyPred lvl j pkCols) d
abbrev onlyKeyExprs (lvl j d : Nat) (pkCols : List String) (es : List Expr) : Bool :=
  exprsAllCols (some lvl) (onlyKeyPred lvl j pkCols) d es
abbrev onlyKeyOutItems (lvl j d : Nat) (pkCols : List String) (its : List (Expr × String)) : Bool :=
  itemsAllCols (some lvl) (onlyKeyPred lvl j pkCols) d its
abbrev onlyKeyItems (lvl j d : Nat) (pkCols : List String) (its : List Item) : Bool :=
  itemListAllCols (some lvl) (onlyKeyPred lvl j pkCols) d its
abbrev onlyKeyFroms (lvl j d : Nat) (pkCols : List String) (fs : List From) : Bool :=
  fromsAllCols (some lvl) (onlyKeyPred lvl j pkCols) d fs
abbrev onlyKeyOptExprs (lvl j d : Nat) (pkCols : List String) (opt : Option (List Expr)) : Bool :=
  optExprsAllCols (some lvl) (onlyKeyPred lvl j pkCols) d opt

abbrev remapExpr (lvl j i d : Nat) (pairs : List (String × String)) (e : Expr) : Expr :=
  e.mapCols (some lvl) (remapCol lvl j i pairs) d
abbrev remapExprs (lvl j i d : Nat) (pairs : List (String × String)) (es : List Expr) : List Expr :=
  exprsMapCols (some lvl) (remapCol lvl j i pairs) d es
abbrev remapOutItems (lvl j i d : Nat) (pairs : List (String × String)) (its : List (Expr × String)) : List (Expr × String) :=
  itemsMapCols (some lvl) (remapCol lvl j i pairs) d its
abbrev remapItems (lvl j i d : Nat) (pairs : List (String × String)) (its : List Item) : List Item :=
  itemListMapCols (some lvl) (remapCol lvl j i pairs) d its
abbrev remapFroms (lvl j i d : Nat) (pairs : List (String × String)) (fs : List From) : List From :=
  fromsMapCols (some lvl) (remapCol lvl j i pairs) d fs
abbrev remapOptExprs (lvl j i d : Nat) (pairs : List (String × String)) (opt : Option (List Expr)) : Option (List Expr) :=
  optExprsMapCols (some lvl) (remapCol lvl j i pairs) d opt

/-! ## Stack relation and mutual soundness of `remap` -/

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Two stacks `S1` (original, with row `nr` at `(lvl, j)`) and `S2` (remapped, with `nr`
removed) agree whenever:
- `S1.length = S2.length`,
- `S1` and `S2` agree at every level `l ≠ lvl`, and
- at level `lvl` (when present), `lv1 = pre ++ [nr] ++ post` and `lv2 = pre ++ post`
  with `pre.length = j`, `i < j`, and `nr pk = pre[i] fk` for every `(pk, fk) ∈ pairs`. -/
def StackRemap (lvl j i : Nat) (pairs : List (String × String)) (S1 S2 : Stack α) : Prop :=
  S1.length = S2.length ∧
  (∀ l, l ≠ lvl → S1[l]? = S2[l]?) ∧
  (∀ lv1, S1[lvl]? = some lv1 →
    ∃ lv2, S2[lvl]? = some lv2 ∧
      ((lv1 = [] ∧ lv2 = []) ∨
       ∃ pre nr post er,
         lv1 = pre ++ [nr] ++ post ∧ lv2 = pre ++ post ∧
         pre.length = j ∧ i < j ∧ pre[i]? = some er ∧
         ∀ pk fk, (pk, fk) ∈ pairs → nr pk = er fk))

private theorem StackRemap.push {lvl j i : Nat} {pairs : List (String × String)}
    {S1 S2 : Stack α} (hs : StackRemap lvl j i pairs S1 S2) (hgt : lvl < S1.length)
    (lv : Level α) :
    StackRemap lvl j i pairs (S1 ++ [lv]) (S2 ++ [lv]) := by
  obtain ⟨hlen, hne, hlvl⟩ := hs
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro l hl
    by_cases hlt : l < S1.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]
      exact hne l hl
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
  · intro lv1 h1
    rw [List.getElem?_append_left hgt] at h1
    obtain ⟨lv2, h2, hcase⟩ := hlvl lv1 h1
    refine ⟨lv2, ?_, hcase⟩
    rw [List.getElem?_append_left (by omega)]
    exact h2

private theorem StackRemap.append_at {lvl j i : Nat} {pairs : List (String × String)}
    {S : Stack α} (hlvl : S.length = lvl) {pre post : Level α} {nr er : Row α}
    (hp : pre.length = j) (hij : i < j) (her : pre[i]? = some er)
    (hkv : ∀ pk fk, (pk, fk) ∈ pairs → nr pk = er fk) :
    StackRemap lvl j i pairs (S ++ [pre ++ [nr] ++ post]) (S ++ [pre ++ post]) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro l hl
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have hge : 1 ≤ l - S.length := by omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · intro lv1 h1
    rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega] at h1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    refine ⟨pre ++ post, ?_, Or.inr ⟨pre, nr, post, er, rfl, rfl, hp, hij, her, hkv⟩⟩
    rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega]
    simp

private theorem StackRemap.append_nil {lvl j i : Nat} {pairs : List (String × String)}
    {S : Stack α} (hlvl : S.length = lvl) :
    StackRemap lvl j i pairs (S ++ [[]]) (S ++ [[]]) := by
  refine ⟨by simp, fun l _ => rfl, fun lv1 h1 => ?_⟩
  rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega] at h1
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
  subst h1
  refine ⟨[], ?_, Or.inl ⟨rfl, rfl⟩⟩
  rw [List.getElem?_append_right (by omega), show lvl - S.length = 0 by omega]; simp

private theorem StackRemap.extend_top {lvl j i : Nat} {pairs : List (String × String)}
    {S1 S2 : Stack α} {lv1 lv2 : Level α}
    (hs : StackRemap lvl j i pairs (S1 ++ [lv1]) (S2 ++ [lv2])) (ext : Level α)
    (hne_nil : S1.length = lvl → lv1 ≠ []) :
    StackRemap lvl j i pairs (S1 ++ [lv1 ++ ext]) (S2 ++ [lv2 ++ ext]) := by
  obtain ⟨hlen, hne, hlvl⟩ := hs
  have hS : S1.length = S2.length := by simp at hlen; omega
  by_cases hcur : S1.length = lvl
  · have hget1 : (S1 ++ [lv1])[lvl]? = some lv1 := by
      rw [List.getElem?_append_right (by omega), show lvl - S1.length = 0 by omega]; simp
    obtain ⟨lv2', hget2, hcase⟩ := hlvl lv1 hget1
    have hget2' : (S2 ++ [lv2])[lvl]? = some lv2 := by
      rw [List.getElem?_append_right (by omega), show lvl - S2.length = 0 by omega]; simp
    rw [hget2'] at hget2; cases hget2
    rcases hcase with ⟨rfl, rfl⟩ | ⟨pre, nr, post, er, hlv1, hlv2', hp, hij, her, hkv⟩
    · exact absurd rfl (hne_nil hcur)
    refine ⟨by simp [hS], ?_, ?_⟩
    · intro l hl
      by_cases hlt : l < S1.length
      · have := hne l hl
        rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)] at this ⊢
        exact this
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · intro lv1' h1'
      rw [List.getElem?_append_right (by omega), show lvl - S1.length = 0 by omega] at h1'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1'
      subst h1'
      refine ⟨lv2 ++ ext, ?_, Or.inr ⟨pre, nr, post ++ ext, er, ?_, ?_, hp, hij, her, hkv⟩⟩
      · rw [List.getElem?_append_right (by omega), show lvl - S2.length = 0 by omega]; simp
      · simp [hlv1, List.append_assoc]
      · simp [hlv2', List.append_assoc]
  · have htop : lv1 = lv2 := by
      have := hne S1.length hcur
      rw [List.getElem?_append_right (Nat.le_refl _),
          List.getElem?_append_right (by omega), hS] at this
      simp at this
      exact this
    subst htop
    refine ⟨by simp [hS], ?_, ?_⟩
    · intro l hl
      by_cases hlt : l < S1.length
      · have := hne l hl
        rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)] at this ⊢
        exact this
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hS]
    · intro lv1' h1'
      by_cases hlt : lvl < S1.length
      · rw [List.getElem?_append_left hlt] at h1'
        have h1orig : (S1 ++ [lv1])[lvl]? = some lv1' := by
          rw [List.getElem?_append_left hlt]; exact h1'
        obtain ⟨lv2', h2, hcase⟩ := hlvl lv1' h1orig
        rw [List.getElem?_append_left (by omega)] at h2
        refine ⟨lv2', ?_, hcase⟩
        rw [List.getElem?_append_left (by omega)]; exact h2
      · rw [List.getElem?_append_right (by omega)] at h1'
        rw [List.getElem?_eq_none (by simp; omega)] at h1'
        cases h1'

private theorem lookupFk_mem : ∀ {pairs : List (String × String)} {c : String},
    (pairs.map Prod.fst).contains c = true →
    (c, lookupFk pairs c) ∈ pairs
  | [], _, hc => by simp at hc
  | (k, fk) :: rest, c, hc => by
    unfold lookupFk
    by_cases hk : k = c
    · subst hk; simp
    · have hkc' : (k == c) = false := by simp [beq_iff_eq, hk]
      have hkc : (c == k) = false := by simp [beq_iff_eq, Ne.symm hk]
      simp only [List.find?_cons, hkc']
      simp only [List.map_cons, List.contains_cons, hkc, Bool.false_or] at hc
      exact List.mem_cons_of_mem _ (lookupFk_mem hc)

private theorem lookupCol_remap (db : Tables α) {lvl j i : Nat} {pairs : List (String × String)}
    {S1 S2 : Stack α} (hs : StackRemap lvl j i pairs S1 S2) (grp : List (Level α))
    (l p : Nat) (c : String)
    (hok : onlyKeyPred lvl j (pairs.map Prod.fst) l p c = true) :
    evalExpr db S2 grp (remapCol lvl j i pairs l p c) = lookupCol S1 l p c := by
  obtain ⟨hlen, hne, hlvl⟩ := hs
  by_cases hl : l = lvl
  · subst hl
    simp only [remapCol, beq_self_eq_true, ↓reduceIte]
    cases h1 : S1[l]? with
    | none =>
      have h2 : S2[l]? = none := by
        have : S1.length ≤ l := List.getElem?_eq_none_iff.mp h1
        exact List.getElem?_eq_none (by omega)
      by_cases hpj : p = j
      · simp [hpj, evalExpr, lookupCol, h1, h2]
      · by_cases hgt : p > j <;> simp [hpj, hgt, evalExpr, lookupCol, h1, h2]
    | some lv1 =>
      obtain ⟨lv2, h2, hcase⟩ := hlvl lv1 h1
      rcases hcase with ⟨rfl, rfl⟩ | ⟨pre, nr, post, er, hlv1, hlv2, hp, hij, her, hkv⟩
      · by_cases hpj : p = j
        · simp [hpj, evalExpr, lookupCol, h1, h2]
        · by_cases hgt : p > j <;> simp [hpj, hgt, evalExpr, lookupCol, h1, h2]
      subst hlv1; subst hlv2
      by_cases hpj : p = j
      · subst hpj
        simp only [onlyKeyPred, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at hok
        simp only [beq_self_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h2]
        have hpair := lookupFk_mem hok
        have hget2 : (pre ++ post)[i]? = some er := by
          rw [List.getElem?_append_left (by omega)]; exact her
        have hget1 : (pre ++ [nr] ++ post)[p]? = some nr := by
          rw [List.append_assoc, List.getElem?_append_right (by omega), show p - pre.length = 0 by omega]
          simp
        rw [hget2, hget1]
        exact (hkv c (lookupFk pairs c) hpair).symm
      · simp only [beq_iff_eq, hpj, ↓reduceIte]
        by_cases hgt : p > j
        · simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2]
          have hget2 : (pre ++ post)[p - 1]? = post[p - 1 - j]? := by
            rw [List.getElem?_append_right (by omega), hp]
          have hget1 : (pre ++ [nr] ++ post)[p]? = post[p - 1 - j]? := by
            rw [List.append_assoc, List.getElem?_append_right (by omega)]
            have : p - pre.length = (p - 1 - j) + 1 := by omega
            rw [this]; rfl
          rw [hget2, hget1]
        · simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2]
          have hlt : p < pre.length := by omega
          rw [List.getElem?_append_left hlt, List.append_assoc, List.getElem?_append_left hlt]
  · simp only [remapCol, beq_iff_eq, hl, ↓reduceIte, evalExpr, lookupCol, hne l hl]

private theorem drop_append_eq {β : Type} (xs ys : List β) :
    (xs ++ ys).drop xs.length = ys := by
  simp

private theorem crossItems_append {db : Tables α} {S : Stack α} :
    ∀ (its : List Item) (lv : Level α),
      ∀ r ∈ crossItems db S its [lv], ∃ ext, r = lv ++ ext
  | [], lv, r, hr => by
    simp only [crossItems, List.mem_singleton] at hr
    exact ⟨[], by simp [hr]⟩
  | it :: rest, lv, r, hr => by
    simp only [crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hr
    have hgo : ∀ (acc : List (Level α)),
        (∀ a ∈ acc, ∃ ext, a = lv ++ ext) →
        ∀ r ∈ crossItems db S rest acc, ∃ ext, r = lv ++ ext := by
      clear hr
      induction rest with
      | nil => intro acc hacc r hr; exact hacc r hr
      | cons i2 rest2 ih =>
        intro acc hacc r hr
        apply ih _ _ r hr
        intro a ha
        simp only [List.mem_flatMap, List.mem_map] at ha
        obtain ⟨b, hb, row, _, rfl⟩ := ha
        obtain ⟨ext, rfl⟩ := hacc b hb
        exact ⟨ext ++ [row], by simp [List.append_assoc]⟩
    apply hgo _ _ r hr
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨row, _, rfl⟩ := ha
    exact ⟨[row], rfl⟩

/-! ## Evaluation preservation under `remap` via `MapColsSpec` -/

private def RemapRel (lvl j i : Nat) (pairs : List (String × String))
    (d : Nat) (S1 S2 : Stack α) : Prop :=
  S1.length = d ∧ lvl ≤ d ∧
  (d = lvl → S1 = S2) ∧
  (lvl < d → StackRemap lvl j i pairs S1 S2)

private theorem remap_spec (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    MapColsSpec db (some lvl) (onlyKeyPred lvl j (pairs.map Prod.fst))
      (remapCol lvl j i pairs) (RemapRel lvl j i pairs) where
  push d S1 S2 lv hR hns := by
    obtain ⟨hlen, hle, _, hlt⟩ := hR
    have hne : d ≠ lvl := by intro h; subst h; simp at hns
    have hgt : lvl < d := by omega
    dsimp only [nextDepth]
    exact ⟨by simp [hlen], by omega, fun h => by omega,
      fun _ => (hlt hgt).push (by omega) lv⟩
  onStop d S1 S2 hR hst := by
    have hd : d = lvl := ((by simpa using hst : lvl = d)).symm
    exact hR.2.2.1 hd
  onCol d S1 S2 _ grp2 l p c hR _ hok := by
    obtain ⟨hlen, hle, heq, hlt⟩ := hR
    have hs : StackRemap lvl j i pairs S1 S2 := by
      by_cases hd : d = lvl
      · subst hd
        have hS2 : S1 = S2 := heq rfl
        subst hS2
        exact ⟨rfl, fun _ _ => rfl, fun lv1 h1 => by rw [List.getElem?_eq_none (by omega)] at h1; cases h1⟩
      · exact hlt (by omega)
    exact lookupCol_remap db hs grp2 l p c hok

private theorem remapItems_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (its : List Item) (S : Stack α) (lv1 lv2 : Level α),
      S.length = lvl → lv1 ≠ [] →
      StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]) →
      onlyKeyItems lvl j lvl (pairs.map Prod.fst) its = true →
      (crossItems db S (remapItems lvl j i lvl pairs its) [lv2]).map (fun r => r.drop lv2.length) =
        (crossItems db S its [lv1]).map (fun r => r.drop lv1.length)
  | [], _, _, _, _, _, _, _ => by simp [itemListMapCols, crossItems]
  | it :: rest, S, lv1, lv2, hlen, hne_nil, hs, hok => by
    simp only [itemListAllCols, Bool.and_eq_true] at hok
    simp only [itemListMapCols, crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hR : RemapRel lvl j i pairs lvl S S :=
      ⟨hlen, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
    have hSlv : RemapRel lvl j i pairs (lvl + 1) (S ++ [lv1]) (S ++ [lv2]) :=
      ⟨by simp [hlen], by omega, fun h => by omega, fun _ => hs⟩
    have hit := evalItem_mapCols (remap_spec db lvl j i pairs) hR hSlv it hok.1
    rw [hit, crossItems_flatMap db S (remapItems lvl j i lvl pairs rest),
        crossItems_flatMap db S rest, List.map_flatMap, List.map_flatMap, List.flatMap_map, List.flatMap_map]
    congr 1; funext row
    have hs' := hs.extend_top [row] (fun _ => hne_nil)
    have ih := remapItems_eval db lvl j i pairs rest S (lv1 ++ [row]) (lv2 ++ [row])
      hlen (by simp) hs' hok.2
    have hdrop1 : ∀ r ∈ crossItems db S rest [lv1 ++ [row]],
        r.drop lv1.length = row :: r.drop (lv1 ++ [row]).length := fun r hr => by
      obtain ⟨ext, rfl⟩ := crossItems_append rest (lv1 ++ [row]) r hr; simp [List.append_assoc]
    have hdrop2 : ∀ r ∈ crossItems db S (remapItems lvl j i lvl pairs rest) [lv2 ++ [row]],
        r.drop lv2.length = row :: r.drop (lv2 ++ [row]).length := fun r hr => by
      obtain ⟨ext, rfl⟩ := crossItems_append (remapItems lvl j i lvl pairs rest) (lv2 ++ [row]) r hr
      simp [List.append_assoc]
    rw [List.map_congr_left hdrop2, List.map_congr_left hdrop1]
    simpa [List.map_map] using congrArg (List.map (row :: ·)) ih

end

/-! ## Key-equality detection and PK-FK uniqueness -/

def isKeyEqExpr (lvl i j : Nat) (pk fk : String) : Expr → Bool
  | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) =>
    (l1 == lvl && p1 == i && c1 == fk && l2 == lvl && p2 == j && c2 == pk) ||
    (l1 == lvl && p1 == j && c1 == pk && l2 == lvl && p2 == i && c2 == fk)
  | _ => false

def hasAllKeyEqs (lvl i j : Nat) (filter : List Expr) (pairs : List (String × String)) : Bool :=
  pairs.all fun p => filter.any (isKeyEqExpr lvl i j p.1 p.2)

def findFkEdge (m : Mapping) (edgeTbl nodeTbl : String) : Option (List (String × String)) :=
  if !decide (m.nodes.map (·.label)).Nodup then none
  else
    m.nodes.findSome? fun nm =>
      if nm.table == nodeTbl && !nm.key.isEmpty then
        m.edges.findSome? fun em =>
          if em.table == edgeTbl then
            if nm.label == em.sourceLabel && nm.key.length == em.sourceKey.length then
              some (nm.key.zip em.sourceKey)
            else if nm.label == em.targetLabel && nm.key.length == em.targetKey.length then
              some (nm.key.zip em.targetKey)
            else none
          else none
      else none

def tablePositions : Nat → List From → List (Nat × String)
  | _, [] => []
  | pos, .item (.table t) :: rest => (pos, t) :: tablePositions (pos + 1) rest
  | pos, f :: rest => tablePositions (pos + f.width) rest

def fromsWidth : List From → Nat
  | [] => 0
  | f :: rest => f.width + fromsWidth rest

/-- Find an eliminable `.item (.table nodeTbl)` at position `j = fromsWidth pre`
with an earlier `.item (.table edgeTbl)` at position `i < j`. -/
def findElimSplit (m : Mapping) (lvl : Nat)
    (items : List (Expr × String)) (filter : List Expr) (gb : Option (List Expr)) :
    List From → List From → Option (Nat × List (String × String) × List From × List From)
  | _, [] => none
  | pre, .item (.table nodeTbl) :: post =>
    let j := fromsWidth pre
    let hit := (tablePositions 0 pre).findSome? fun (i, edgeTbl) =>
      match findFkEdge m edgeTbl nodeTbl with
      | some pairs =>
        let pks := pairs.map Prod.fst
        if hasAllKeyEqs lvl i j filter pairs &&
           onlyKeyOutItems lvl j (lvl + 1) pks items &&
           onlyKeyFroms lvl j lvl pks post &&
           onlyKeyExprs lvl j (lvl + 1) pks filter &&
           onlyKeyOptExprs lvl j (lvl + 1) pks gb then
          some (i, pairs, pre, post)
        else none
      | none => none
    match hit with
    | some res => some res
    | none => findElimSplit m lvl items filter gb (pre ++ [.item (.table nodeTbl)]) post
  | pre, f :: post => findElimSplit m lvl items filter gb (pre ++ [f]) post

/-- Eliminate one PK-FK join at level `lvl`, returning `none` if none applies. -/
def elimSelectStep (m : Mapping) (lvl : Nat) : Select → Option Select
  | .mk dis items froms filter gb ob off lim =>
    match findElimSplit m lvl items filter gb [] froms with
    | some (i, pairs, pre, post) =>
      let j := fromsWidth pre
      some (.mk dis
        (remapOutItems lvl j i (lvl + 1) pairs items)
        (pre ++ remapFroms lvl j i lvl pairs post)
        (remapExprs lvl j i (lvl + 1) pairs filter)
        (remapOptExprs lvl j i (lvl + 1) pairs gb)
        ob off lim)
    | none => none
  | .unionAll .. => none

def elimSelectLoop (m : Mapping) (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match elimSelectStep m lvl q with
    | some q' => elimSelectLoop m lvl n q'
    | none => q

/-! ## Recursive descent into subqueries -/

def joinElimOnSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => elimSelectLoop m lvl froms.length q
  | q => q

/-- Certified PK-FK join elimination on a full SQL query. -/
def joinElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (joinElimOnSelect m) 0

/-! ## Output names are preserved -/

private theorem elimSelectStep_outputNames (m : Mapping) (lvl : Nat) :
    ∀ {q q' : Select}, elimSelectStep m lvl q = some q' → q'.outputNames = q.outputNames
  | .mk dis items froms filter gb ob off lim, q', h => by
    simp only [elimSelectStep] at h
    cases hsplit : findElimSplit m lvl items filter gb [] froms with
    | none => simp [hsplit] at h
    | some res =>
      rcases res with ⟨i, pairs, pre, post⟩
      simp only [hsplit, Option.some.injEq] at h
      rw [← h]
      simp [Select.outputNames, itemsMapCols_names]
  | .unionAll .., _, h => by simp [elimSelectStep] at h

private theorem elimSelectLoop_outputNames (m : Mapping) (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (elimSelectLoop m lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold elimSelectLoop
    cases h : elimSelectStep m lvl q with
    | none => rfl
    | some q' =>
      rw [elimSelectLoop_outputNames m lvl n q', elimSelectStep_outputNames m lvl h]

theorem joinElim_outputNames (m : Mapping) (q : Query) :
    (joinElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact elimSelectLoop_outputNames m lvl froms.length _
    | unionAll _ _ _ => rfl) 0 q

/-! ## Soundness of PK-FK join elimination -/

section
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalFroms_prefix_ext (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      ∀ r ∈ evalFroms db S fs acc, ∃ a ∈ acc, ∃ ext, r = a ++ ext ∧ ext.length = fromsWidth fs
  | [], acc, r, hr => by
    exact ⟨r, hr, [], by simp [fromsWidth]⟩
  | .item i :: rest, acc, r, hr => by
    simp only [evalFroms] at hr
    obtain ⟨b, hb, ext, rfl, hlen⟩ := evalFroms_prefix_ext db S rest _ r hr
    simp only [List.mem_flatMap, List.mem_map] at hb
    obtain ⟨a, ha, row, _, rfl⟩ := hb
    exact ⟨a, ha, row :: ext, by simp [List.append_assoc], by simp [fromsWidth, From.width, hlen]; omega⟩
  | .leftJoin is on :: rest, acc, r, hr => by
    simp only [evalFroms] at hr
    obtain ⟨b, hb, ext, rfl, hlen⟩ := evalFroms_prefix_ext db S rest _ r hr
    simp only [List.mem_flatMap] at hb
    obtain ⟨a, ha, hb'⟩ := hb
    by_cases hemp : ((crossItems db S is [a]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty
    · simp only [hemp, ↓reduceIte, List.mem_singleton] at hb'
      subst hb'
      exact ⟨a, ha, (is.map fun _ => nullRow) ++ ext, by simp [List.append_assoc],
        by simp [fromsWidth, From.width, hlen]⟩
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hb'
      obtain ⟨ext1, hb1⟩ := crossItems_append is a b hb'.1
      have hex1 : ext1.length = is.length := by
        have hlen_ci : ∀ (l : List Item) (x : Level α),
            ∀ y ∈ crossItems db S l [x], y.length = x.length + l.length := by
          intro l
          induction l with
          | nil => intro x y hy; simp [crossItems] at hy; simp [hy]
          | cons i0 l0 ih =>
            intro x y hy
            simp only [crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
            have hdist : ∀ (xs : List (Level α)),
                crossItems db S l0 xs = xs.flatMap (fun z => crossItems db S l0 [z]) := by
              clear ih hy
              induction l0 with
              | nil => intro xs; simp [crossItems]
              | cons j0 r0 ihr =>
                intro xs; simp only [crossItems]; rw [ihr, List.flatMap_assoc]
                congr 1; funext z; rw [ihr]; simp [crossItems]
            rw [hdist, List.mem_flatMap] at hy
            obtain ⟨z, hz, hyz⟩ := hy
            simp only [List.mem_map] at hz
            obtain ⟨row, _, rfl⟩ := hz
            have := ih (x ++ [row]) y hyz
            simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at this ⊢
            omega
        have h1 := hlen_ci is a b hb'.1
        rw [hb1, List.length_append] at h1
        exact Nat.add_left_cancel h1
      exact ⟨a, ha, ext1 ++ ext, by simp [hb1, List.append_assoc],
        by simp [fromsWidth, From.width, hlen, hex1]⟩

private theorem evalFroms_tablePositions (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (pos : Nat) (acc : List (Level α)),
      (∀ a ∈ acc, a.length = pos) →
      ∀ i t, (i, t) ∈ tablePositions pos fs →
      i < pos + fromsWidth fs ∧
      ∀ lv ∈ evalFroms db S fs acc, ∃ r ∈ db t, lv[i]? = some r
  | [], _, _, _, _, _, h => by simp [tablePositions] at h
  | .item (.table t0) :: rest, pos, acc, hacc, i, t, hmem => by
    simp only [tablePositions, List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · refine ⟨by simp [fromsWidth, From.width]; omega, fun lv hlv => ?_⟩
      simp only [evalFroms] at hlv
      obtain ⟨b, hb, ext, rfl, _⟩ := evalFroms_prefix_ext db S rest _ lv hlv
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨a, ha, row, hrow, rfl⟩ := hb
      have hal : a.length = pos := hacc a ha
      refine ⟨row, hrow, ?_⟩
      rw [List.append_assoc, List.getElem?_append_right (by omega), show pos - a.length = 0 by omega]
      simp
    · have hacc' : ∀ b ∈ acc.flatMap (fun lv => (evalItem db S lv (.table t0)).map (fun row => lv ++ [row])),
          b.length = pos + 1 := by
        intro b hb
        simp only [List.mem_flatMap, List.mem_map] at hb
        obtain ⟨a, ha, row, _, rfl⟩ := hb
        simp [hacc a ha]
      have ⟨hlt, hget⟩ := evalFroms_tablePositions db S rest (pos + 1) _ hacc' i t hmem
      refine ⟨by simp [fromsWidth, From.width]; omega, ?_⟩
      simpa [evalFroms] using hget
  | .item (.derived q) :: rest, pos, acc, hacc, i, t, hmem => by
    simp only [tablePositions, From.width] at hmem
    have hacc' : ∀ b ∈ acc.flatMap (fun lv => (evalItem db S lv (.derived q)).map (fun row => lv ++ [row])),
        b.length = pos + 1 := by
      intro b hb
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨a, ha, row, _, rfl⟩ := hb; simp [hacc a ha]
    have ⟨hlt, hget⟩ := evalFroms_tablePositions db S rest (pos + 1) _ hacc' i t hmem
    exact ⟨by simp [fromsWidth, From.width]; omega, by simpa [evalFroms] using hget⟩
  | .item (.lateral q) :: rest, pos, acc, hacc, i, t, hmem => by
    simp only [tablePositions, From.width] at hmem
    have hacc' : ∀ b ∈ acc.flatMap (fun lv => (evalItem db S lv (.lateral q)).map (fun row => lv ++ [row])),
        b.length = pos + 1 := by
      intro b hb
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨a, ha, row, _, rfl⟩ := hb; simp [hacc a ha]
    have ⟨hlt, hget⟩ := evalFroms_tablePositions db S rest (pos + 1) _ hacc' i t hmem
    exact ⟨by simp [fromsWidth, From.width]; omega, by simpa [evalFroms] using hget⟩
  | .item (.unnest e) :: rest, pos, acc, hacc, i, t, hmem => by
    simp only [tablePositions, From.width] at hmem
    have hacc' : ∀ b ∈ acc.flatMap (fun lv => (evalItem db S lv (.unnest e)).map (fun row => lv ++ [row])),
        b.length = pos + 1 := by
      intro b hb
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨a, ha, row, _, rfl⟩ := hb; simp [hacc a ha]
    have ⟨hlt, hget⟩ := evalFroms_tablePositions db S rest (pos + 1) _ hacc' i t hmem
    exact ⟨by simp [fromsWidth, From.width]; omega, by simpa [evalFroms] using hget⟩
  | .item (.recTrail a b c d e f g h k l m n) :: rest, pos, acc, hacc, i, t, hmem => by
    simp only [tablePositions, From.width] at hmem
    have hacc' : ∀ b0 ∈ acc.flatMap (fun lv => (evalItem db S lv (.recTrail a b c d e f g h k l m n)).map (fun row => lv ++ [row])),
        b0.length = pos + 1 := by
      intro b0 hb
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨a0, ha, row, _, rfl⟩ := hb; simp [hacc a0 ha]
    have ⟨hlt, hget⟩ := evalFroms_tablePositions db S rest (pos + 1) _ hacc' i t hmem
    exact ⟨by simp [fromsWidth, From.width]; omega, by simpa [evalFroms] using hget⟩
  | .item (.magicRecTrail a b c d e f g h k l) :: rest, pos, acc, hacc, i, t, hmem => by
    simp only [tablePositions, From.width] at hmem
    have hacc' : ∀ b0 ∈ acc.flatMap (fun lv => (evalItem db S lv (.magicRecTrail a b c d e f g h k l)).map (fun row => lv ++ [row])),
        b0.length = pos + 1 := by
      intro b0 hb
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨a0, ha, row, _, rfl⟩ := hb; simp [hacc a0 ha]
    have ⟨hlt, hget⟩ := evalFroms_tablePositions db S rest (pos + 1) _ hacc' i t hmem
    exact ⟨by simp [fromsWidth, From.width]; omega, by simpa [evalFroms] using hget⟩
  | .leftJoin is on :: rest, pos, acc, hacc, i, t, hmem => by
    simp only [tablePositions, From.width] at hmem
    have hacc' : ∀ b ∈ evalFroms db S [.leftJoin is on] acc, b.length = pos + is.length := by
      intro b hb
      obtain ⟨a, ha, ext, rfl, hlen⟩ := evalFroms_prefix_ext db S [.leftJoin is on] acc b hb
      simp [hacc a ha, hlen, fromsWidth, From.width]
    have ⟨hlt, hget⟩ := evalFroms_tablePositions db S rest (pos + is.length) _ hacc' i t hmem
    exact ⟨by simp [fromsWidth, From.width]; omega, by simpa [evalFroms] using hget⟩

private theorem findFkEdge_spec {m : Mapping} {edgeTbl nodeTbl : String}
    {pairs : List (String × String)} (h : findFkEdge m edgeTbl nodeTbl = some pairs) :
    (m.nodes.map (·.label)).Nodup ∧
    ∃ nm ∈ m.nodes, ∃ em ∈ m.edges,
      nm.table = nodeTbl ∧ em.table = edgeTbl ∧ nm.key ≠ [] ∧
      ((nm.label = em.sourceLabel ∧ nm.key.length = em.sourceKey.length ∧ pairs = nm.key.zip em.sourceKey) ∨
       (nm.label = em.targetLabel ∧ nm.key.length = em.targetKey.length ∧ pairs = nm.key.zip em.targetKey)) := by
  unfold findFkEdge at h
  by_cases hnd : (m.nodes.map (·.label)).Nodup
  · simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [List.findSome?_eq_some_iff] at h
    obtain ⟨_, nm, _, hnm_eq, hnm, _⟩ := h
    have hnm_mem : nm ∈ m.nodes := by rw [hnm_eq]; simp
    split at hnm
    · rename_i htbl
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at htbl
      rw [List.findSome?_eq_some_iff] at hnm
      obtain ⟨_, em, _, hem_eq, hem, _⟩ := hnm
      have hem_mem : em ∈ m.edges := by rw [hem_eq]; simp
      split at hem
      · rename_i hetbl
        simp only [beq_iff_eq] at hetbl
        split at hem
        · rename_i hsrc
          simp only [Bool.and_eq_true, beq_iff_eq] at hsrc
          simp only [Option.some.injEq] at hem
          exact ⟨hnd, nm, hnm_mem, em, hem_mem, htbl.1, hetbl, htbl.2, Or.inl ⟨hsrc.1, hsrc.2, hem.symm⟩⟩
        · split at hem
          · rename_i htgt
            simp only [Bool.and_eq_true, beq_iff_eq] at htgt
            simp only [Option.some.injEq] at hem
            exact ⟨hnd, nm, hnm_mem, em, hem_mem, htbl.1, hetbl, htbl.2, Or.inr ⟨htgt.1, htgt.2, hem.symm⟩⟩
          · cases hem
      · cases hem
    · cases hnm
  · simp [hnd] at h

private theorem unique_node_by_label : ∀ {ns : List NodeMapping}, (ns.map (·.label)).Nodup →
    ∀ {n1 n2 : NodeMapping}, n1 ∈ ns → n2 ∈ ns → n1.label = n2.label → n1 = n2
  | [], _, _, _, h1, _, _ => by cases h1
  | x :: xs, hnd, n1, n2, h1, h2, hl => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rfl
    · exfalso; exact hnd.1 ⟨n2, h2, hl.symm⟩
    · exfalso; exact hnd.1 ⟨n1, h1, hl⟩
    · exact unique_node_by_label hnd.2 h1 h2 hl

private theorem pairwise_unique_filter {β : Type} {f : β → List (Option α)} {xs : List β}
    (hpw : xs.Pairwise fun r s => f r ≠ f s) {r0 : β} (hr0 : r0 ∈ xs) {k : List (Option α)}
    (hk : f r0 = k) :
    ∀ r ∈ xs, f r = k → r = r0 := by
  induction xs with
  | nil => cases hr0
  | cons x rest ih =>
    simp only [List.pairwise_cons] at hpw
    simp only [List.mem_cons] at hr0
    intro r hr hfr
    simp only [List.mem_cons] at hr
    rcases hr0 with rfl | hr0 <;> rcases hr with rfl | hr
    · rfl
    · exfalso; exact hpw.1 r hr (by rw [hk, hfr])
    · exfalso; exact hpw.1 r0 hr0 (by rw [hfr, hk])
    · exact ih hpw.2 hr0 r hr hfr

private theorem filter_unique_elem {β : Type} {p : β → Bool} {xs : List β}
    (hnd : xs.Pairwise (fun a b => p a = true → p b = true → False))
    {x0 : β} (hx0 : x0 ∈ xs) (hp0 : p x0 = true) :
    xs.filter p = [x0] := by
  induction xs with
  | nil => cases hx0
  | cons x rest ih =>
    simp only [List.pairwise_cons] at hnd
    simp only [List.mem_cons] at hx0
    rcases hx0 with rfl | hx0
    · simp only [List.filter_cons, hp0, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro y hy
      cases hpy : p y with
      | false => simp
      | true => exact False.elim (hnd.1 y hy hp0 hpy)
    · have hpx : p x = false := by
        cases h : p x with
        | false => rfl
        | true => exact False.elim (hnd.1 x0 hx0 h hp0)
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hx0

private theorem hasAllKeyEqs_implies_keyEq {db : Tables α} {S : Stack α} {lv : Level α}
    {i j : Nat} {er nr : Row α} {filter : List Expr}
    (hi : lv[i]? = some er) (hj : lv[j]? = some nr)
    (hholds : holdsAll db (S ++ [lv]) filter = true) :
    ∀ {ks fks : List String}, ks.length = fks.length →
      hasAllKeyEqs S.length i j filter (ks.zip fks) = true →
      keyEq (ks.map nr) (fks.map er) = true
  | [], [], _, _ => by simp [keyEq]
  | k :: ks, fk :: fks, hlen, hall => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zip_cons_cons, hasAllKeyEqs, List.all_cons, Bool.and_eq_true] at hall
    have hrest := hasAllKeyEqs_implies_keyEq hi hj hholds hlen hall.2
    obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hall.1
    have he_true : isTrue (evalExpr db (S ++ [lv]) [] e) = true := by
      have hgo : ∀ es, holdsAll db (S ++ [lv]) es = true → ∀ x ∈ es, isTrue (evalExpr db (S ++ [lv]) [] x) = true := by
        intro es; induction es with
        | nil => intro _ _ hx; cases hx
        | cons a rest ih =>
          intro h x hx
          simp only [holdsAll, Bool.and_eq_true] at h
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h.1
          · exact ih h.2 x hx
      exact hgo filter hholds e he_mem
    have hgetS : (S ++ [lv])[S.length]? = some lv := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    have hcmp_eq : ∃ v, nr k = some v ∧ er fk = some v := by
      cases e with
      | cmp op a b =>
        cases op with
        | eq =>
          cases a with
          | col l1 p1 c1 =>
            cases b with
            | col l2 p2 c2 =>
              simp only [isKeyEqExpr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he_eq
              simp only [evalExpr, lookupCol] at he_true
              rcases he_eq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              · simp only [hgetS, hi, hj] at he_true
                cases h1 : er c1 <;> cases h2 : nr c2 <;> simp_all [cmpCell, cmpVal, isTrue, truthOf, Scalar.truth_ofBool]
              · simp only [hgetS, hi, hj] at he_true
                cases h1 : nr c1 <;> cases h2 : er c2 <;> simp_all [cmpCell, cmpVal, isTrue, truthOf, Scalar.truth_ofBool]
            | _ => simp [isKeyEqExpr] at he_eq
          | _ => simp [isKeyEqExpr] at he_eq
        | _ => simp [isKeyEqExpr] at he_eq
      | _ => simp [isKeyEqExpr] at he_eq
    obtain ⟨v, hnrk, herfk⟩ := hcmp_eq
    rw [keyEq_eq_iff] at hrest ⊢
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.cons.injEq, hnrk, herfk, true_and]; exact hrest.1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hnrk]
      · exact hrest.2 x hx

private theorem findElimSplit_spec {m : Mapping} {lvl : Nat}
    {items : List (Expr × String)} {filter : List Expr} {gb : Option (List Expr)} :
    ∀ {rest pre0 : List From} {i : Nat} {pairs : List (String × String)} {pre post : List From},
      findElimSplit m lvl items filter gb pre0 rest = some (i, pairs, pre, post) →
      ∃ edgeTbl nodeTbl,
        pre0 ++ rest = pre ++ [.item (.table nodeTbl)] ++ post ∧
        (i, edgeTbl) ∈ tablePositions 0 pre ∧
        findFkEdge m edgeTbl nodeTbl = some pairs ∧
        hasAllKeyEqs lvl i (fromsWidth pre) filter pairs = true ∧
        onlyKeyOutItems lvl (fromsWidth pre) (lvl + 1) (pairs.map Prod.fst) items = true ∧
        onlyKeyFroms lvl (fromsWidth pre) lvl (pairs.map Prod.fst) post = true ∧
        onlyKeyExprs lvl (fromsWidth pre) (lvl + 1) (pairs.map Prod.fst) filter = true ∧
        onlyKeyOptExprs lvl (fromsWidth pre) (lvl + 1) (pairs.map Prod.fst) gb = true := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; simp [findElimSplit] at h
  | cons f post0 ih =>
    intro pre0 i pairs pre post h
    cases f with
    | leftJoin its on =>
      simp only [findElimSplit] at h
      have := ih h; simpa [List.append_assoc] using this
    | item it =>
      cases it with
      | table nodeTbl =>
        simp only [findElimSplit] at h
        cases hhit : ((tablePositions 0 pre0).findSome? fun x =>
          match findFkEdge m x.2 nodeTbl with
          | some pairs =>
            if hasAllKeyEqs lvl x.1 (fromsWidth pre0) filter pairs &&
               onlyKeyOutItems lvl (fromsWidth pre0) (lvl + 1) (pairs.map Prod.fst) items &&
               onlyKeyFroms lvl (fromsWidth pre0) lvl (pairs.map Prod.fst) post0 &&
               onlyKeyExprs lvl (fromsWidth pre0) (lvl + 1) (pairs.map Prod.fst) filter &&
               onlyKeyOptExprs lvl (fromsWidth pre0) (lvl + 1) (pairs.map Prod.fst) gb then
              some (x.1, pairs, pre0, post0)
            else none
          | none => none) with
        | some res =>
          simp only [hhit, Option.some.injEq] at h
          subst h
          rw [List.findSome?_eq_some_iff] at hhit
          obtain ⟨_, ⟨i', edgeTbl⟩, _, hpos_eq, hmatch, _⟩ := hhit
          have hpos_mem : (i', edgeTbl) ∈ tablePositions 0 pre0 := by rw [hpos_eq]; simp
          dsimp only at hmatch
          split at hmatch
          · rename_i pairs' hfk
            split at hmatch
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hmatch
              simp only [Bool.and_eq_true] at hcond
              exact ⟨edgeTbl, nodeTbl, by simp, hpos_mem, hfk,
                hcond.1.1.1.1, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2⟩
            · cases hmatch
          · cases hmatch
        | none =>
          simp only [hhit] at h
          have := ih h; simpa [List.append_assoc] using this
      | derived _ => simp only [findElimSplit] at h; have := ih h; simpa [List.append_assoc] using this
      | lateral _ => simp only [findElimSplit] at h; have := ih h; simpa [List.append_assoc] using this
      | unnest _ => simp only [findElimSplit] at h; have := ih h; simpa [List.append_assoc] using this
      | recTrail _ _ _ _ _ _ _ _ _ _ _ _ => simp only [findElimSplit] at h; have := ih h; simpa [List.append_assoc] using this
      | magicRecTrail _ _ _ _ _ _ _ _ _ _ => simp only [findElimSplit] at h; have := ih h; simpa [List.append_assoc] using this

private theorem remapPost_eval_aux (db : Tables α) (lvl j i : Nat) (pairs : List (String × String))
    (S : Stack α) (pre : Level α) (nr er : Row α)
    (hS : S.length = lvl) (hpre : pre.length = j) (hij : i < j) (her : pre[i]? = some er)
    (hkv : ∀ pk fk, (pk, fk) ∈ pairs → nr pk = er fk) :
    ∀ (fs0 : List From) (ext0 : Level α),
      onlyKeyFroms lvl j lvl (pairs.map Prod.fst) fs0 = true →
      (evalFroms db S (remapFroms lvl j i lvl pairs fs0) [pre ++ ext0]).map (fun r => r.drop (pre ++ ext0).length) =
      (evalFroms db S fs0 [pre ++ [nr] ++ ext0]).map (fun r => r.drop (pre ++ [nr] ++ ext0).length)
  | [], _, _ => by simp [fromsMapCols, evalFroms]
  | .item it0 :: r0, ext0, hf0 => by
    simp only [fromsAllCols, Bool.and_eq_true] at hf0
    simp only [fromsMapCols, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hs0 : StackRemap lvl j i pairs (S ++ [pre ++ [nr] ++ ext0]) (S ++ [pre ++ ext0]) :=
      StackRemap.append_at hS hpre hij her hkv
    have hR0 : RemapRel lvl j i pairs lvl S S :=
      ⟨hS, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
    have hSlv0 : RemapRel lvl j i pairs (lvl + 1) (S ++ [pre ++ [nr] ++ ext0]) (S ++ [pre ++ ext0]) :=
      ⟨by simp [hS], by omega, fun h => by omega, fun _ => hs0⟩
    have hit0 := evalItem_mapCols (remap_spec db lvl j i pairs) hR0 hSlv0 it0 hf0.1
    rw [hit0]
    rw [evalFroms_flatMap db S (remapFroms lvl j i lvl pairs r0),
        evalFroms_flatMap db S r0,
        List.map_flatMap, List.map_flatMap, List.flatMap_map, List.flatMap_map]
    congr 1; funext row0
    have ih' := remapPost_eval_aux db lvl j i pairs S pre nr er hS hpre hij her hkv r0 (ext0 ++ [row0]) hf0.2
    have hdrop1 : ∀ r ∈ evalFroms db S r0 [pre ++ [nr] ++ (ext0 ++ [row0])],
        r.drop (pre ++ [nr] ++ ext0).length = row0 :: r.drop (pre ++ [nr] ++ (ext0 ++ [row0])).length := by
      intro r hr
      obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_ext db S r0 _ r hr
      simp only [List.mem_singleton] at ha; subst ha
      simp [List.append_assoc]
    have hdrop2 : ∀ r ∈ evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ (ext0 ++ [row0])],
        r.drop (pre ++ ext0).length = row0 :: r.drop (pre ++ (ext0 ++ [row0])).length := by
      intro r hr
      obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_ext db S (remapFroms lvl j i lvl pairs r0) _ r hr
      simp only [List.mem_singleton] at ha; subst ha
      simp [List.append_assoc]
    simp only [List.append_assoc] at hdrop1 hdrop2 ih' ⊢
    rw [List.map_congr_left hdrop2, List.map_congr_left hdrop1]
    have hm1 : (evalFroms db S r0 [pre ++ [nr] ++ ext0 ++ [row0]]).map
        (fun r => row0 :: r.drop (pre ++ [nr] ++ ext0 ++ [row0]).length) =
        ((evalFroms db S r0 [pre ++ [nr] ++ ext0 ++ [row0]]).map
          (fun r => r.drop (pre ++ [nr] ++ ext0 ++ [row0]).length)).map (row0 :: ·) := by
      simp [List.map_map]
    have hm2 : (evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ ext0 ++ [row0]]).map
        (fun r => row0 :: r.drop (pre ++ ext0 ++ [row0]).length) =
        ((evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ ext0 ++ [row0]]).map
          (fun r => r.drop (pre ++ ext0 ++ [row0]).length)).map (row0 :: ·) := by
      simp [List.map_map]
    simp only [List.append_assoc] at hm1 hm2
    rw [hm1, hm2, ih']
  | .leftJoin its0 on0 :: r0, ext0, hf0 => by
    simp only [fromsAllCols, Bool.and_eq_true] at hf0
    simp only [fromsMapCols, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hs0 : StackRemap lvl j i pairs (S ++ [pre ++ [nr] ++ ext0]) (S ++ [pre ++ ext0]) :=
      StackRemap.append_at hS hpre hij her hkv
    have hcross := remapItems_eval db lvl j i pairs its0 S (pre ++ [nr] ++ ext0) (pre ++ ext0)
      hS (by simp) hs0 hf0.1.1
    have hfilt :
        ((crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i (lvl + 1) pairs on0))).map (fun r => r.drop (pre ++ ext0).length) =
        ((crossItems db S its0 [pre ++ [nr] ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on0)).map (fun r => r.drop (pre ++ [nr] ++ ext0).length) := by
      have h1 : ∀ r ∈ crossItems db S its0 [pre ++ [nr] ++ ext0],
          isTrue (evalExpr db (S ++ [r]) [] on0) =
          isTrue (evalExpr db (S ++ [pre ++ [nr] ++ ext0 ++ r.drop (pre ++ [nr] ++ ext0).length]) [] on0) := by
        intro r hr; obtain ⟨e1, rfl⟩ := crossItems_append its0 _ r hr; simp
      have h2 : ∀ r ∈ crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0],
          isTrue (evalExpr db (S ++ [r]) [] (remapExpr lvl j i (lvl + 1) pairs on0)) =
          isTrue (evalExpr db (S ++ [pre ++ [nr] ++ ext0 ++ r.drop (pre ++ ext0).length]) [] on0) := by
        intro r hr
        obtain ⟨e1, rfl⟩ := crossItems_append (remapItems lvl j i lvl pairs its0) _ r hr
        simp only [List.drop_left']
        have hse : StackRemap lvl j i pairs (S ++ [pre ++ [nr] ++ (ext0 ++ e1)]) (S ++ [pre ++ (ext0 ++ e1)]) :=
          StackRemap.append_at hS hpre hij her hkv
        simp only [List.append_assoc] at hse ⊢
        have hRe : RemapRel lvl j i pairs (lvl + 1) (S ++ [pre ++ ([nr] ++ (ext0 ++ e1))]) (S ++ [pre ++ (ext0 ++ e1)]) :=
          ⟨by simp [hS], by omega, fun h => by omega, fun _ => hse⟩
        rw [evalExpr_mapCols (remap_spec db lvl j i pairs) hRe Forall2.nil on0 hf0.1.2]
      rw [List.filter_congr h2, List.filter_congr h1]
      have hfm : ∀ {β γ : Type} (f : β → γ) (p : γ → Bool) (l : List β),
          (l.filter (fun x => p (f x))).map f = (l.map f).filter p := by
        intro β γ f p l; induction l with
        | nil => rfl
        | cons x xs ihf => by_cases hx : p (f x) <;> simp [hx, ihf]
      rw [hfm (fun (r : Level α) => r.drop (pre ++ ext0).length) (fun e1 => isTrue (evalExpr db (S ++ [pre ++ [nr] ++ ext0 ++ e1]) [] on0)),
          hfm (fun (r : Level α) => r.drop (pre ++ [nr] ++ ext0).length) (fun e1 => isTrue (evalExpr db (S ++ [pre ++ [nr] ++ ext0 ++ e1]) [] on0)),
          hcross]
    have hemp :
        ((crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i (lvl + 1) pairs on0))).isEmpty =
        ((crossItems db S its0 [pre ++ [nr] ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on0)).isEmpty := by
      have hm_emp : ∀ {β γ : Type} (f : β → γ) (l : List β), (l.map f).isEmpty = l.isEmpty := by
        intro β γ f l; cases l <;> rfl
      have h1 := congrArg List.isEmpty hfilt
      rw [hm_emp, hm_emp] at h1
      exact h1
    rw [evalFroms_flatMap db S (remapFroms lvl j i lvl pairs r0),
        evalFroms_flatMap db S r0,
        List.map_flatMap, List.map_flatMap]
    rw [hemp]
    cases hE : ((crossItems db S its0 [pre ++ [nr] ++ ext0]).filter fun lv' =>
        isTrue (evalExpr db (S ++ [lv']) [] on0)).isEmpty with
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnull : (remapItems lvl j i lvl pairs its0).map (fun _ => (nullRow : Row α)) =
          its0.map (fun _ => (nullRow : Row α)) := itemListMapCols_map_nullRow _ _ _ its0
      rw [hnull]
      let pad := its0.map (fun _ => (nullRow : Row α))
      have ih' := remapPost_eval_aux db lvl j i pairs S pre nr er hS hpre hij her hkv r0 (ext0 ++ pad) hf0.2
      have hdrop1 : ∀ r ∈ evalFroms db S r0 [pre ++ [nr] ++ ext0 ++ pad],
          r.drop (pre ++ [nr] ++ ext0).length = pad ++ r.drop (pre ++ [nr] ++ ext0 ++ pad).length := by
        intro r hr
        obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_ext db S r0 _ r hr
        simp only [List.mem_singleton] at ha; subst ha
        simp [List.append_assoc]
      have hdrop2 : ∀ r ∈ evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ ext0 ++ pad],
          r.drop (pre ++ ext0).length = pad ++ r.drop (pre ++ ext0 ++ pad).length := by
        intro r hr
        obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_ext db S (remapFroms lvl j i lvl pairs r0) _ r hr
        simp only [List.mem_singleton] at ha; subst ha
        simp [List.append_assoc]
      simp only [List.append_assoc] at hdrop1 hdrop2 ih' ⊢
      rw [List.map_congr_left hdrop2, List.map_congr_left hdrop1]
      have hm1 : (evalFroms db S r0 [pre ++ [nr] ++ ext0 ++ pad]).map
          (fun r => pad ++ r.drop (pre ++ [nr] ++ ext0 ++ pad).length) =
          ((evalFroms db S r0 [pre ++ [nr] ++ ext0 ++ pad]).map
            (fun r => r.drop (pre ++ [nr] ++ ext0 ++ pad).length)).map (pad ++ ·) := by
        simp [List.map_map]
      have hm2 : (evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ ext0 ++ pad]).map
          (fun r => pad ++ r.drop (pre ++ ext0 ++ pad).length) =
          ((evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ ext0 ++ pad]).map
            (fun r => r.drop (pre ++ ext0 ++ pad).length)).map (pad ++ ·) := by
        simp [List.map_map]
      simp only [List.append_assoc] at hm1 hm2
      rw [hm1, hm2, ih']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfm1 :
          ((crossItems db S its0 [pre ++ [nr] ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on0)).flatMap
            (fun lv => (evalFroms db S r0 [lv]).map (fun r => r.drop (pre ++ [nr] ++ ext0).length)) =
          (((crossItems db S its0 [pre ++ [nr] ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on0)).map (fun r => r.drop (pre ++ [nr] ++ ext0).length)).flatMap
            (fun e1 => ((evalFroms db S r0 [pre ++ [nr] ++ (ext0 ++ e1)]).map
              (fun r => r.drop (pre ++ [nr] ++ (ext0 ++ e1)).length)).map (e1 ++ ·)) := by
        rw [List.flatMap_map]
        have hcongr : ∀ {β γ : Type} {f g : β → List γ} {l : List β},
            (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
          intro β γ f g l h; induction l with
          | nil => rfl
          | cons x xs ihc => simp [h x (List.mem_cons_self ..), ihc (fun y hy => h y (List.mem_cons_of_mem _ hy))]
        apply hcongr
        intro lv hlv
        simp only [List.mem_filter] at hlv
        obtain ⟨e1, hlveq⟩ := crossItems_append its0 _ lv hlv.1
        rw [hlveq]
        simp only [List.drop_left', List.append_assoc]
        have hdrop1 : ∀ r ∈ evalFroms db S r0 [pre ++ [nr] ++ ext0 ++ e1],
            r.drop (pre ++ [nr] ++ ext0).length = e1 ++ r.drop (pre ++ [nr] ++ ext0 ++ e1).length := by
          intro r hr
          obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_ext db S r0 _ r hr
          simp only [List.mem_singleton] at ha; subst ha
          simp [List.append_assoc]
        simp only [List.append_assoc] at hdrop1 ⊢
        rw [List.map_congr_left hdrop1]
        simp [List.map_map]
      have hfm2 :
          ((crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i (lvl + 1) pairs on0))).flatMap
            (fun lv => (evalFroms db S (remapFroms lvl j i lvl pairs r0) [lv]).map (fun r => r.drop (pre ++ ext0).length)) =
          (((crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i (lvl + 1) pairs on0))).map (fun r => r.drop (pre ++ ext0).length)).flatMap
            (fun e1 => ((evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ (ext0 ++ e1)]).map
              (fun r => r.drop (pre ++ (ext0 ++ e1)).length)).map (e1 ++ ·)) := by
        rw [List.flatMap_map]
        have hcongr : ∀ {β γ : Type} {f g : β → List γ} {l : List β},
            (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
          intro β γ f g l h; induction l with
          | nil => rfl
          | cons x xs ihc => simp [h x (List.mem_cons_self ..), ihc (fun y hy => h y (List.mem_cons_of_mem _ hy))]
        apply hcongr
        intro lv hlv
        simp only [List.mem_filter] at hlv
        obtain ⟨e1, hlveq⟩ := crossItems_append (remapItems lvl j i lvl pairs its0) _ lv hlv.1
        rw [hlveq]
        simp only [List.drop_left', List.append_assoc]
        have hdrop2 : ∀ r ∈ evalFroms db S (remapFroms lvl j i lvl pairs r0) [pre ++ ext0 ++ e1],
            r.drop (pre ++ ext0).length = e1 ++ r.drop (pre ++ ext0 ++ e1).length := by
          intro r hr
          obtain ⟨a, ha, ext1, rfl, _⟩ := evalFroms_prefix_ext db S (remapFroms lvl j i lvl pairs r0) _ r hr
          simp only [List.mem_singleton] at ha; subst ha
          simp [List.append_assoc]
        simp only [List.append_assoc] at hdrop2 ⊢
        rw [List.map_congr_left hdrop2]
        simp [List.map_map]
      rw [hfm2, hfm1, hfilt]
      congr 1; funext e1
      rw [remapPost_eval_aux db lvl j i pairs S pre nr er hS hpre hij her hkv r0 (ext0 ++ e1) hf0.2]

private theorem remapPost_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String))
    (fs : List From) (S : Stack α) (pre : Level α) (nr er : Row α)
    (hS : S.length = lvl) (hpre : pre.length = j) (hij : i < j) (her : pre[i]? = some er)
    (hkv : ∀ pk fk, (pk, fk) ∈ pairs → nr pk = er fk)
    (hok : onlyKeyFroms lvl j lvl (pairs.map Prod.fst) fs = true) :
    (evalFroms db S (remapFroms lvl j i lvl pairs fs) [pre]).map (fun r => r.drop pre.length) =
    (evalFroms db S fs [pre ++ [nr]]).map (fun r => r.drop (pre ++ [nr]).length) := by
  simpa using remapPost_eval_aux db lvl j i pairs S pre nr er hS hpre hij her hkv fs [] hok

private theorem elimSelectStep_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ {S : Stack α} {q q' : Select},
      elimSelectStep m S.length q = some q' →
      evalSelect db S q' = evalSelect db S q := by
  intro S q q' hstep
  cases q with
  | unionAll _ _ _ => simp [elimSelectStep] at hstep
  | mk dis items froms filter gb ob off lim =>
    simp only [elimSelectStep] at hstep
    cases hsplit : findElimSplit m S.length items filter gb [] froms with
    | none => simp [hsplit] at hstep
    | some res =>
      rcases res with ⟨i, pairs, pre, post⟩
      simp only [hsplit, Option.some.injEq] at hstep
      subst hstep
      obtain ⟨edgeTbl, nodeTbl, hfroms_eq, hpos, hfk, hkeys, hok_its, hok_post, hok_filt, hok_gb⟩ :=
        findElimSplit_spec hsplit
      simp only [List.nil_append] at hfroms_eq
      subst hfroms_eq
      obtain ⟨hnd, nm, hnm, em, hem, hntbl, hetbl, _, hdir⟩ := findFkEdge_spec hfk
      let lvl := S.length
      let j := fromsWidth pre
      have ⟨hij, hpre_er⟩ := evalFroms_tablePositions db S pre 0 [[]] (by simp) i edgeTbl hpos
      simp only [Nat.zero_add] at hij
      -- For every pre-row lv_pre ∈ evalFroms db S pre [[]], there is a unique matching nr0 ∈ db nodeTbl
      have hkept_rel : Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))
          ((evalFroms db S (pre ++ [.item (.table nodeTbl)] ++ post) [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter)
          ((evalFroms db S (pre ++ remapFroms lvl j i lvl pairs post) [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) (remapExprs lvl j i (lvl + 1) pairs filter)) := by
        rw [evalFroms_append, evalFroms_append, evalFroms_append,
            evalFroms_flatMap db S post,
            evalFroms_flatMap db S (remapFroms lvl j i lvl pairs post)]
        rw [List.filter_flatMap, List.filter_flatMap]
        -- Expand [.item (.table nodeTbl)]
        have hstep_tbl : evalFroms db S [.item (.table nodeTbl)] (evalFroms db S pre [[]]) =
            (evalFroms db S pre [[]]).flatMap (fun lv_pre => (db nodeTbl).map (fun nr => lv_pre ++ [nr])) := by
          simp [evalFroms, evalItem]
        rw [hstep_tbl, List.flatMap_assoc]
        -- Apply Forall2 across each lv_pre ∈ evalFroms db S pre [[]]
        have hgo : ∀ (pres : List (Level α)),
            (∀ lv_pre ∈ pres, lv_pre.length = j ∧ ∃ er ∈ db em.table, lv_pre[i]? = some er) →
            Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))
              (pres.flatMap fun lv_pre =>
                ((db nodeTbl).map fun nr => lv_pre ++ [nr]).flatMap fun x =>
                  (evalFroms db S post [x]).filter fun lv => holdsAll db (S ++ [lv]) filter)
              (pres.flatMap fun lv_pre =>
                (evalFroms db S (remapFroms lvl j i lvl pairs post) [lv_pre]).filter fun lv =>
                  holdsAll db (S ++ [lv]) (remapExprs lvl j i (lvl + 1) pairs filter)) := by
          intro pres hpres
          induction pres with
          | nil => exact Forall2.nil
          | cons lv_pre rest ih =>
            simp only [List.flatMap_cons]
            apply Forall2.append _ (ih (fun x hx => hpres x (List.mem_cons_of_mem _ hx)))
            obtain ⟨hlv_len, er, her_mem, her_get⟩ := hpres lv_pre (List.mem_cons_self ..)
            -- Obtain the unique matching nr0 ∈ db nm.table from RefIntegrity + ValidDb
            have ⟨fkCols, hlen_fk, hpairs_eq, hnr0_ex⟩ :
                ∃ fkCols, nm.key.length = fkCols.length ∧ pairs = nm.key.zip fkCols ∧
                  ∃ nr0 ∈ db nm.table, keyEq (nm.key.map nr0) (fkCols.map er) = true := by
              have hri := href em hem er her_mem
              rcases hdir with ⟨hlbl, hlen, hp⟩ | ⟨hlbl, hlen, hp⟩
              · obtain ⟨ns, hns, hns_lbl, nr0, hnr0, hkeq⟩ := hri.1
                have heq : ns = nm := unique_node_by_label hnd hns hnm (by rw [hns_lbl, hlbl])
                subst heq
                exact ⟨em.sourceKey, hlen, hp, nr0, hnr0, hkeq⟩
              · obtain ⟨nt, hnt, hnt_lbl, nr0, hnr0, hkeq⟩ := hri.2
                have heq : nt = nm := unique_node_by_label hnd hnt hnm (by rw [hnt_lbl, hlbl])
                subst heq
                exact ⟨em.targetKey, hlen, hp, nr0, hnr0, hkeq⟩
            obtain ⟨nr0, hnr0_mem, hnr0_keq⟩ := hnr0_ex
            have hkv : ∀ pk fk, (pk, fk) ∈ pairs → nr0 pk = er fk := by
              rw [hpairs_eq]
              have hkeq := (keyEq_eq_iff _ _).mp hnr0_keq
              have hzip : ∀ (ks fks : List String), ks.length = fks.length →
                  ks.map nr0 = fks.map er → ∀ pk fk, (pk, fk) ∈ ks.zip fks → nr0 pk = er fk := by
                intro ks; induction ks with
                | nil => intro fks _ _ _ _ h; cases h
                | cons k ks ihz =>
                  intro fks hlf hm pk fk hmem
                  cases fks with
                  | nil => cases hlf
                  | cons f fs =>
                    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlf
                    simp only [List.map_cons, List.cons.injEq] at hm
                    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
                    rcases hmem with ⟨rfl, rfl⟩ | hmem
                    · exact hm.1
                    · exact ihz fs hlf hm.2 pk fk hmem
              exact hzip nm.key fkCols hlen_fk hkeq.1
            -- Show only nr = nr0 survives `holdsAll ... filter` in `(db nodeTbl).flatMap`
            have hpw_nm := (hv.1 nm hnm).2
            rw [← hntbl]
            have huniq_nr : ∀ nr ∈ db nm.table,
                ((evalFroms db S post [lv_pre ++ [nr]]).filter fun lv => holdsAll db (S ++ [lv]) filter) ≠ [] →
                nr = nr0 := by
              intro nr hnr hne
              obtain ⟨lv, hlv⟩ := List.exists_mem_of_ne_nil _ hne
              simp only [List.mem_filter] at hlv
              obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_ext db S post _ lv hlv.1
              simp only [List.mem_singleton] at ha; subst ha
              have hi_ext : (lv_pre ++ [nr] ++ ext)[i]? = some er := by
                rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact her_get
              have hj_ext : (lv_pre ++ [nr] ++ ext)[j]? = some nr := by
                rw [List.append_assoc, List.getElem?_append_right (by omega), show j - lv_pre.length = 0 by omega]
                simp
              have hkeq_nr := hasAllKeyEqs_implies_keyEq hi_ext hj_ext hlv.2 hlen_fk (hpairs_eq ▸ hkeys)
              have h1 := ((keyEq_eq_iff _ _).mp hkeq_nr).1
              have h0 := ((keyEq_eq_iff _ _).mp hnr0_keq).1
              exact pairwise_unique_filter hpw_nm hnr0_mem h0 nr hnr h1
            -- Collapse `((db nm.table).map ...).flatMap` to just `nr0`
            have hcollapse :
                ((db nm.table).map fun nr => lv_pre ++ [nr]).flatMap (fun x =>
                  (evalFroms db S post [x]).filter fun lv => holdsAll db (S ++ [lv]) filter) =
                (evalFroms db S post [lv_pre ++ [nr0]]).filter fun lv => holdsAll db (S ++ [lv]) filter := by
              rw [List.flatMap_map]
              have hgo2 : ∀ (rows : List (Row α)),
                  rows.Pairwise (fun r s => nm.key.map r ≠ nm.key.map s) →
                  nr0 ∈ rows →
                  (∀ nr ∈ rows, ((evalFroms db S post [lv_pre ++ [nr]]).filter fun lv => holdsAll db (S ++ [lv]) filter) ≠ [] → nr = nr0) →
                  rows.flatMap (fun nr => (evalFroms db S post [lv_pre ++ [nr]]).filter fun lv => holdsAll db (S ++ [lv]) filter) =
                  (evalFroms db S post [lv_pre ++ [nr0]]).filter fun lv => holdsAll db (S ++ [lv]) filter := by
                intro rows hpw hmem huniq
                induction rows with
                | nil => cases hmem
                | cons r rs ihr =>
                  simp only [List.pairwise_cons] at hpw
                  simp only [List.mem_cons] at hmem
                  simp only [List.flatMap_cons]
                  rcases hmem with rfl | hmem
                  · have hnil : rs.flatMap (fun nr => (evalFroms db S post [lv_pre ++ [nr]]).filter fun lv => holdsAll db (S ++ [lv]) filter) = [] := by
                      rw [List.flatMap_eq_nil_iff]
                      intro nr hnr
                      cases hne : (evalFroms db S post [lv_pre ++ [nr]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) with
                      | nil => rfl
                      | cons x xs =>
                        have := huniq nr (List.mem_cons_of_mem _ hnr) (by rw [hne]; simp)
                        subst this
                        exact False.elim (hpw.1 nr hnr rfl)
                    rw [hnil, List.append_nil]
                  · have hr_nil : (evalFroms db S post [lv_pre ++ [r]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) = [] := by
                      cases hne : (evalFroms db S post [lv_pre ++ [r]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) with
                      | nil => rfl
                      | cons x xs =>
                        have := huniq r (List.mem_cons_self ..) (by rw [hne]; simp)
                        subst this
                        exact False.elim (hpw.1 r hmem rfl)
                    rw [hr_nil, List.nil_append]
                    exact ihr hpw.2 hmem (fun nr hnr => huniq nr (List.mem_cons_of_mem _ hnr))
              exact hgo2 (db nm.table) hpw_nm hnr0_mem huniq_nr
            rw [hcollapse]
            -- Now relate post [lv_pre ++ [nr0]] with remapFroms post [lv_pre]
            have hpost := remapPost_eval db lvl j i pairs post S lv_pre nr0 er rfl hlv_len hij her_get hkv hok_post
            -- Both lists of extensions are identical, and filter agrees on each extension!
            have hrel_post : Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))
                (evalFroms db S post [lv_pre ++ [nr0]])
                (evalFroms db S (remapFroms lvl j i lvl pairs post) [lv_pre]) := by
              have hmk : ∀ (l1 l2 : List (Level α)),
                  (∀ x ∈ l1, ∃ ext, x = lv_pre ++ [nr0] ++ ext) →
                  (∀ y ∈ l2, ∃ ext, y = lv_pre ++ ext) →
                  l2.map (fun r => r.drop lv_pre.length) = l1.map (fun r => r.drop (lv_pre ++ [nr0]).length) →
                  Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) l1 l2 := by
                intro l1
                induction l1 with
                | nil => intro l2 _ _ hm; cases l2 with | nil => exact Forall2.nil | cons _ _ => simp at hm
                | cons x xs ihf =>
                  intro l2 h1 h2 hm
                  cases l2 with
                  | nil => simp at hm
                  | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at hm
                    obtain ⟨ext1, rfl⟩ := h1 x (List.mem_cons_self ..)
                    obtain ⟨ext2, rfl⟩ := h2 y (List.mem_cons_self ..)
                    simp only [List.drop_left'] at hm
                    have hext : ext2 = ext1 := hm.1
                    subst hext
                    refine Forall2.cons (StackRemap.append_at rfl hlv_len hij her_get hkv) ?_
                    exact ihf ys (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
                      (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) hm.2
              apply hmk _ _ _ _ hpost
              · intro x hx
                obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_ext db S post _ x hx
                simp only [List.mem_singleton] at ha; subst ha
                exact ⟨ext, rfl⟩
              · intro y hy
                obtain ⟨a, ha, ext, rfl, _⟩ := evalFroms_prefix_ext db S (remapFroms lvl j i lvl pairs post) _ y hy
                simp only [List.mem_singleton] at ha; subst ha
                exact ⟨ext, rfl⟩
            -- Filter preserves Forall2 when predicates agree
            have hfilt_for : ∀ {l1 l2 : List (Level α)},
                Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
                Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))
                  (l1.filter fun lv => holdsAll db (S ++ [lv]) filter)
                  (l2.filter fun lv => holdsAll db (S ++ [lv]) (remapExprs lvl j i (lvl + 1) pairs filter)) := by
              intro l1 l2 hrel
              induction hrel with
              | nil => exact Forall2.nil
              | @cons a b _ _ h1 _ ihf =>
                have heq_f : holdsAll db (S ++ [b]) (remapExprs lvl j i (lvl + 1) pairs filter) =
                    holdsAll db (S ++ [a]) filter := by
                  have hRa : RemapRel lvl j i pairs (lvl + 1) (S ++ [a]) (S ++ [b]) :=
                    ⟨by simp [lvl], by omega, fun h => by omega, fun _ => h1⟩
                  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
                    evalValues_mapCols (remap_spec db lvl j i pairs) hRa Forall2.nil filter hok_filt]
                rw [List.filter_cons, List.filter_cons, heq_f]
                cases holdsAll db (S ++ [a]) filter <;> simp [ihf]
                exact Forall2.cons h1 ihf
            exact hfilt_for hrel_post
        apply hgo
        intro lv_pre hlv
        obtain ⟨a, ha, ext, rfl, hlen⟩ := evalFroms_prefix_ext db S pre [[]] lv_pre hlv
        simp only [List.mem_singleton] at ha; subst ha
        simp only [List.nil_append]
        obtain ⟨er, her, hget⟩ := hpre_er ext hlv
        rw [← hetbl] at her
        exact ⟨hlen, er, her, hget⟩
      -- Now finish evalSelect using hkept_rel!
      unfold evalSelect
      let kept1 := (evalFroms db S (pre ++ [.item (.table nodeTbl)] ++ post) [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) filter
      let kept2 := (evalFroms db S (pre ++ remapFroms lvl j i lvl pairs post) [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) (remapExprs lvl j i (lvl + 1) pairs filter)
      have hout_eq : ∀ {gs1 gs2 : List (Level α × List (Level α))},
          Forall2 (fun p1 p2 =>
            StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
            Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2) gs1 gs2 →
          gs2.map (fun p => evalItems db (S ++ [p.1]) p.2 (remapOutItems lvl j i (lvl + 1) pairs items)) =
          gs1.map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        intro gs1 gs2 hgs
        induction hgs with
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
              | nil => exact Forall2.nil
              | cons ha _ iha =>
                refine Forall2.cons ?_ iha
                simp only [List.dropLast_concat]
                exact ⟨by simp [lvl], by omega, fun h => by omega, fun _ => ha⟩
            exact hconv h1.2
          exact evalItems_mapCols (remap_spec db lvl j i pairs) hRp hfor items hok_its
      have hgroupBy_for : ∀ {β γ K : Type} [DecidableEq K] {R : β → γ → Prop}
          {f1 : β → K} {f2 : γ → K} {xs : List β} {ys : List γ},
          Forall2 R xs ys → (∀ a b, R a b → f2 b = f1 a) →
          Forall2 (Forall2 R) (groupBy f1 xs) (groupBy f2 ys) := by
        intro β γ K _ R f1 f2 xs ys hrel hfeq
        have hfilt2 : ∀ {p1 : β → Bool} {p2 : γ → Bool} {l1 : List β} {l2 : List γ},
            Forall2 R l1 l2 → (∀ a b, R a b → p2 b = p1 a) →
            Forall2 R (l1.filter p1) (l2.filter p2) := by
          intro p1 p2 l1 l2 hr hp
          induction hr with
          | nil => exact Forall2.nil
          | @cons a b _ _ h1 _ ihf =>
            rw [List.filter_cons, List.filter_cons, hp a b h1]
            cases p1 a <;> simp [ihf]
            exact Forall2.cons h1 ihf
        have hgo_gb : ∀ (n : Nat) (xs : List β) (ys : List γ),
            xs.length ≤ n → Forall2 R xs ys →
            Forall2 (Forall2 R) (groupBy f1 xs) (groupBy f2 ys) := by
          intro n
          induction n with
          | zero =>
            intro xs ys hlen hr
            cases hr with
            | nil => simp [groupBy]; exact Forall2.nil
            | cons _ _ => simp at hlen
          | succ n ihn =>
            intro xs ys hlen hr
            cases hr with
            | nil => simp [groupBy]; exact Forall2.nil
            | @cons x y xs' ys' h1 hrest =>
              rw [groupBy, groupBy]
              have hxy : f2 y = f1 x := hfeq x y h1
              refine Forall2.cons (Forall2.cons h1 (hfilt2 hrest fun a b hab => by rw [hfeq a b hab, hxy])) ?_
              apply ihn _ _ _ (hfilt2 hrest fun a b hab => by rw [hfeq a b hab, hxy])
              have hle := List.length_filter_le (fun a => !decide (f1 a = f1 x)) xs'
              simp at hlen; omega
        exact hgo_gb xs.length xs ys (Nat.le_refl _) hrel
      have hheadD_for : ∀ {l1 l2 : List (Level α)},
          Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
          StackRemap lvl j i pairs (S ++ [l1.headD []]) (S ++ [l2.headD []]) := by
        intro l1 l2 hrel
        cases hrel with
        | nil => exact StackRemap.append_nil rfl
        | cons h1 _ => exact h1
      cases gb with
      | none =>
        simp only [optExprsMapCols]
        have hmk_none : ∀ {l1 l2 : List (Level α)},
            Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) l1 l2 →
            Forall2 (fun p1 p2 =>
              StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              (l1.map fun lv => (lv, [lv])) (l2.map fun lv => (lv, [lv])) := by
          intro l1 l2 h; induction h with
          | nil => exact Forall2.nil
          | cons h1 _ ih => exact Forall2.cons ⟨h1, Forall2.cons h1 Forall2.nil⟩ ih
        rw [hout_eq (hmk_none hkept_rel)]
      | some ks =>
        cases ks with
        | nil =>
          simp only [optExprsMapCols, exprsMapCols]
          have hgs : Forall2 (fun p1 p2 =>
              StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              [(kept1.headD [], kept1)] [(kept2.headD [], kept2)] :=
            Forall2.cons ⟨hheadD_for hkept_rel, hkept_rel⟩ Forall2.nil
          rw [hout_eq hgs]
        | cons k rest =>
          simp only [optExprsMapCols, exprsMapCols]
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
              evalValues_mapCols (remap_spec db lvl j i pairs) hRk Forall2.nil (k :: rest) hok_gb]
          have hgb_for := hgroupBy_for hkept_rel hkey_eq
          have hmk_some : ∀ {g1 g2 : List (List (Level α))},
              Forall2 (Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]))) g1 g2 →
              Forall2 (fun p1 p2 =>
                StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
                Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
                (g1.map fun g => (g.headD [], g)) (g2.map fun g => (g.headD [], g)) := by
            intro g1 g2 h; induction h with
            | nil => exact Forall2.nil
            | cons h1 _ ih => exact Forall2.cons ⟨hheadD_for h1, h1⟩ ih
          rw [hout_eq (hmk_some hgb_for)]

private theorem elimSelectLoop_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (n : Nat) (S : Stack α) (q : Select),
      evalSelect db S (elimSelectLoop m S.length n q) = evalSelect db S q
  | 0, _, _ => rfl
  | n + 1, S, q => by
    unfold elimSelectLoop
    cases h : elimSelectStep m S.length q with
    | none => rfl
    | some q' =>
      rw [elimSelectLoop_sound hv href n S q', elimSelectStep_sound hv href h]

/-! ## Soundness of recursive descent `joinElim` -/

theorem joinElim_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (joinElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact elimSelectLoop_sound hv href froms.length S _
    | unionAll _ _ _ => rfl) [] q

end

end CypherLean.Sql
