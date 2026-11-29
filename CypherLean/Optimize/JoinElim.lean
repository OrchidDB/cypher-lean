import CypherLean.Sql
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

/-! ## Checking that position `(lvl, j)` is only read via `pkCols` -/

mutual
def onlyKeyExpr (lvl j d : Nat) (pkCols : List String) : Expr → Bool
  | .col l p c => !(l == lvl && p == j) || pkCols.contains c
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    onlyKeyExpr lvl j d pkCols a && onlyKeyExpr lvl j d pkCols b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    onlyKeyExpr lvl j d pkCols a
  | .caseWhen arms els =>
    onlyKeyArms lvl j d pkCols arms && onlyKeyExpr lvl j d pkCols els
  | .fn _ args | .array args => onlyKeyExprs lvl j d pkCols args
  | .exists q | .sub q => onlyKeySelect lvl j (d + 1) pkCols q

def onlyKeyArms (lvl j d : Nat) (pkCols : List String) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
    onlyKeyExpr lvl j d pkCols c && onlyKeyExpr lvl j d pkCols v && onlyKeyArms lvl j d pkCols rest

def onlyKeyExprs (lvl j d : Nat) (pkCols : List String) : List Expr → Bool
  | [] => true
  | e :: rest => onlyKeyExpr lvl j d pkCols e && onlyKeyExprs lvl j d pkCols rest

def onlyKeyNamedExprs (lvl j d : Nat) (pkCols : List String) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest => onlyKeyExpr lvl j d pkCols e && onlyKeyNamedExprs lvl j d pkCols rest

def onlyKeyExprLists (lvl j d : Nat) (pkCols : List String) : List (List Expr) → Bool
  | [] => true
  | es :: rest => onlyKeyExprs lvl j d pkCols es && onlyKeyExprLists lvl j d pkCols rest

def onlyKeyKeyFilters (lvl j d : Nat) (pkCols : List String) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => onlyKeyExpr lvl j d pkCols e && onlyKeyKeyFilters lvl j d pkCols rest

def onlyKeyOutItems (lvl j d : Nat) (pkCols : List String) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => onlyKeyExpr lvl j d pkCols e && onlyKeyOutItems lvl j d pkCols rest

def onlyKeyItem (lvl j d : Nat) (pkCols : List String) : Item → Bool
  | .table _ => true
  | .derived q => if d == lvl then true else onlyKeySelect lvl j d pkCols q
  | .lateral q => onlyKeySelect lvl j (d + 1) pkCols q
  | .unnest e => onlyKeyExpr lvl j d pkCols e
  | .recTrail _ _ _ _ _ _ _ _ srcKey srcCols priorIds keyFilters =>
    onlyKeyExprs lvl j d pkCols srcKey && onlyKeyNamedExprs lvl j d pkCols srcCols &&
    onlyKeyExprLists lvl j d pkCols priorIds && onlyKeyKeyFilters lvl j d pkCols keyFilters
  | .magicRecTrail seed _ _ _ _ _ _ _ _ keyFilters =>
    if d == lvl then true
    else onlyKeySelect lvl j d pkCols seed && onlyKeyKeyFilters lvl j (d - 1) pkCols keyFilters

def onlyKeyItems (lvl j d : Nat) (pkCols : List String) : List Item → Bool
  | [] => true
  | it :: rest => onlyKeyItem lvl j d pkCols it && onlyKeyItems lvl j d pkCols rest

def onlyKeyFrom (lvl j d : Nat) (pkCols : List String) : From → Bool
  | .item it => onlyKeyItem lvl j d pkCols it
  | .leftJoin its on => onlyKeyItems lvl j d pkCols its && onlyKeyExpr lvl j d pkCols on

def onlyKeyFroms (lvl j d : Nat) (pkCols : List String) : List From → Bool
  | [] => true
  | f :: rest => onlyKeyFrom lvl j d pkCols f && onlyKeyFroms lvl j d pkCols rest

def onlyKeyOptExprs (lvl j d : Nat) (pkCols : List String) : Option (List Expr) → Bool
  | none => true
  | some es => onlyKeyExprs lvl j d pkCols es

def onlyKeySelect (lvl j d : Nat) (pkCols : List String) : Select → Bool
  | .mk _ items froms filter groupBy _ _ _ =>
    if d == lvl then true
    else
      onlyKeyOutItems lvl j d pkCols items && onlyKeyFroms lvl j d pkCols froms &&
      onlyKeyExprs lvl j d pkCols filter && onlyKeyOptExprs lvl j d pkCols groupBy
  | .unionAll _ a b => onlyKeySelect lvl j d pkCols a && onlyKeySelect lvl j d pkCols b
end

/-! ## Remapping `(lvl, j, pk) ↦ (lvl, i, fk)` and shifting `p > j` down by 1 -/

def lookupFk (pairs : List (String × String)) (c : String) : String :=
  match pairs.find? (fun p => p.1 == c) with
  | some (_, fk) => fk
  | none => c

mutual
def remapExpr (lvl j i d : Nat) (pairs : List (String × String)) : Expr → Expr
  | .col l p c =>
    if l == lvl then
      if p == j then .col l i (lookupFk pairs c)
      else if p > j then .col l (p - 1) c
      else .col l p c
    else .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (remapExpr lvl j i d pairs a) (remapExpr lvl j i d pairs b)
  | .arith op a b => .arith op (remapExpr lvl j i d pairs a) (remapExpr lvl j i d pairs b)
  | .and a b => .and (remapExpr lvl j i d pairs a) (remapExpr lvl j i d pairs b)
  | .or a b => .or (remapExpr lvl j i d pairs a) (remapExpr lvl j i d pairs b)
  | .not a => .not (remapExpr lvl j i d pairs a)
  | .isNull a => .isNull (remapExpr lvl j i d pairs a)
  | .isNotNull a => .isNotNull (remapExpr lvl j i d pairs a)
  | .caseWhen arms els =>
    .caseWhen (remapArms lvl j i d pairs arms) (remapExpr lvl j i d pairs els)
  | .size a => .size (remapExpr lvl j i d pairs a)
  | .abs a => .abs (remapExpr lvl j i d pairs a)
  | .strPred op a b => .strPred op (remapExpr lvl j i d pairs a) (remapExpr lvl j i d pairs b)
  | .fn n args => .fn n (remapExprs lvl j i d pairs args)
  | .agg fn a => .agg fn (remapExpr lvl j i d pairs a)
  | .exists q => .exists (remapSelect lvl j i (d + 1) pairs q)
  | .sub q => .sub (remapSelect lvl j i (d + 1) pairs q)
  | .array args => .array (remapExprs lvl j i d pairs args)

def remapArms (lvl j i d : Nat) (pairs : List (String × String)) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (remapExpr lvl j i d pairs c, remapExpr lvl j i d pairs v) :: remapArms lvl j i d pairs rest

def remapExprs (lvl j i d : Nat) (pairs : List (String × String)) : List Expr → List Expr
  | [] => []
  | e :: rest => remapExpr lvl j i d pairs e :: remapExprs lvl j i d pairs rest

def remapNamedExprs (lvl j i d : Nat) (pairs : List (String × String)) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, remapExpr lvl j i d pairs e) :: remapNamedExprs lvl j i d pairs rest

def remapExprLists (lvl j i d : Nat) (pairs : List (String × String)) : List (List Expr) → List (List Expr)
  | [] => []
  | es :: rest => remapExprs lvl j i d pairs es :: remapExprLists lvl j i d pairs rest

def remapKeyFilters (lvl j i d : Nat) (pairs : List (String × String)) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (k, e) :: rest => (k, remapExpr lvl j i d pairs e) :: remapKeyFilters lvl j i d pairs rest

def remapOutItems (lvl j i d : Nat) (pairs : List (String × String)) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (remapExpr lvl j i d pairs e, n) :: remapOutItems lvl j i d pairs rest

def remapItem (lvl j i d : Nat) (pairs : List (String × String)) : Item → Item
  | .table n => .table n
  | .derived q => if d == lvl then .derived q else .derived (remapSelect lvl j i d pairs q)
  | .lateral q => .lateral (remapSelect lvl j i (d + 1) pairs q)
  | .unnest e => .unnest (remapExpr lvl j i d pairs e)
  | .recTrail et near far eid tt tk tc md srcKey srcCols priorIds keyFilters =>
    .recTrail et near far eid tt tk tc md
      (remapExprs lvl j i d pairs srcKey)
      (remapNamedExprs lvl j i d pairs srcCols)
      (remapExprLists lvl j i d pairs priorIds)
      (remapKeyFilters lvl j i d pairs keyFilters)
  | .magicRecTrail seed et near far eid tt tk tc md keyFilters =>
    if d == lvl then .magicRecTrail seed et near far eid tt tk tc md keyFilters
    else .magicRecTrail (remapSelect lvl j i d pairs seed) et near far eid tt tk tc md
      (remapKeyFilters lvl j i (d - 1) pairs keyFilters)

def remapItems (lvl j i d : Nat) (pairs : List (String × String)) : List Item → List Item
  | [] => []
  | it :: rest => remapItem lvl j i d pairs it :: remapItems lvl j i d pairs rest

def remapFrom (lvl j i d : Nat) (pairs : List (String × String)) : From → From
  | .item it => .item (remapItem lvl j i d pairs it)
  | .leftJoin its on => .leftJoin (remapItems lvl j i d pairs its) (remapExpr lvl j i d pairs on)

def remapFroms (lvl j i d : Nat) (pairs : List (String × String)) : List From → List From
  | [] => []
  | f :: rest => remapFrom lvl j i d pairs f :: remapFroms lvl j i d pairs rest

def remapOptExprs (lvl j i d : Nat) (pairs : List (String × String)) : Option (List Expr) → Option (List Expr)
  | none => none
  | some es => some (remapExprs lvl j i d pairs es)

def remapSelect (lvl j i d : Nat) (pairs : List (String × String)) : Select → Select
  | .mk dis items froms filter gb ob off lim =>
    if d == lvl then .mk dis items froms filter gb ob off lim
    else
      .mk dis (remapOutItems lvl j i d pairs items) (remapFroms lvl j i d pairs froms)
        (remapExprs lvl j i d pairs filter) (remapOptExprs lvl j i d pairs gb) ob off lim
  | .unionAll ns a b =>
    .unionAll ns (remapSelect lvl j i d pairs a) (remapSelect lvl j i d pairs b)
end

private theorem remapOutItems_names (lvl j i d : Nat) (pairs : List (String × String)) :
    ∀ its : List (Expr × String), (remapOutItems lvl j i d pairs its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [remapOutItems, remapOutItems_names lvl j i d pairs rest]

private theorem remapItems_length (lvl j i d : Nat) (pairs : List (String × String)) :
    ∀ its : List Item, (remapItems lvl j i d pairs its).length = its.length
  | [] => rfl
  | _ :: rest => by simp [remapItems, remapItems_length lvl j i d pairs rest]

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

private theorem lookupCol_remap (db : Tables α) {lvl j i d : Nat} {pairs : List (String × String)}
    {S1 S2 : Stack α} (hs : StackRemap lvl j i pairs S1 S2) (grp : List (Level α))
    (l p : Nat) (c : String)
    (hok : (!(l == lvl && p == j) || (pairs.map Prod.fst).contains c) = true) :
    evalExpr db S2 grp (remapExpr lvl j i d pairs (.col l p c)) = lookupCol S1 l p c := by
  obtain ⟨hlen, hne, hlvl⟩ := hs
  by_cases hl : l = lvl
  · subst hl
    simp only [remapExpr, beq_self_eq_true, ↓reduceIte]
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
        simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at hok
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
  · simp only [remapExpr, beq_iff_eq, hl, ↓reduceIte, evalExpr, lookupCol, hne l hl]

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

private theorem holdsAll_eq_evalValues (db : Tables α) (S : Stack α) :
    ∀ es : List Expr, holdsAll db S es = (evalValues db S [] es).all isTrue
  | [] => rfl
  | e :: rest => by simp [holdsAll, evalValues, holdsAll_eq_evalValues db S rest]

private theorem evalKeys_eq_evalValues (db : Tables α) (S : Stack α) :
    ∀ es : List Expr, evalKeys db S es = evalValues db S [] es
  | [] => rfl
  | e :: rest => by simp [evalKeys, evalValues, evalKeys_eq_evalValues db S rest]

/-! ## Mutual evaluation preservation under `remap` -/

mutual
private theorem remapExpr_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (e : Expr) (d : Nat) (S1 S2 : Stack α) (grp1 grp2 : List (Level α)),
      S1.length = d + 1 → lvl ≤ d →
      StackRemap lvl j i pairs S1 S2 →
      Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) grp1 grp2 →
      onlyKeyExpr lvl j d (pairs.map Prod.fst) e = true →
      evalExpr db S2 grp2 (remapExpr lvl j i d pairs e) = evalExpr db S1 grp1 e
  | .col l p c, d, S1, S2, grp1, grp2, _, _, hs, _, hok =>
    lookupCol_remap db hs grp2 l p c hok
  | .lit _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .countStar, _, _, _, grp1, grp2, _, _, _, hgrp, _ => by
    have hlen_grp : ∀ {β γ : Type} {R : β → γ → Prop} {xs : List β} {ys : List γ},
        Forall2 R xs ys → xs.length = ys.length := by
      intro β γ R xs ys h; induction h with | nil => rfl | cons _ _ ih => simp [ih]
    simp only [remapExpr, evalExpr, hlen_grp hgrp]
  | .cmp op a b, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExpr, Bool.and_eq_true] at hok
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExpr_eval db lvl j i pairs b d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]
  | .arith op a b, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExpr, Bool.and_eq_true] at hok
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExpr_eval db lvl j i pairs b d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]
  | .and a b, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExpr, Bool.and_eq_true] at hok
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExpr_eval db lvl j i pairs b d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]
  | .or a b, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExpr, Bool.and_eq_true] at hok
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExpr_eval db lvl j i pairs b d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]
  | .not a, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok]
  | .isNull a, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok]
  | .isNotNull a, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok]
  | .caseWhen arms els, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExpr, Bool.and_eq_true] at hok
    simp only [remapExpr, evalExpr,
      remapArms_eval db lvl j i pairs arms d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExpr_eval db lvl j i pairs els d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]
  | .size a, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok]
  | .abs a, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok]
  | .strPred op a b, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExpr, Bool.and_eq_true] at hok
    simp only [remapExpr, evalExpr,
      remapExpr_eval db lvl j i pairs a d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExpr_eval db lvl j i pairs b d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]
  | .fn n args, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr,
      remapExprs_eval db lvl j i pairs args d S1 S2 grp1 grp2 hlen hle hs hgrp hok]
  | .array args, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr,
      remapExprs_eval db lvl j i pairs args d S1 S2 grp1 grp2 hlen hle hs hgrp hok]
  | .agg fn a, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [remapExpr, evalExpr]
    congr 1
    have hmap : ∀ g1 g2,
        Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) g1 g2 →
        g2.map (fun lv => evalExpr db (S2.dropLast ++ [lv]) [] (remapExpr lvl j i d pairs a)) =
        g1.map (fun lv => evalExpr db (S1.dropLast ++ [lv]) [] a) := by
      intro g1 g2 hg
      induction hg with
      | nil => rfl
      | cons h1 _ ih =>
        simp only [List.map_cons, ih]
        congr 1
        exact remapExpr_eval db lvl j i pairs a d (S1.dropLast ++ [_]) (S2.dropLast ++ [_]) [] []
          (by simp [hlen]) hle h1 Forall2.nil hok
    exact hmap grp1 grp2 hgrp
  | .exists q, d, S1, S2, _, _, hlen, hle, hs, _, hok => by
    simp only [remapExpr, evalExpr,
      remapSelect_eval db lvl j i pairs q (d + 1) S1 S2 hlen (by omega) hs hok]
  | .sub q, d, S1, S2, _, _, hlen, hle, hs, _, hok => by
    simp only [remapExpr, evalExpr,
      remapSelect_eval db lvl j i pairs q (d + 1) S1 S2 hlen (by omega) hs hok]

private theorem remapArms_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (arms : List (Expr × Expr)) (d : Nat) (S1 S2 : Stack α) (grp1 grp2 : List (Level α)),
      S1.length = d + 1 → lvl ≤ d →
      StackRemap lvl j i pairs S1 S2 →
      Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) grp1 grp2 →
      onlyKeyArms lvl j d (pairs.map Prod.fst) arms = true →
      evalArms db S2 grp2 (remapArms lvl j i d pairs arms) = evalArms db S1 grp1 arms
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (c, v) :: rest, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyArms, Bool.and_eq_true] at hok
    simp only [remapArms, evalArms,
      remapExpr_eval db lvl j i pairs c d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1.1,
      remapExpr_eval db lvl j i pairs v d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1.2,
      remapArms_eval db lvl j i pairs rest d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]

private theorem remapExprs_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (es : List Expr) (d : Nat) (S1 S2 : Stack α) (grp1 grp2 : List (Level α)),
      S1.length = d + 1 → lvl ≤ d →
      StackRemap lvl j i pairs S1 S2 →
      Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) grp1 grp2 →
      onlyKeyExprs lvl j d (pairs.map Prod.fst) es = true →
      evalValues db S2 grp2 (remapExprs lvl j i d pairs es) = evalValues db S1 grp1 es
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | e :: rest, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExprs, Bool.and_eq_true] at hok
    simp only [remapExprs, evalValues,
      remapExpr_eval db lvl j i pairs e d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExprs_eval db lvl j i pairs rest d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]

private theorem remapNamedExprs_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (es : List (String × Expr)) (d : Nat) (S1 S2 : Stack α) (grp1 grp2 : List (Level α)),
      S1.length = d + 1 → lvl ≤ d →
      StackRemap lvl j i pairs S1 S2 →
      Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) grp1 grp2 →
      onlyKeyNamedExprs lvl j d (pairs.map Prod.fst) es = true →
      evalNamedExprs db S2 grp2 (remapNamedExprs lvl j i d pairs es) = evalNamedExprs db S1 grp1 es
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (n, e) :: rest, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyNamedExprs, Bool.and_eq_true] at hok
    simp only [remapNamedExprs, evalNamedExprs,
      remapExpr_eval db lvl j i pairs e d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapNamedExprs_eval db lvl j i pairs rest d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]

private theorem remapExprLists_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (ess : List (List Expr)) (d : Nat) (S1 S2 : Stack α) (grp1 grp2 : List (Level α)),
      S1.length = d + 1 → lvl ≤ d →
      StackRemap lvl j i pairs S1 S2 →
      Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) grp1 grp2 →
      onlyKeyExprLists lvl j d (pairs.map Prod.fst) ess = true →
      evalValueLists db S2 grp2 (remapExprLists lvl j i d pairs ess) = evalValueLists db S1 grp1 ess
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | es :: rest, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyExprLists, Bool.and_eq_true] at hok
    simp only [remapExprLists, evalValueLists,
      remapExprs_eval db lvl j i pairs es d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapExprLists_eval db lvl j i pairs rest d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]

private theorem remapKeyFilters_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (kfs : List (Nat × Expr)) (d : Nat) (S1 S2 : Stack α) (grp1 grp2 : List (Level α)),
      S1.length = d + 1 → lvl ≤ d →
      StackRemap lvl j i pairs S1 S2 →
      Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) grp1 grp2 →
      onlyKeyKeyFilters lvl j d (pairs.map Prod.fst) kfs = true →
      evalKeyFilters db S2 grp2 (remapKeyFilters lvl j i d pairs kfs) = evalKeyFilters db S1 grp1 kfs
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (k, e) :: rest, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyKeyFilters, Bool.and_eq_true] at hok
    simp only [remapKeyFilters, evalKeyFilters,
      remapExpr_eval db lvl j i pairs e d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapKeyFilters_eval db lvl j i pairs rest d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]

private theorem remapOutItems_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (its : List (Expr × String)) (d : Nat) (S1 S2 : Stack α) (grp1 grp2 : List (Level α)),
      S1.length = d + 1 → lvl ≤ d →
      StackRemap lvl j i pairs S1 S2 →
      Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S1.dropLast ++ [lv1]) (S2.dropLast ++ [lv2])) grp1 grp2 →
      onlyKeyOutItems lvl j d (pairs.map Prod.fst) its = true →
      evalItems db S2 grp2 (remapOutItems lvl j i d pairs its) = evalItems db S1 grp1 its
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (e, n) :: rest, d, S1, S2, grp1, grp2, hlen, hle, hs, hgrp, hok => by
    simp only [onlyKeyOutItems, Bool.and_eq_true] at hok
    simp only [remapOutItems, evalItems,
      remapExpr_eval db lvl j i pairs e d S1 S2 grp1 grp2 hlen hle hs hgrp hok.1,
      remapOutItems_eval db lvl j i pairs rest d S1 S2 grp1 grp2 hlen hle hs hgrp hok.2]

private theorem remapItem_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (it : Item) (d : Nat) (S1 S2 : Stack α) (lv1 lv2 : Level α),
      S1.length = d → lvl ≤ d →
      (d = lvl → S1 = S2) →
      (lvl < d → StackRemap lvl j i pairs S1 S2) →
      StackRemap lvl j i pairs (S1 ++ [lv1]) (S2 ++ [lv2]) →
      onlyKeyItem lvl j d (pairs.map Prod.fst) it = true →
      evalItem db S2 lv2 (remapItem lvl j i d pairs it) = evalItem db S1 lv1 it
  | .table _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .derived q, d, S1, S2, _, _, hlen, hle, heq, hlt, _, hok => by
    by_cases hd : d = lvl
    · simp only [remapItem, beq_iff_eq, hd, ↓reduceIte, evalItem, heq hd]
    · simp only [onlyKeyItem, beq_iff_eq, hd, ↓reduceIte] at hok
      simp only [remapItem, beq_iff_eq, hd, ↓reduceIte, evalItem]
      have hgt : lvl < d := by omega
      rw [remapSelect_eval db lvl j i pairs q d S1 S2 hlen hgt (hlt hgt) hok]
  | .lateral q, d, S1, S2, lv1, lv2, hlen, hle, _, _, hs, hok => by
    simp only [remapItem, evalItem]
    rw [remapSelect_eval db lvl j i pairs q (d + 1) (S1 ++ [lv1]) (S2 ++ [lv2])
      (by simp [hlen]) (by omega) hs hok]
  | .unnest e, d, S1, S2, lv1, lv2, hlen, hle, _, _, hs, hok => by
    simp only [remapItem, evalItem]
    rw [remapExpr_eval db lvl j i pairs e d (S1 ++ [lv1]) (S2 ++ [lv2]) [] []
      (by simp [hlen]) hle hs Forall2.nil hok]
  | .recTrail et near far eid tt tk tc md sk sc prior kf, d, S1, S2, lv1, lv2, hlen, hle, _, _, hs, hok => by
    simp only [onlyKeyItem, Bool.and_eq_true] at hok
    simp only [remapItem, evalItem,
      remapExprs_eval db lvl j i pairs sk d (S1 ++ [lv1]) (S2 ++ [lv2]) [] [] (by simp [hlen]) hle hs Forall2.nil hok.1.1.1,
      remapNamedExprs_eval db lvl j i pairs sc d (S1 ++ [lv1]) (S2 ++ [lv2]) [] [] (by simp [hlen]) hle hs Forall2.nil hok.1.1.2,
      remapExprLists_eval db lvl j i pairs prior d (S1 ++ [lv1]) (S2 ++ [lv2]) [] [] (by simp [hlen]) hle hs Forall2.nil hok.1.2,
      remapKeyFilters_eval db lvl j i pairs kf d (S1 ++ [lv1]) (S2 ++ [lv2]) [] [] (by simp [hlen]) hle hs Forall2.nil hok.2]
  | .magicRecTrail seed et near far eid tt tk tc md kf, d, S1, S2, _, _, hlen, hle, heq, hlt, _, hok => by
    by_cases hd : d = lvl
    · simp only [remapItem, beq_iff_eq, hd, ↓reduceIte, evalItem, heq hd]
    · simp only [onlyKeyItem, beq_iff_eq, hd, ↓reduceIte, Bool.and_eq_true] at hok
      simp only [remapItem, beq_iff_eq, hd, ↓reduceIte, evalItem]
      have hgt : lvl < d := by omega
      have hS := hlt hgt
      have hseed := remapSelect_eval db lvl j i pairs seed d S1 S2 hlen hgt hS hok.1
      have hkf : evalKeyFilters db S2 [] (remapKeyFilters lvl j i (d - 1) pairs kf) = evalKeyFilters db S1 [] kf :=
        remapKeyFilters_eval db lvl j i pairs kf (d - 1) S1 S2 [] [] (by omega) (by omega) hS Forall2.nil hok.2
      rw [hseed, hkf]

private theorem remapItems_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (its : List Item) (d : Nat) (S1 S2 : Stack α) (lv1 lv2 : Level α),
      S1.length = d → lvl ≤ d →
      (d = lvl → S1 = S2) →
      (lvl < d → StackRemap lvl j i pairs S1 S2) →
      (d = lvl → lv1 ≠ []) →
      StackRemap lvl j i pairs (S1 ++ [lv1]) (S2 ++ [lv2]) →
      onlyKeyItems lvl j d (pairs.map Prod.fst) its = true →
      (crossItems db S2 (remapItems lvl j i d pairs its) [lv2]).map (fun r => r.drop lv2.length) =
        (crossItems db S1 its [lv1]).map (fun r => r.drop lv1.length)
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp [remapItems, crossItems]
  | it :: rest, d, S1, S2, lv1, lv2, hlen, hle, heq, hlt, hne_nil, hs, hok => by
    simp only [onlyKeyItems, Bool.and_eq_true] at hok
    simp only [remapItems, crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hit := remapItem_eval db lvl j i pairs it d S1 S2 lv1 lv2 hlen hle heq hlt hs hok.1
    rw [hit]
    have hdist : ∀ (S : Stack α) (is : List Item) (xs : List (Level α)),
        crossItems db S is xs = xs.flatMap (fun x => crossItems db S is [x]) := by
      intro S is
      induction is with
      | nil => intro xs; simp [crossItems]
      | cons i0 is0 ih =>
        intro xs
        simp only [crossItems]
        rw [ih, List.flatMap_assoc]
        congr 1; funext x
        rw [ih]; simp [crossItems]
    rw [hdist S2 _ _, hdist S1 _ _, List.map_flatMap, List.map_flatMap, List.flatMap_map, List.flatMap_map]
    congr 1; funext row
    have hs' : StackRemap lvl j i pairs (S1 ++ [lv1 ++ [row]]) (S2 ++ [lv2 ++ [row]]) :=
      hs.extend_top [row] (fun h => hne_nil (by omega))
    have ih := remapItems_eval db lvl j i pairs rest d S1 S2 (lv1 ++ [row]) (lv2 ++ [row])
      hlen hle heq hlt (fun _ => by simp) hs' hok.2
    have hdrop1 : ∀ r ∈ crossItems db S1 rest [lv1 ++ [row]],
        r.drop lv1.length = row :: r.drop (lv1 ++ [row]).length := by
      intro r hr
      obtain ⟨ext, rfl⟩ := crossItems_append rest (lv1 ++ [row]) r hr
      simp [List.append_assoc]
    have hdrop2 : ∀ r ∈ crossItems db S2 (remapItems lvl j i d pairs rest) [lv2 ++ [row]],
        r.drop lv2.length = row :: r.drop (lv2 ++ [row]).length := by
      intro r hr
      obtain ⟨ext, rfl⟩ := crossItems_append (remapItems lvl j i d pairs rest) (lv2 ++ [row]) r hr
      simp [List.append_assoc]
    rw [List.map_congr_left hdrop2, List.map_congr_left hdrop1]
    have hm1 : (crossItems db S1 rest [lv1 ++ [row]]).map (fun r => row :: r.drop (lv1 ++ [row]).length) =
        ((crossItems db S1 rest [lv1 ++ [row]]).map (fun r => r.drop (lv1 ++ [row]).length)).map (row :: ·) := by
      simp [List.map_map]
    have hm2 : (crossItems db S2 (remapItems lvl j i d pairs rest) [lv2 ++ [row]]).map
        (fun r => row :: r.drop (lv2 ++ [row]).length) =
        ((crossItems db S2 (remapItems lvl j i d pairs rest) [lv2 ++ [row]]).map
          (fun r => r.drop (lv2 ++ [row]).length)).map (row :: ·) := by
      simp [List.map_map]
    rw [hm1, hm2, ih]

private theorem remapFroms_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (fs : List From) (d : Nat) (S1 S2 : Stack α) (acc : List (Level α)),
      S1.length = d → lvl < d →
      StackRemap lvl j i pairs S1 S2 →
      onlyKeyFroms lvl j d (pairs.map Prod.fst) fs = true →
      evalFroms db S2 (remapFroms lvl j i d pairs fs) acc = evalFroms db S1 fs acc
  | [], _, _, _, _, _, _, _, _ => rfl
  | .item it :: rest, d, S1, S2, acc, hlen, hlt, hs, hf => by
    have hne : d ≠ lvl := by omega
    simp only [onlyKeyFroms, onlyKeyFrom, Bool.and_eq_true] at hf
    simp only [remapFroms, remapFrom, evalFroms]
    have hstep :
        acc.flatMap (fun lv => (evalItem db S2 lv (remapItem lvl j i d pairs it)).map (fun row => lv ++ [row])) =
        acc.flatMap (fun lv => (evalItem db S1 lv it).map (fun row => lv ++ [row])) := by
      congr 1; funext lv
      rw [remapItem_eval db lvl j i pairs it d S1 S2 lv lv hlen (by omega)
        (fun h => absurd h hne) (fun _ => hs) (hs.push (by omega) lv) hf.1]
    rw [hstep]
    exact remapFroms_eval db lvl j i pairs rest d S1 S2 _ hlen hlt hs hf.2
  | .leftJoin its on :: rest, d, S1, S2, acc, hlen, hlt, hs, hf => by
    have hne : d ≠ lvl := by omega
    simp only [onlyKeyFroms, onlyKeyFrom, Bool.and_eq_true] at hf
    simp only [remapFroms, remapFrom, evalFroms]
    have hstep :
        acc.flatMap (fun lv =>
          let ms := (crossItems db S2 (remapItems lvl j i d pairs its) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S2 ++ [lv']) [] (remapExpr lvl j i d pairs on))
          if ms.isEmpty then [lv ++ (remapItems lvl j i d pairs its).map fun _ => nullRow] else ms) =
        acc.flatMap (fun lv =>
          let ms := (crossItems db S1 its [lv]).filter fun lv' =>
            isTrue (evalExpr db (S1 ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ its.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      have hcross := remapItems_eval db lvl j i pairs its d S1 S2 lv lv hlen (by omega)
        (fun h => absurd h hne) (fun _ => hs) (fun h => absurd h hne) (hs.push (by omega) lv) hf.1.1
      have hcross_eq : crossItems db S2 (remapItems lvl j i d pairs its) [lv] =
          crossItems db S1 its [lv] := by
        have hmap1 : (crossItems db S1 its [lv]).map (fun r => lv ++ r.drop lv.length) =
            crossItems db S1 its [lv] := by
          have := List.map_congr_left (l := crossItems db S1 its [lv])
            (f := fun r => lv ++ r.drop lv.length) (g := id)
            (fun r hr => by obtain ⟨ext, rfl⟩ := crossItems_append its lv r hr; simp)
          simpa using this
        have hmap2 : (crossItems db S2 (remapItems lvl j i d pairs its) [lv]).map
            (fun r => lv ++ r.drop lv.length) =
            crossItems db S2 (remapItems lvl j i d pairs its) [lv] := by
          have := List.map_congr_left (l := crossItems db S2 (remapItems lvl j i d pairs its) [lv])
            (f := fun r => lv ++ r.drop lv.length) (g := id)
            (fun r hr => by obtain ⟨ext, rfl⟩ := crossItems_append (remapItems lvl j i d pairs its) lv r hr; simp)
          simpa using this
        rw [← hmap2, ← hmap1]
        have hm1 : (crossItems db S1 its [lv]).map (fun r => lv ++ r.drop lv.length) =
            ((crossItems db S1 its [lv]).map (fun r => r.drop lv.length)).map (lv ++ ·) := by
          simp [List.map_map]
        have hm2 : (crossItems db S2 (remapItems lvl j i d pairs its) [lv]).map
            (fun r => lv ++ r.drop lv.length) =
            ((crossItems db S2 (remapItems lvl j i d pairs its) [lv]).map
              (fun r => r.drop lv.length)).map (lv ++ ·) := by
          simp [List.map_map]
        rw [hm1, hm2, hcross]
      rw [hcross_eq]
      have hlen_its : (remapItems lvl j i d pairs its).map (fun _ => (nullRow : Row α)) =
          its.map (fun _ => (nullRow : Row α)) := by
        have : ∀ l : List Item, (remapItems lvl j i d pairs l).map (fun _ => (nullRow : Row α)) =
            l.map (fun _ => (nullRow : Row α)) := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ih2 => simp [remapItems, ih2]
        exact this its
      rw [hlen_its]
      have hfilt :
          (crossItems db S1 its [lv]).filter (fun lv' =>
            isTrue (evalExpr db (S2 ++ [lv']) [] (remapExpr lvl j i d pairs on))) =
          (crossItems db S1 its [lv]).filter (fun lv' =>
            isTrue (evalExpr db (S1 ++ [lv']) [] on)) := by
        apply List.filter_congr
        intro lv' _
        rw [remapExpr_eval db lvl j i pairs on d (S1 ++ [lv']) (S2 ++ [lv']) [] []
          (by simp [hlen]) (by omega) (hs.push (by omega) lv') Forall2.nil hf.1.2]
      rw [hfilt]
    rw [hstep]
    exact remapFroms_eval db lvl j i pairs rest d S1 S2 _ hlen hlt hs hf.2

private theorem remapSelect_eval (db : Tables α) (lvl j i : Nat) (pairs : List (String × String)) :
    ∀ (q : Select) (d : Nat) (S1 S2 : Stack α),
      S1.length = d → lvl < d →
      StackRemap lvl j i pairs S1 S2 →
      onlyKeySelect lvl j d (pairs.map Prod.fst) q = true →
      evalSelect db S2 (remapSelect lvl j i d pairs q) = evalSelect db S1 q
  | .unionAll ns a b, d, S1, S2, hlen, hlt, hs, hok => by
    simp only [onlyKeySelect, Bool.and_eq_true] at hok
    simp only [remapSelect, evalSelect,
      remapSelect_eval db lvl j i pairs a d S1 S2 hlen hlt hs hok.1,
      remapSelect_eval db lvl j i pairs b d S1 S2 hlen hlt hs hok.2]
  | .mk dis items froms filter gb ob off lim, d, S1, S2, hlen, hlt, hs, hok => by
    have hne : d ≠ lvl := by omega
    simp only [onlyKeySelect, beq_iff_eq, hne, ↓reduceIte, Bool.and_eq_true] at hok
    rw [remapSelect, if_neg (by simp [hne])]
    unfold evalSelect
    rw [remapFroms_eval db lvl j i pairs froms d S1 S2 [[]] hlen hlt hs hok.1.1.2]
    have hkept :
        (evalFroms db S1 froms [[]]).filter (fun lv => holdsAll db (S2 ++ [lv]) (remapExprs lvl j i d pairs filter)) =
        (evalFroms db S1 froms [[]]).filter (fun lv => holdsAll db (S1 ++ [lv]) filter) := by
      apply List.filter_congr; intro lv _
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
        remapExprs_eval db lvl j i pairs filter d (S1 ++ [lv]) (S2 ++ [lv]) [] []
          (by simp [hlen]) (by omega) (hs.push (by omega) lv) Forall2.nil hok.1.2]
    rw [hkept]
    have hout : ∀ (gs : List (Level α × List (Level α))),
        gs.map (fun p => evalItems db (S2 ++ [p.1]) p.2 (remapOutItems lvl j i d pairs items)) =
        gs.map (fun p => evalItems db (S1 ++ [p.1]) p.2 items) := by
      intro gs
      apply List.map_congr_left
      intro p _
      have hfor : ∀ l : List (Level α),
          Forall2
            (fun lv1 lv2 => StackRemap lvl j i pairs ((S1 ++ [p.1]).dropLast ++ [lv1]) ((S2 ++ [p.1]).dropLast ++ [lv2]))
            l l := by
        intro l
        induction l with
        | nil => exact Forall2.nil
        | cons x xs ih =>
          refine Forall2.cons ?_ ih
          simp only [List.dropLast_concat]
          exact hs.push (by omega) x
      exact remapOutItems_eval db lvl j i pairs items d (S1 ++ [p.1]) (S2 ++ [p.1]) p.2 p.2
        (by simp [hlen]) (by omega) (hs.push (by omega) p.1) (hfor p.2) hok.1.1.1
    have hok2 := hok.2
    clear hok
    cases gb with
    | none => simp only [remapOptExprs, hout]
    | some ks =>
      cases ks with
      | nil => simp only [remapOptExprs, remapExprs, hout]
      | cons k rest =>
        have hfn : (fun lv => evalKeys db (S2 ++ [lv]) (remapExpr lvl j i d pairs k :: remapExprs lvl j i d pairs rest)) =
            (fun lv => evalKeys db (S1 ++ [lv]) (k :: rest)) := by
          funext lv
          change evalKeys db (S2 ++ [lv]) (remapExprs lvl j i d pairs (k :: rest)) = evalKeys db (S1 ++ [lv]) (k :: rest)
          rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues,
            remapExprs_eval db lvl j i pairs (k :: rest) d (S1 ++ [lv]) (S2 ++ [lv]) [] []
              (by simp [hlen]) (by omega) (hs.push (by omega) lv) Forall2.nil hok2]
        simp only [remapOptExprs, remapExprs, hfn, hout]
end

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
           onlyKeyOutItems lvl j lvl pks items &&
           onlyKeyFroms lvl j lvl pks post &&
           onlyKeyExprs lvl j lvl pks filter &&
           onlyKeyOptExprs lvl j lvl pks gb then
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
        (remapOutItems lvl j i lvl pairs items)
        (pre ++ remapFroms lvl j i lvl pairs post)
        (remapExprs lvl j i lvl pairs filter)
        (remapOptExprs lvl j i lvl pairs gb)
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

mutual
def joinElimExpr (m : Mapping) (lvl : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (joinElimExpr m lvl a) (joinElimExpr m lvl b)
  | .arith op a b => .arith op (joinElimExpr m lvl a) (joinElimExpr m lvl b)
  | .and a b => .and (joinElimExpr m lvl a) (joinElimExpr m lvl b)
  | .or a b => .or (joinElimExpr m lvl a) (joinElimExpr m lvl b)
  | .not a => .not (joinElimExpr m lvl a)
  | .isNull a => .isNull (joinElimExpr m lvl a)
  | .isNotNull a => .isNotNull (joinElimExpr m lvl a)
  | .caseWhen arms els => .caseWhen (joinElimArms m lvl arms) (joinElimExpr m lvl els)
  | .size a => .size (joinElimExpr m lvl a)
  | .abs a => .abs (joinElimExpr m lvl a)
  | .strPred op a b => .strPred op (joinElimExpr m lvl a) (joinElimExpr m lvl b)
  | .fn n args => .fn n (joinElimExprs m lvl args)
  | .agg fn a => .agg fn (joinElimExpr m lvl a)
  | .exists q => .exists (joinElimSelect m (lvl + 1) q)
  | .sub q => .sub (joinElimSelect m (lvl + 1) q)
  | .array args => .array (joinElimExprs m lvl args)

def joinElimArms (m : Mapping) (lvl : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (joinElimExpr m lvl c, joinElimExpr m lvl v) :: joinElimArms m lvl rest

def joinElimExprs (m : Mapping) (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => joinElimExpr m lvl e :: joinElimExprs m lvl rest

def joinElimNamedExprs (m : Mapping) (lvl : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, joinElimExpr m lvl e) :: joinElimNamedExprs m lvl rest

def joinElimExprLists (m : Mapping) (lvl : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | es :: rest => joinElimExprs m lvl es :: joinElimExprLists m lvl rest

def joinElimKeyFilters (m : Mapping) (lvl : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (k, e) :: rest => (k, joinElimExpr m lvl e) :: joinElimKeyFilters m lvl rest

def joinElimOutItems (m : Mapping) (lvl : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (joinElimExpr m lvl e, n) :: joinElimOutItems m lvl rest

def joinElimItem (m : Mapping) (lvl : Nat) : Item → Item
  | .table n => .table n
  | .derived q => .derived (joinElimSelect m lvl q)
  | .lateral q => .lateral (joinElimSelect m (lvl + 1) q)
  | .unnest e => .unnest (joinElimExpr m lvl e)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (joinElimExprs m lvl sk) (joinElimNamedExprs m lvl sc)
      (joinElimExprLists m lvl prior) (joinElimKeyFilters m lvl kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (joinElimSelect m lvl seed) et near far eid tt tk tc md kf

def joinElimItems (m : Mapping) (lvl : Nat) : List Item → List Item
  | [] => []
  | it :: rest => joinElimItem m lvl it :: joinElimItems m lvl rest

def joinElimFrom (m : Mapping) (lvl : Nat) : From → From
  | .item it => .item (joinElimItem m lvl it)
  | .leftJoin its on => .leftJoin (joinElimItems m lvl its) (joinElimExpr m lvl on)

def joinElimFroms (m : Mapping) (lvl : Nat) : List From → List From
  | [] => []
  | f :: rest => joinElimFrom m lvl f :: joinElimFroms m lvl rest

def joinElimOptExprs (m : Mapping) (lvl : Nat) : Option (List Expr) → Option (List Expr)
  | none => none
  | some es => some (joinElimExprs m lvl es)

def joinElimSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk dis items froms filter gb ob off lim =>
    let q1 := Select.mk dis (joinElimOutItems m lvl items) (joinElimFroms m lvl froms)
      (joinElimExprs m lvl filter) (joinElimOptExprs m lvl gb) ob off lim
    elimSelectLoop m lvl froms.length q1
  | .unionAll ns a b => .unionAll ns (joinElimSelect m lvl a) (joinElimSelect m lvl b)
end

/-- Certified PK-FK join elimination on a full SQL query. -/
def joinElim (m : Mapping) (q : Query) : Query := joinElimSelect m 0 q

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
      simp [Select.outputNames, remapOutItems_names]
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

private theorem joinElimOutItems_names (m : Mapping) (lvl : Nat) :
    ∀ its : List (Expr × String), (joinElimOutItems m lvl its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [joinElimOutItems, joinElimOutItems_names m lvl rest]

theorem joinElimSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (joinElimSelect m lvl q).outputNames = q.outputNames
  | .mk .. => by
    rw [joinElimSelect, elimSelectLoop_outputNames]
    simp [Select.outputNames, joinElimOutItems_names]
  | .unionAll .. => by simp [joinElimSelect, Select.outputNames]

theorem joinElim_outputNames (m : Mapping) (q : Query) :
    (joinElim m q).outputNames = q.outputNames :=
  joinElimSelect_outputNames m 0 q

/-! ## Soundness of PK-FK join elimination -/

section
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalFroms_append (db : Tables α) (S : Stack α) :
    ∀ (fs1 fs2 : List From) (acc : List (Level α)),
      evalFroms db S (fs1 ++ fs2) acc = evalFroms db S fs2 (evalFroms db S fs1 acc)
  | [], _, _ => rfl
  | .item i :: rest, fs2, acc => by
    simp only [List.cons_append, evalFroms]
    exact evalFroms_append db S rest fs2 _
  | .leftJoin is on :: rest, fs2, acc => by
    simp only [List.cons_append, evalFroms]
    exact evalFroms_append db S rest fs2 _

private theorem evalFroms_flatMap (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S fs acc = acc.flatMap (fun lv => evalFroms db S fs [lv])
  | [], acc => by simp [evalFroms]
  | .item i :: rest, acc => by
    simp only [evalFroms]
    rw [evalFroms_flatMap db S rest, List.flatMap_assoc]
    congr 1; funext lv
    rw [evalFroms_flatMap db S rest]
    simp [evalFroms]
  | .leftJoin is on :: rest, acc => by
    simp only [evalFroms]
    rw [evalFroms_flatMap db S rest, List.flatMap_assoc]
    congr 1; funext lv
    rw [evalFroms_flatMap db S rest]
    simp [evalFroms]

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
        onlyKeyOutItems lvl (fromsWidth pre) lvl (pairs.map Prod.fst) items = true ∧
        onlyKeyFroms lvl (fromsWidth pre) lvl (pairs.map Prod.fst) post = true ∧
        onlyKeyExprs lvl (fromsWidth pre) lvl (pairs.map Prod.fst) filter = true ∧
        onlyKeyOptExprs lvl (fromsWidth pre) lvl (pairs.map Prod.fst) gb = true := by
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
               onlyKeyOutItems lvl (fromsWidth pre0) lvl (pairs.map Prod.fst) items &&
               onlyKeyFroms lvl (fromsWidth pre0) lvl (pairs.map Prod.fst) post0 &&
               onlyKeyExprs lvl (fromsWidth pre0) lvl (pairs.map Prod.fst) filter &&
               onlyKeyOptExprs lvl (fromsWidth pre0) lvl (pairs.map Prod.fst) gb then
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
  | [], _, _ => by simp [remapFroms, evalFroms]
  | .item it0 :: r0, ext0, hf0 => by
    simp only [onlyKeyFroms, onlyKeyFrom, Bool.and_eq_true] at hf0
    simp only [remapFroms, remapFrom, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hs0 : StackRemap lvl j i pairs (S ++ [pre ++ [nr] ++ ext0]) (S ++ [pre ++ ext0]) :=
      StackRemap.append_at hS hpre hij her hkv
    have hit0 := remapItem_eval db lvl j i pairs it0 lvl S S (pre ++ [nr] ++ ext0) (pre ++ ext0)
      hS (Nat.le_refl _) (fun _ => rfl) (fun h => absurd h (Nat.lt_irrefl _)) hs0 hf0.1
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
    simp only [onlyKeyFroms, onlyKeyFrom, Bool.and_eq_true] at hf0
    simp only [remapFroms, remapFrom, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hs0 : StackRemap lvl j i pairs (S ++ [pre ++ [nr] ++ ext0]) (S ++ [pre ++ ext0]) :=
      StackRemap.append_at hS hpre hij her hkv
    have hcross := remapItems_eval db lvl j i pairs its0 lvl S S (pre ++ [nr] ++ ext0) (pre ++ ext0)
      hS (Nat.le_refl _) (fun _ => rfl) (fun h => absurd h (Nat.lt_irrefl _)) (fun _ => by simp) hs0 hf0.1.1
    have hfilt :
        ((crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i lvl pairs on0))).map (fun r => r.drop (pre ++ ext0).length) =
        ((crossItems db S its0 [pre ++ [nr] ++ ext0]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on0)).map (fun r => r.drop (pre ++ [nr] ++ ext0).length) := by
      have h1 : ∀ r ∈ crossItems db S its0 [pre ++ [nr] ++ ext0],
          isTrue (evalExpr db (S ++ [r]) [] on0) =
          isTrue (evalExpr db (S ++ [pre ++ [nr] ++ ext0 ++ r.drop (pre ++ [nr] ++ ext0).length]) [] on0) := by
        intro r hr; obtain ⟨e1, rfl⟩ := crossItems_append its0 _ r hr; simp
      have h2 : ∀ r ∈ crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0],
          isTrue (evalExpr db (S ++ [r]) [] (remapExpr lvl j i lvl pairs on0)) =
          isTrue (evalExpr db (S ++ [pre ++ [nr] ++ ext0 ++ r.drop (pre ++ ext0).length]) [] on0) := by
        intro r hr
        obtain ⟨e1, rfl⟩ := crossItems_append (remapItems lvl j i lvl pairs its0) _ r hr
        simp only [List.drop_left']
        have hse : StackRemap lvl j i pairs (S ++ [pre ++ [nr] ++ (ext0 ++ e1)]) (S ++ [pre ++ (ext0 ++ e1)]) :=
          StackRemap.append_at hS hpre hij her hkv
        simp only [List.append_assoc] at hse ⊢
        rw [remapExpr_eval db lvl j i pairs on0 lvl _ _ [] [] (by simp [hS]) (Nat.le_refl _) hse Forall2.nil hf0.1.2]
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
          isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i lvl pairs on0))).isEmpty =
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
          its0.map (fun _ => (nullRow : Row α)) := by
        have : ∀ l : List Item, (remapItems lvl j i lvl pairs l).map (fun _ => (nullRow : Row α)) =
            l.map (fun _ => (nullRow : Row α)) := by
          intro l; induction l with | nil => rfl | cons _ _ ih2 => simp [remapItems, ih2]
        exact this its0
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
            isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i lvl pairs on0))).flatMap
            (fun lv => (evalFroms db S (remapFroms lvl j i lvl pairs r0) [lv]).map (fun r => r.drop (pre ++ ext0).length)) =
          (((crossItems db S (remapItems lvl j i lvl pairs its0) [pre ++ ext0]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (remapExpr lvl j i lvl pairs on0))).map (fun r => r.drop (pre ++ ext0).length)).flatMap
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
            fun lv => holdsAll db (S ++ [lv]) (remapExprs lvl j i lvl pairs filter)) := by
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
                  holdsAll db (S ++ [lv]) (remapExprs lvl j i lvl pairs filter)) := by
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
                  (l2.filter fun lv => holdsAll db (S ++ [lv]) (remapExprs lvl j i lvl pairs filter)) := by
              intro l1 l2 hrel
              induction hrel with
              | nil => exact Forall2.nil
              | @cons a b _ _ h1 _ ihf =>
                have heq_f : holdsAll db (S ++ [b]) (remapExprs lvl j i lvl pairs filter) =
                    holdsAll db (S ++ [a]) filter := by
                  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
                    remapExprs_eval db lvl j i pairs filter lvl (S ++ [a]) (S ++ [b]) [] []
                      (by simp [lvl]) (Nat.le_refl _) h1 Forall2.nil hok_filt]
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
        fun lv => holdsAll db (S ++ [lv]) (remapExprs lvl j i lvl pairs filter)
      have hout_eq : ∀ {gs1 gs2 : List (Level α × List (Level α))},
          Forall2 (fun p1 p2 =>
            StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
            Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2) gs1 gs2 →
          gs2.map (fun p => evalItems db (S ++ [p.1]) p.2 (remapOutItems lvl j i lvl pairs items)) =
          gs1.map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        intro gs1 gs2 hgs
        induction hgs with
        | nil => rfl
        | @cons p1 p2 _ _ h1 _ ihg =>
          simp only [List.map_cons, ihg]
          congr 1
          have hfor : Forall2 (fun lv1 lv2 =>
              StackRemap lvl j i pairs ((S ++ [p1.1]).dropLast ++ [lv1]) ((S ++ [p2.1]).dropLast ++ [lv2])) p1.2 p2.2 := by
            simpa [List.dropLast_concat] using h1.2
          exact remapOutItems_eval db lvl j i pairs items lvl (S ++ [p1.1]) (S ++ [p2.1]) p1.2 p2.2
            (by simp [lvl]) (Nat.le_refl _) h1.1 hfor hok_its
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
        simp only [remapOptExprs]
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
          simp only [remapOptExprs, remapExprs]
          have hgs : Forall2 (fun p1 p2 =>
              StackRemap lvl j i pairs (S ++ [p1.1]) (S ++ [p2.1]) ∧
              Forall2 (fun lv1 lv2 => StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2])) p1.2 p2.2)
              [(kept1.headD [], kept1)] [(kept2.headD [], kept2)] :=
            Forall2.cons ⟨hheadD_for hkept_rel, hkept_rel⟩ Forall2.nil
          rw [hout_eq hgs]
        | cons k rest =>
          simp only [remapOptExprs, remapExprs]
          have hkey_eq : ∀ lv1 lv2,
              StackRemap lvl j i pairs (S ++ [lv1]) (S ++ [lv2]) →
              evalKeys db (S ++ [lv2]) (remapExpr lvl j i lvl pairs k :: remapExprs lvl j i lvl pairs rest) =
              evalKeys db (S ++ [lv1]) (k :: rest) := by
            intro lv1 lv2 hsr
            change evalKeys db (S ++ [lv2]) (remapExprs lvl j i lvl pairs (k :: rest)) =
              evalKeys db (S ++ [lv1]) (k :: rest)
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues,
              remapExprs_eval db lvl j i pairs (k :: rest) lvl (S ++ [lv1]) (S ++ [lv2]) [] []
                (by simp [lvl]) (Nat.le_refl _) hsr Forall2.nil hok_gb]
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

/-! ## Soundness of recursive descent `joinElimSelect` -/

mutual
private theorem joinElimExpr_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (e : Expr) (S : Stack α) (grp : List (Level α)) (lvl : Nat),
      S.length = lvl + 1 →
      evalExpr db S grp (joinElimExpr m lvl e) = evalExpr db S grp e
  | .col .., _, _, _, _ | .lit _, _, _, _, _ | .countStar, _, _, _, _ => rfl
  | .cmp _ a b, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h, joinElimExpr_sound hv href b S grp lvl h]
  | .arith _ a b, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h, joinElimExpr_sound hv href b S grp lvl h]
  | .and a b, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h, joinElimExpr_sound hv href b S grp lvl h]
  | .or a b, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h, joinElimExpr_sound hv href b S grp lvl h]
  | .not a, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h]
  | .isNull a, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h]
  | .isNotNull a, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h]
  | .caseWhen arms els, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimArms_sound hv href arms S grp lvl h, joinElimExpr_sound hv href els S grp lvl h]
  | .size a, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h]
  | .abs a, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h]
  | .strPred _ a b, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExpr_sound hv href a S grp lvl h, joinElimExpr_sound hv href b S grp lvl h]
  | .fn _ args, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExprs_sound hv href args S grp lvl h]
  | .array args, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimExprs_sound hv href args S grp lvl h]
  | .agg fn a, S, grp, lvl, h => by
    simp only [joinElimExpr, evalExpr]
    congr 1; apply List.map_congr_left; intro lv _
    exact joinElimExpr_sound hv href a (S.dropLast ++ [lv]) [] lvl (by simp [h])
  | .exists q, S, _, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimSelect_sound hv href q S (lvl + 1) h]
  | .sub q, S, _, lvl, h => by
    simp only [joinElimExpr, evalExpr, joinElimSelect_sound hv href q S (lvl + 1) h]

private theorem joinElimArms_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (arms : List (Expr × Expr)) (S : Stack α) (grp : List (Level α)) (lvl : Nat),
      S.length = lvl + 1 →
      evalArms db S grp (joinElimArms m lvl arms) = evalArms db S grp arms
  | [], _, _, _, _ => rfl
  | (c, v) :: rest, S, grp, lvl, h => by
    simp only [joinElimArms, evalArms, joinElimExpr_sound hv href c S grp lvl h,
      joinElimExpr_sound hv href v S grp lvl h, joinElimArms_sound hv href rest S grp lvl h]

private theorem joinElimExprs_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (es : List Expr) (S : Stack α) (grp : List (Level α)) (lvl : Nat),
      S.length = lvl + 1 →
      evalValues db S grp (joinElimExprs m lvl es) = evalValues db S grp es
  | [], _, _, _, _ => rfl
  | e :: rest, S, grp, lvl, h => by
    simp only [joinElimExprs, evalValues, joinElimExpr_sound hv href e S grp lvl h,
      joinElimExprs_sound hv href rest S grp lvl h]

private theorem joinElimNamedExprs_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (es : List (String × Expr)) (S : Stack α) (grp : List (Level α)) (lvl : Nat),
      S.length = lvl + 1 →
      evalNamedExprs db S grp (joinElimNamedExprs m lvl es) = evalNamedExprs db S grp es
  | [], _, _, _, _ => rfl
  | (_, e) :: rest, S, grp, lvl, h => by
    simp only [joinElimNamedExprs, evalNamedExprs, joinElimExpr_sound hv href e S grp lvl h,
      joinElimNamedExprs_sound hv href rest S grp lvl h]

private theorem joinElimExprLists_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (ess : List (List Expr)) (S : Stack α) (grp : List (Level α)) (lvl : Nat),
      S.length = lvl + 1 →
      evalValueLists db S grp (joinElimExprLists m lvl ess) = evalValueLists db S grp ess
  | [], _, _, _, _ => rfl
  | es :: rest, S, grp, lvl, h => by
    simp only [joinElimExprLists, evalValueLists, joinElimExprs_sound hv href es S grp lvl h,
      joinElimExprLists_sound hv href rest S grp lvl h]

private theorem joinElimKeyFilters_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (kfs : List (Nat × Expr)) (S : Stack α) (grp : List (Level α)) (lvl : Nat),
      S.length = lvl + 1 →
      evalKeyFilters db S grp (joinElimKeyFilters m lvl kfs) = evalKeyFilters db S grp kfs
  | [], _, _, _, _ => rfl
  | (_, e) :: rest, S, grp, lvl, h => by
    simp only [joinElimKeyFilters, evalKeyFilters, joinElimExpr_sound hv href e S grp lvl h,
      joinElimKeyFilters_sound hv href rest S grp lvl h]

private theorem joinElimOutItems_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (its : List (Expr × String)) (S : Stack α) (grp : List (Level α)) (lvl : Nat),
      S.length = lvl + 1 →
      evalItems db S grp (joinElimOutItems m lvl its) = evalItems db S grp its
  | [], _, _, _, _ => rfl
  | (e, _) :: rest, S, grp, lvl, h => by
    simp only [joinElimOutItems, evalItems, joinElimExpr_sound hv href e S grp lvl h,
      joinElimOutItems_sound hv href rest S grp lvl h]

private theorem joinElimItem_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (it : Item) (S : Stack α) (lv : Level α) (lvl : Nat),
      S.length = lvl →
      evalItem db S lv (joinElimItem m lvl it) = evalItem db S lv it
  | .table _, _, _, _, _ => rfl
  | .derived q, S, _, lvl, h => by
    simp only [joinElimItem, evalItem, joinElimSelect_sound hv href q S lvl h]
  | .lateral q, S, lv, lvl, h => by
    simp only [joinElimItem, evalItem, joinElimSelect_sound hv href q (S ++ [lv]) (lvl + 1) (by simp [h])]
  | .unnest e, S, lv, lvl, h => by
    simp only [joinElimItem, evalItem, joinElimExpr_sound hv href e (S ++ [lv]) [] lvl (by simp [h])]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf, S, lv, lvl, h => by
    simp only [joinElimItem, evalItem,
      joinElimExprs_sound hv href sk (S ++ [lv]) [] lvl (by simp [h]),
      joinElimNamedExprs_sound hv href sc (S ++ [lv]) [] lvl (by simp [h]),
      joinElimExprLists_sound hv href prior (S ++ [lv]) [] lvl (by simp [h]),
      joinElimKeyFilters_sound hv href kf (S ++ [lv]) [] lvl (by simp [h])]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ _, S, _, lvl, h => by
    simp only [joinElimItem, evalItem, joinElimSelect_sound hv href seed S lvl h]

private theorem joinElimItems_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (its : List Item) (S : Stack α) (acc : List (Level α)) (lvl : Nat),
      S.length = lvl →
      crossItems db S (joinElimItems m lvl its) acc = crossItems db S its acc
  | [], _, _, _, _ => rfl
  | it :: rest, S, acc, lvl, h => by
    simp only [joinElimItems, crossItems]
    have h1 : acc.flatMap (fun lv => (evalItem db S lv (joinElimItem m lvl it)).map (fun row => lv ++ [row])) =
        acc.flatMap (fun lv => (evalItem db S lv it).map (fun row => lv ++ [row])) := by
      congr 1; funext lv; rw [joinElimItem_sound hv href it S lv lvl h]
    rw [h1]
    exact joinElimItems_sound hv href rest S _ lvl h

private theorem joinElimFroms_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (fs : List From) (S : Stack α) (acc : List (Level α)) (lvl : Nat),
      S.length = lvl →
      evalFroms db S (joinElimFroms m lvl fs) acc = evalFroms db S fs acc
  | [], _, _, _, _ => rfl
  | .item it :: rest, S, acc, lvl, h => by
    simp only [joinElimFroms, joinElimFrom, evalFroms]
    have h1 : acc.flatMap (fun lv => (evalItem db S lv (joinElimItem m lvl it)).map (fun row => lv ++ [row])) =
        acc.flatMap (fun lv => (evalItem db S lv it).map (fun row => lv ++ [row])) := by
      congr 1; funext lv; rw [joinElimItem_sound hv href it S lv lvl h]
    rw [h1]
    exact joinElimFroms_sound hv href rest S _ lvl h
  | .leftJoin its on :: rest, S, acc, lvl, h => by
    simp only [joinElimFroms, joinElimFrom, evalFroms]
    have h1 :
        acc.flatMap (fun lv =>
          let ms := (crossItems db S (joinElimItems m lvl its) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (joinElimExpr m lvl on))
          if ms.isEmpty then [lv ++ (joinElimItems m lvl its).map fun _ => nullRow] else ms) =
        acc.flatMap (fun lv =>
          let ms := (crossItems db S its [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ its.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [joinElimItems_sound hv href its S [lv] lvl h]
      have hnull : (joinElimItems m lvl its).map (fun _ => (nullRow : Row α)) =
          its.map (fun _ => (nullRow : Row α)) := by
        have : ∀ l : List Item, (joinElimItems m lvl l).map (fun _ => (nullRow : Row α)) =
            l.map (fun _ => (nullRow : Row α)) := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [joinElimItems, ih]
        exact this its
      rw [hnull]
      have hfilt :
          (crossItems db S its [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (joinElimExpr m lvl on))) =
          (crossItems db S its [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
        apply List.filter_congr; intro lv' _
        rw [joinElimExpr_sound hv href on (S ++ [lv']) [] lvl (by simp [h])]
      rw [hfilt]
    rw [h1]
    exact joinElimFroms_sound hv href rest S _ lvl h

private theorem joinElimSelect_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (q : Select) (S : Stack α) (lvl : Nat),
      S.length = lvl →
      evalSelect db S (joinElimSelect m lvl q) = evalSelect db S q
  | .unionAll ns a b, S, lvl, h => by
    simp only [joinElimSelect, evalSelect,
      joinElimSelect_sound hv href a S lvl h,
      joinElimSelect_sound hv href b S lvl h]
  | .mk dis items froms filter gb ob off lim, S, lvl, h => by
    rw [joinElimSelect, ← h, elimSelectLoop_sound hv href]
    rw [h]
    unfold evalSelect
    rw [joinElimFroms_sound hv href froms S [[]] lvl h]
    have hkept :
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (joinElimExprs m lvl filter)) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr; intro lv _
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
        joinElimExprs_sound hv href filter (S ++ [lv]) [] lvl (by simp [h])]
    rw [hkept]
    have hout : ∀ (gs : List (Level α × List (Level α))),
        gs.map (fun p => evalItems db (S ++ [p.1]) p.2 (joinElimOutItems m lvl items)) =
        gs.map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
      intro gs; apply List.map_congr_left; intro p _
      exact joinElimOutItems_sound hv href items (S ++ [p.1]) p.2 lvl (by simp [h])
    cases gb with
    | none => simp only [joinElimOptExprs, hout]
    | some ks =>
      cases ks with
      | nil => simp only [joinElimOptExprs, joinElimExprs, hout]
      | cons k rest =>
        have hfn : (fun lv => evalKeys db (S ++ [lv]) (joinElimExpr m lvl k :: joinElimExprs m lvl rest)) =
            (fun lv => evalKeys db (S ++ [lv]) (k :: rest)) := by
          funext lv
          change evalKeys db (S ++ [lv]) (joinElimExprs m lvl (k :: rest)) = evalKeys db (S ++ [lv]) (k :: rest)
          rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues,
            joinElimExprs_sound hv href (k :: rest) (S ++ [lv]) [] lvl (by simp [h])]
        simp only [joinElimOptExprs, joinElimExprs, hfn, hout]
end

theorem joinElim_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (joinElim m q) = evalQuery db q :=
  joinElimSelect_sound hv href q [] 0 rfl

end

end CypherLean.Sql
