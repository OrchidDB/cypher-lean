import CypherLean.Proof.Scope

/-!
# Formally Verified LATERAL Join Decorrelation

Decorrelating `LATERAL` joins is notoriously error-prone in SQL optimizers
(COUNT bug on `GROUP BY`, NULL-padding bug on `LEFT JOIN`, top-K per outer row
on `LIMIT`, and duplicate/order preservation under bag semantics).

This module proves two exact, bag-preserving, order-preserving decorrelation
transformations on `Sql.Select` with all soundness preconditions machine-checked:

1. **Uncorrelated `LATERAL` → Plain Derived Table (`evalItem_lateral_to_derived`,
   `decorrelateSql_sound`)**:
   Whenever a `LATERAL` subquery `q` at nesting depth `k` never references level `k`
   (`q.noLevel k = true`), shifting all references above `k` down by 1 (`q.shiftDown k`)
   yields a plain `.derived` table with identical evaluation at every stack depth —
   composing safely across arbitrarily nested chains of `LATERAL` joins, `LEFT JOIN`s,
   `GROUP BY`, `DISTINCT`, `ORDER BY`, `LIMIT`, and `UNION ALL`.

2. **Correlated Filter-Pull-Up Decorrelation (`evalFroms_lateral_filter_pullup`)**:
   For a correlated `CROSS JOIN LATERAL (SELECT items FROM R_froms WHERE R_local ++ R_corr)`
   with `distinct = false`, `groupBy = none`, `orderBy = []`, `offset = 0`, `limit = none`,
   where `items`, `R_froms`, and `R_local` are independent of the outer level `k` and
   `R_corr` is equivalent to a lifted predicate `lifted` on the joined row: pulling
   `lifted` into the enclosing `WHERE` and replacing `.lateral` with an uncorrelated
   `.derived` table preserves bag semantics, multiplicities, NULLs, and exact row order.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! ## Level-independence (`noLevel`) and level shifting (`shiftDown`) -/

mutual
def Expr.noLevel (k : Nat) : Expr → Bool
  | .col l _ _ => l != k
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => a.noLevel k && b.noLevel k
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.noLevel k
  | .caseWhen arms e => armsNoLevel k arms && e.noLevel k
  | .array xs | .fn _ xs => exprsNoLevel k xs
  | .exists q | .sub q => q.noLevel k

def armsNoLevel (k : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.noLevel k && v.noLevel k && armsNoLevel k rest

def exprsNoLevel (k : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => e.noLevel k && exprsNoLevel k rest

def exprListsNoLevel (k : Nat) : List (List Expr) → Bool
  | [] => true
  | xs :: rest => exprsNoLevel k xs && exprListsNoLevel k rest

def namedExprsNoLevel (k : Nat) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest => e.noLevel k && namedExprsNoLevel k rest

def itemsNoLevel (k : Nat) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => e.noLevel k && itemsNoLevel k rest

def keyFiltersNoLevel (k : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => e.noLevel k && keyFiltersNoLevel k rest

def Item.noLevel (k : Nat) : Item → Bool
  | .table _ => true
  | .derived q | .lateral q => q.noLevel k
  | .unnest e => e.noLevel k
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    exprsNoLevel k sk && namedExprsNoLevel k sc && exprListsNoLevel k prior &&
      keyFiltersNoLevel k kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
    seed.noLevel k && keyFiltersNoLevel k kf

def itemListNoLevel (k : Nat) : List Item → Bool
  | [] => true
  | i :: rest => i.noLevel k && itemListNoLevel k rest

def fromsNoLevel (k : Nat) : List From → Bool
  | [] => true
  | .item i :: rest => i.noLevel k && fromsNoLevel k rest
  | .leftJoin is on :: rest => itemListNoLevel k is && on.noLevel k && fromsNoLevel k rest

def optExprsNoLevel (k : Nat) : Option (List Expr) → Bool
  | none => true
  | some ks => exprsNoLevel k ks

def Select.noLevel (k : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
    itemsNoLevel k items && fromsNoLevel k froms && exprsNoLevel k filter && optExprsNoLevel k grp
  | .unionAll _ a b => a.noLevel k && b.noLevel k
end

mutual
def Expr.shiftDown (k : Nat) : Expr → Expr
  | .col l p c => .col (if k < l then l - 1 else l) p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (a.shiftDown k) (b.shiftDown k)
  | .arith op a b => .arith op (a.shiftDown k) (b.shiftDown k)
  | .and a b => .and (a.shiftDown k) (b.shiftDown k)
  | .or a b => .or (a.shiftDown k) (b.shiftDown k)
  | .strPred op a b => .strPred op (a.shiftDown k) (b.shiftDown k)
  | .not a => .not (a.shiftDown k)
  | .isNull a => .isNull (a.shiftDown k)
  | .isNotNull a => .isNotNull (a.shiftDown k)
  | .size a => .size (a.shiftDown k)
  | .abs a => .abs (a.shiftDown k)
  | .agg fn a => .agg fn (a.shiftDown k)
  | .caseWhen arms e => .caseWhen (armsShiftDown k arms) (e.shiftDown k)
  | .array xs => .array (exprsShiftDown k xs)
  | .fn name xs => .fn name (exprsShiftDown k xs)
  | .exists q => .exists (q.shiftDown k)
  | .sub q => .sub (q.shiftDown k)

def armsShiftDown (k : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.shiftDown k, v.shiftDown k) :: armsShiftDown k rest

def exprsShiftDown (k : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => e.shiftDown k :: exprsShiftDown k rest

def exprListsShiftDown (k : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsShiftDown k xs :: exprListsShiftDown k rest

def namedExprsShiftDown (k : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.shiftDown k) :: namedExprsShiftDown k rest

def itemsShiftDown (k : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.shiftDown k, n) :: itemsShiftDown k rest

def keyFiltersShiftDown (k : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.shiftDown k) :: keyFiltersShiftDown k rest

def Item.shiftDown (k : Nat) : Item → Item
  | .table n => .table n
  | .derived q => .derived (q.shiftDown k)
  | .lateral q => .lateral (q.shiftDown k)
  | .unnest e => .unnest (e.shiftDown k)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsShiftDown k sk) (namedExprsShiftDown k sc) (exprListsShiftDown k prior)
      (keyFiltersShiftDown k kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (seed.shiftDown k) et near far eid tt tk tc md (keyFiltersShiftDown k kf)

def itemListShiftDown (k : Nat) : List Item → List Item
  | [] => []
  | i :: rest => i.shiftDown k :: itemListShiftDown k rest

def fromsShiftDown (k : Nat) : List From → List From
  | [] => []
  | .item i :: rest => .item (i.shiftDown k) :: fromsShiftDown k rest
  | .leftJoin is on :: rest => .leftJoin (itemListShiftDown k is) (on.shiftDown k) :: fromsShiftDown k rest

def optExprsShiftDown (k : Nat) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsShiftDown k ks)

def Select.shiftDown (k : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (itemsShiftDown k items) (fromsShiftDown k froms) (exprsShiftDown k filter)
      (optExprsShiftDown k grp) ord off lim
  | .unionAll names a b => .unionAll names (a.shiftDown k) (b.shiftDown k)
end

/-! ## Soundness of `shiftDown` under `noLevel` -/

section ShiftSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem lookupCol_shiftDown (S₁ S₂ : Stack α) (lv : Level α) (l pos : Nat) (c : String)
    (hne : (l != S₁.length) = true) :
    lookupCol (S₁ ++ lv :: S₂) l pos c =
      lookupCol (S₁ ++ S₂) (if S₁.length < l then l - 1 else l) pos c := by
  have hne' : l ≠ S₁.length := by simpa using hne
  unfold lookupCol
  by_cases hlt : l < S₁.length
  · have hng : ¬ S₁.length < l := by omega
    rw [if_neg hng, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hgt : S₁.length < l := by omega
    rw [if_pos hgt]
    have h1 : (S₁ ++ lv :: S₂)[l]? = (lv :: S₂)[l - S₁.length]? :=
      List.getElem?_append_right (by omega)
    have h2 : (S₁ ++ S₂)[l - 1]? = S₂[l - 1 - S₁.length]? :=
      List.getElem?_append_right (by omega)
    rw [h1, h2]
    cases hm : l - S₁.length with
    | zero => omega
    | succ m =>
      have hm' : l - 1 - S₁.length = m := by omega
      rw [hm']
      rfl

private theorem dropLast_append_cons {β : Type} (S₁ : List β) (x : β) (S₂ : List β) (lv : β) :
    (S₁ ++ x :: (S₂ ++ [lv])).dropLast = S₁ ++ x :: S₂ := by
  have h1 : S₁ ++ x :: (S₂ ++ [lv]) = (S₁ ++ x :: S₂) ++ [lv] := by simp [List.append_assoc]
  rw [h1, List.dropLast_concat]

private theorem dropLast_append_snoc {β : Type} (S₁ S₂ : List β) (lv : β) :
    (S₁ ++ (S₂ ++ [lv])).dropLast = S₁ ++ S₂ := by
  have h1 : S₁ ++ (S₂ ++ [lv]) = (S₁ ++ S₂) ++ [lv] := by simp [List.append_assoc]
  rw [h1, List.dropLast_concat]

private theorem itemListShiftDown_map_nullRow (k : Nat) :
    ∀ is : List Item, (itemListShiftDown k is).map (fun _ => nullRow (α := α)) =
      is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: tl => by simp [itemListShiftDown, itemListShiftDown_map_nullRow k tl]

private theorem evalKeys_eq_evalValues (db : Tables α) (S : Stack α) :
    ∀ ks : List Expr, evalKeys db S ks = evalValues db S [] ks
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (evalKeys_eq_evalValues db S rest)

private theorem holdsAll_eq_evalValues (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S fs = (evalValues db S [] fs).all isTrue
  | [] => rfl
  | _ :: rest => by simp [holdsAll, evalValues, holdsAll_eq_evalValues db S rest]

private theorem flatMap_congr {β γ : Type} {xs : List β} {f g : β → List γ}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem evalSelect_mk_congr (db : Tables α)
    (S S' : Stack α) (d : Bool) (items items' : List (Expr × String))
    (froms froms' : List From) (filter filter' : List Expr)
    (grp grp' : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat)
    (hkept :
      (evalFroms db S froms [[]]).filter (fun cur => holdsAll db (S ++ [cur]) filter) =
      (evalFroms db S' froms' [[]]).filter (fun cur => holdsAll db (S' ++ [cur]) filter'))
    (hgrp : ∀ kept : List (Level α),
      (match grp with
        | none => kept.map fun cur => (cur, [cur])
        | some [] => [(kept.headD [], kept)]
        | some ks => (groupBy (fun cur => evalKeys db (S ++ [cur]) ks) kept).map
            fun (g : List (Level α)) => (g.headD [], g)) =
      (match grp' with
        | none => kept.map fun cur => (cur, [cur])
        | some [] => [(kept.headD [], kept)]
        | some ks => (groupBy (fun cur => evalKeys db (S' ++ [cur]) ks) kept).map
            fun (g : List (Level α)) => (g.headD [], g)))
    (hitems : ∀ (p : Level α × List (Level α)),
      evalItems db (S ++ [p.1]) p.2 items = evalItems db (S' ++ [p.1]) p.2 items') :
    evalSelect db S (.mk d items froms filter grp ord off lim) =
    evalSelect db S' (.mk d items' froms' filter' grp' ord off lim) := by
  unfold evalSelect
  rw [hkept]
  apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
  have hg := hgrp ((evalFroms db S' froms' [[]]).filter fun cur => holdsAll db (S' ++ [cur]) filter')
  exact (congrArg (List.map fun p => evalItems db (S ++ [p.1]) p.2 items) hg).trans
    (List.map_congr_left fun p _ => hitems p)

private def ShiftP (db : Tables α) (n : Nat) : Prop :=
  (∀ (e : Expr) (S₁ S₂ : Stack α) (lv : Level α) (grp : List (Level α)),
    sizeOf e ≤ n → e.noLevel S₁.length = true → (S₂ ≠ [] ∨ grp = []) →
    evalExpr db (S₁ ++ lv :: S₂) grp e = evalExpr db (S₁ ++ S₂) grp (e.shiftDown S₁.length)) ∧
  (∀ (xs : List Expr) (S₁ S₂ : Stack α) (lv : Level α) (grp : List (Level α)),
    sizeOf xs ≤ n → exprsNoLevel S₁.length xs = true → (S₂ ≠ [] ∨ grp = []) →
    evalValues db (S₁ ++ lv :: S₂) grp xs = evalValues db (S₁ ++ S₂) grp (exprsShiftDown S₁.length xs)) ∧
  (∀ (xss : List (List Expr)) (S₁ S₂ : Stack α) (lv : Level α) (grp : List (Level α)),
    sizeOf xss ≤ n → exprListsNoLevel S₁.length xss = true → (S₂ ≠ [] ∨ grp = []) →
    evalValueLists db (S₁ ++ lv :: S₂) grp xss = evalValueLists db (S₁ ++ S₂) grp (exprListsShiftDown S₁.length xss)) ∧
  (∀ (xs : List (String × Expr)) (S₁ S₂ : Stack α) (lv : Level α) (grp : List (Level α)),
    sizeOf xs ≤ n → namedExprsNoLevel S₁.length xs = true → (S₂ ≠ [] ∨ grp = []) →
    evalNamedExprs db (S₁ ++ lv :: S₂) grp xs = evalNamedExprs db (S₁ ++ S₂) grp (namedExprsShiftDown S₁.length xs)) ∧
  (∀ (arms : List (Expr × Expr)) (S₁ S₂ : Stack α) (lv : Level α) (grp : List (Level α)),
    sizeOf arms ≤ n → armsNoLevel S₁.length arms = true → (S₂ ≠ [] ∨ grp = []) →
    evalArms db (S₁ ++ lv :: S₂) grp arms = evalArms db (S₁ ++ S₂) grp (armsShiftDown S₁.length arms)) ∧
  (∀ (its : List (Expr × String)) (S₁ S₂ : Stack α) (lv : Level α) (grp : List (Level α)),
    sizeOf its ≤ n → itemsNoLevel S₁.length its = true → (S₂ ≠ [] ∨ grp = []) →
    evalItems db (S₁ ++ lv :: S₂) grp its = evalItems db (S₁ ++ S₂) grp (itemsShiftDown S₁.length its)) ∧
  (∀ (it : Item) (S₁ S₂ : Stack α) (lv cur : Level α),
    sizeOf it ≤ n → it.noLevel S₁.length = true →
    evalItem db (S₁ ++ lv :: S₂) cur it = evalItem db (S₁ ++ S₂) cur (it.shiftDown S₁.length)) ∧
  (∀ (is : List Item) (S₁ S₂ : Stack α) (lv : Level α) (acc : List (Level α)),
    sizeOf is ≤ n → itemListNoLevel S₁.length is = true →
    crossItems db (S₁ ++ lv :: S₂) is acc = crossItems db (S₁ ++ S₂) (itemListShiftDown S₁.length is) acc) ∧
  (∀ (fs : List From) (S₁ S₂ : Stack α) (lv : Level α) (acc : List (Level α)),
    sizeOf fs ≤ n → fromsNoLevel S₁.length fs = true →
    evalFroms db (S₁ ++ lv :: S₂) fs acc = evalFroms db (S₁ ++ S₂) (fromsShiftDown S₁.length fs) acc) ∧
  (∀ (q : Select) (S₁ S₂ : Stack α) (lv : Level α),
    sizeOf q ≤ n → q.noLevel S₁.length = true →
    evalSelect db (S₁ ++ lv :: S₂) q = evalSelect db (S₁ ++ S₂) (q.shiftDown S₁.length))

private theorem shiftDown_aux (db : Tables α) : ∀ n, ShiftP db n := fun n =>
  Nat.strongRecOn (motive := ShiftP db) n fun n ih => by
    have ihExpr := fun {m} (hm : m < n) => (ih m hm).1
    have ihVals := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihValLists := fun {m} (hm : m < n) => (ih m hm).2.2.1
    have ihNamed := fun {m} (hm : m < n) => (ih m hm).2.2.2.1
    have ihArms := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.1
    have ihItems := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.1
    have ihItem := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.1
    have ihCross := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.1
    have ihFroms := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.2.1
    have ihSelect := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Expr
      intro e S₁ S₂ lv grp hsz hno hne
      cases e with
      | col l p c =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr]
        exact lookupCol_shiftDown S₁ S₂ lv l p c hno
      | lit _ => rfl
      | countStar => rfl
      | cmp op a b =>
        simp only [Expr.noLevel, Bool.and_eq_true] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihExpr (by simp at hsz; omega) b S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
      | arith op a b =>
        simp only [Expr.noLevel, Bool.and_eq_true] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihExpr (by simp at hsz; omega) b S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
      | and a b =>
        simp only [Expr.noLevel, Bool.and_eq_true] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihExpr (by simp at hsz; omega) b S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
      | or a b =>
        simp only [Expr.noLevel, Bool.and_eq_true] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihExpr (by simp at hsz; omega) b S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
      | strPred op a b =>
        simp only [Expr.noLevel, Bool.and_eq_true] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihExpr (by simp at hsz; omega) b S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
      | not a =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno hne]
      | isNull a =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno hne]
      | isNotNull a =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno hne]
      | size a =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno hne]
      | abs a =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihExpr (by simp at hsz; omega) a S₁ S₂ lv grp (Nat.le_refl _) hno hne]
      | caseWhen arms d =>
        simp only [Expr.noLevel, Bool.and_eq_true] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihArms (by simp at hsz; omega) arms S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihExpr (by simp at hsz; omega) d S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
      | array xs =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihVals (by simp at hsz; omega) xs S₁ S₂ lv grp (Nat.le_refl _) hno hne]
      | fn name xs =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihVals (by simp at hsz; omega) xs S₁ S₂ lv grp (Nat.le_refl _) hno hne]
      | agg fn a =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr]
        congr 1
        rcases hne with hS2ne | rfl
        · rcases List.eq_nil_or_concat S₂ with rfl | ⟨S₂', last, rfl⟩
          · exact absurd rfl hS2ne
          · apply List.map_congr_left
            intro x _
            rw [List.concat_eq_append, dropLast_append_cons, dropLast_append_snoc]
            have h1 : (S₁ ++ lv :: S₂') ++ [x] = S₁ ++ lv :: (S₂' ++ [x]) := by simp [List.append_assoc]
            have h2 : (S₁ ++ S₂') ++ [x] = S₁ ++ (S₂' ++ [x]) := by simp [List.append_assoc]
            rw [h1, h2]
            exact ihExpr (by simp at hsz; omega) a S₁ (S₂' ++ [x]) lv [] (Nat.le_refl _) hno (Or.inr rfl)
        · rfl
      | «exists» q =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihSelect (by simp at hsz; omega) q S₁ S₂ lv (Nat.le_refl _) hno]
      | sub q =>
        simp only [Expr.noLevel] at hno
        simp only [Expr.shiftDown, evalExpr,
          ihSelect (by simp at hsz; omega) q S₁ S₂ lv (Nat.le_refl _) hno]
    · -- List Expr
      intro xs S₁ S₂ lv grp hsz hno hne
      cases xs with
      | nil => rfl
      | cons e es =>
        simp only [exprsNoLevel, Bool.and_eq_true] at hno
        simp only [exprsShiftDown, evalValues,
          ihExpr (by simp at hsz; omega) e S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihVals (by simp at hsz; omega) es S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
    · -- List (List Expr)
      intro xss S₁ S₂ lv grp hsz hno hne
      cases xss with
      | nil => rfl
      | cons xs rest =>
        simp only [exprListsNoLevel, Bool.and_eq_true] at hno
        simp only [exprListsShiftDown, evalValueLists,
          ihVals (by simp at hsz; omega) xs S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihValLists (by simp at hsz; omega) rest S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
    · -- List (String × Expr)
      intro xs S₁ S₂ lv grp hsz hno hne
      cases xs with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨name, e⟩
        simp only [namedExprsNoLevel, Bool.and_eq_true] at hno
        simp only [namedExprsShiftDown, evalNamedExprs,
          ihExpr (by simp at hsz; omega) e S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihNamed (by simp at hsz; omega) rest S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
    · -- List (Expr × Expr)
      intro arms S₁ S₂ lv grp hsz hno hne
      cases arms with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨c, v⟩
        simp only [armsNoLevel, Bool.and_eq_true] at hno
        simp only [armsShiftDown, evalArms,
          ihExpr (by simp at hsz; omega) c S₁ S₂ lv grp (Nat.le_refl _) hno.1.1 hne,
          ihExpr (by simp at hsz; omega) v S₁ S₂ lv grp (Nat.le_refl _) hno.1.2 hne,
          ihArms (by simp at hsz; omega) rest S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
    · -- List (Expr × String)
      intro its S₁ S₂ lv grp hsz hno hne
      cases its with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨e, name⟩
        simp only [itemsNoLevel, Bool.and_eq_true] at hno
        simp only [itemsShiftDown, evalItems,
          ihExpr (by simp at hsz; omega) e S₁ S₂ lv grp (Nat.le_refl _) hno.1 hne,
          ihItems (by simp at hsz; omega) rest S₁ S₂ lv grp (Nat.le_refl _) hno.2 hne]
    · -- Item
      intro it S₁ S₂ lv cur hsz hno
      cases it with
      | table _ => rfl
      | derived q =>
        simp only [Item.noLevel] at hno
        simp only [Item.shiftDown, evalItem,
          ihSelect (by simp at hsz; omega) q S₁ S₂ lv (Nat.le_refl _) hno]
      | lateral q =>
        simp only [Item.noLevel] at hno
        simp only [Item.shiftDown, evalItem]
        have h1 : (S₁ ++ lv :: S₂) ++ [cur] = S₁ ++ lv :: (S₂ ++ [cur]) := by simp [List.append_assoc]
        have h2 : (S₁ ++ S₂) ++ [cur] = S₁ ++ (S₂ ++ [cur]) := by simp [List.append_assoc]
        rw [h1, h2, ihSelect (by simp at hsz; omega) q S₁ (S₂ ++ [cur]) lv (Nat.le_refl _) hno]
      | unnest e =>
        simp only [Item.noLevel] at hno
        simp only [Item.shiftDown, evalItem]
        have h1 : (S₁ ++ lv :: S₂) ++ [cur] = S₁ ++ lv :: (S₂ ++ [cur]) := by simp [List.append_assoc]
        have h2 : (S₁ ++ S₂) ++ [cur] = S₁ ++ (S₂ ++ [cur]) := by simp [List.append_assoc]
        rw [h1, h2, ihExpr (by simp at hsz; omega) e S₁ (S₂ ++ [cur]) lv [] (Nat.le_refl _) hno (Or.inr rfl)]
      | recTrail et near far eid tt tk tc md sk sc prior kf =>
        simp only [Item.noLevel, Bool.and_eq_true] at hno
        simp only [Item.shiftDown, evalItem]
        have h1 : (S₁ ++ lv :: S₂) ++ [cur] = S₁ ++ lv :: (S₂ ++ [cur]) := by simp [List.append_assoc]
        have h2 : (S₁ ++ S₂) ++ [cur] = S₁ ++ (S₂ ++ [cur]) := by simp [List.append_assoc]
        have hkf : ∀ (l : List (Nat × Expr)), sizeOf l ≤ sizeOf kf →
            keyFiltersNoLevel S₁.length l = true →
            evalKeyFilters db (S₁ ++ lv :: (S₂ ++ [cur])) [] l =
            evalKeyFilters db (S₁ ++ (S₂ ++ [cur])) [] (keyFiltersShiftDown S₁.length l) := by
          intro l
          induction l with
          | nil => intros; rfl
          | cons p rest ihl =>
            intro hszl hnol
            cases p with | mk idx e =>
            simp only [keyFiltersNoLevel, Bool.and_eq_true] at hnol
            simp only [keyFiltersShiftDown, evalKeyFilters]
            have hszp : sizeOf e < sizeOf (Item.recTrail et near far eid tt tk tc md sk sc prior kf) := by
              have : sizeOf e < sizeOf ((idx, e) :: rest) := by simp; omega
              simp; omega
            have hszr : sizeOf rest ≤ sizeOf kf := by simp at hszl ⊢; omega
            rw [ihExpr (by omega) e S₁ (S₂ ++ [cur]) lv [] (Nat.le_refl _) hnol.1 (Or.inr rfl),
              ihl hszr hnol.2]
        rw [h1, h2,
          ihVals (by simp at hsz; omega) sk S₁ (S₂ ++ [cur]) lv [] (Nat.le_refl _) hno.1.1.1 (Or.inr rfl),
          ihNamed (by simp at hsz; omega) sc S₁ (S₂ ++ [cur]) lv [] (Nat.le_refl _) hno.1.1.2 (Or.inr rfl),
          ihValLists (by simp at hsz; omega) prior S₁ (S₂ ++ [cur]) lv [] (Nat.le_refl _) hno.1.2 (Or.inr rfl),
          hkf kf (Nat.le_refl _) hno.2]
      | magicRecTrail seed et near far eid tt tk tc md kf =>
        simp only [Item.noLevel, Bool.and_eq_true] at hno
        simp only [Item.shiftDown, evalItem]
        have hkf : ∀ (l : List (Nat × Expr)), sizeOf l ≤ sizeOf kf →
            keyFiltersNoLevel S₁.length l = true →
            evalKeyFilters db (S₁ ++ lv :: S₂) [] l =
            evalKeyFilters db (S₁ ++ S₂) [] (keyFiltersShiftDown S₁.length l) := by
          intro l
          induction l with
          | nil => intros; rfl
          | cons p rest ihl =>
            intro hszl hnol
            cases p with | mk idx e =>
            simp only [keyFiltersNoLevel, Bool.and_eq_true] at hnol
            simp only [keyFiltersShiftDown, evalKeyFilters]
            have hszp : sizeOf e < sizeOf (Item.magicRecTrail seed et near far eid tt tk tc md kf) := by
              have : sizeOf e < sizeOf ((idx, e) :: rest) := by simp; omega
              simp; omega
            have hszr : sizeOf rest ≤ sizeOf kf := by simp at hszl ⊢; omega
            rw [ihExpr (by omega) e S₁ S₂ lv [] (Nat.le_refl _) hnol.1 (Or.inr rfl), ihl hszr hnol.2]
        rw [ihSelect (by simp at hsz; omega) seed S₁ S₂ lv (Nat.le_refl _) hno.1,
          hkf kf (Nat.le_refl _) hno.2]
    · -- List Item
      intro is S₁ S₂ lv acc hsz hno
      cases is with
      | nil => rfl
      | cons i rest =>
        simp only [itemListNoLevel, Bool.and_eq_true] at hno
        simp only [itemListShiftDown, crossItems]
        have hstep : (acc.flatMap fun cur => (evalItem db (S₁ ++ lv :: S₂) cur i).map fun row => cur ++ [row]) =
            (acc.flatMap fun cur => (evalItem db (S₁ ++ S₂) cur (i.shiftDown S₁.length)).map fun row => cur ++ [row]) := by
          apply flatMap_congr
          intro cur _
          rw [ihItem (by simp at hsz; omega) i S₁ S₂ lv cur (Nat.le_refl _) hno.1]
        rw [hstep]
        exact ihCross (by simp at hsz; omega) rest S₁ S₂ lv _ (Nat.le_refl _) hno.2
    · -- List From
      intro fs S₁ S₂ lv acc hsz hno
      cases fs with
      | nil => rfl
      | cons f rest =>
        cases f with
        | item i =>
          simp only [fromsNoLevel, Bool.and_eq_true] at hno
          simp only [fromsShiftDown, evalFroms]
          have hstep : (acc.flatMap fun cur => (evalItem db (S₁ ++ lv :: S₂) cur i).map fun row => cur ++ [row]) =
              (acc.flatMap fun cur => (evalItem db (S₁ ++ S₂) cur (i.shiftDown S₁.length)).map fun row => cur ++ [row]) := by
            apply flatMap_congr
            intro cur _
            rw [ihItem (by simp at hsz; omega) i S₁ S₂ lv cur (Nat.le_refl _) hno.1]
          rw [hstep]
          exact ihFroms (by simp at hsz; omega) rest S₁ S₂ lv _ (Nat.le_refl _) hno.2
        | leftJoin is on =>
          simp only [fromsNoLevel, Bool.and_eq_true] at hno
          simp only [fromsShiftDown, evalFroms]
          have hstep :
              (acc.flatMap fun cur =>
                let ms := (crossItems db (S₁ ++ lv :: S₂) is [cur]).filter fun lv' =>
                  isTrue (evalExpr db ((S₁ ++ lv :: S₂) ++ [lv']) [] on)
                if ms.isEmpty then [cur ++ is.map fun _ => nullRow] else ms) =
              (acc.flatMap fun cur =>
                let ms := (crossItems db (S₁ ++ S₂) (itemListShiftDown S₁.length is) [cur]).filter fun lv' =>
                  isTrue (evalExpr db ((S₁ ++ S₂) ++ [lv']) [] (on.shiftDown S₁.length))
                if ms.isEmpty then [cur ++ (itemListShiftDown S₁.length is).map fun _ => nullRow] else ms) := by
            apply flatMap_congr
            intro cur _
            have hlen := itemListShiftDown_map_nullRow (α := α) S₁.length is
            have hms :
                (crossItems db (S₁ ++ lv :: S₂) is [cur]).filter
                  (fun lv' => isTrue (evalExpr db ((S₁ ++ lv :: S₂) ++ [lv']) [] on)) =
                (crossItems db (S₁ ++ S₂) (itemListShiftDown S₁.length is) [cur]).filter
                  (fun lv' => isTrue (evalExpr db ((S₁ ++ S₂) ++ [lv']) [] (on.shiftDown S₁.length))) := by
              rw [ihCross (by simp at hsz; omega) is S₁ S₂ lv [cur] (Nat.le_refl _) hno.1.1]
              apply List.filter_congr
              intro lv' _
              have h1 : (S₁ ++ lv :: S₂) ++ [lv'] = S₁ ++ lv :: (S₂ ++ [lv']) := by simp [List.append_assoc]
              have h2 : (S₁ ++ S₂) ++ [lv'] = S₁ ++ (S₂ ++ [lv']) := by simp [List.append_assoc]
              rw [h1, h2, ihExpr (by simp at hsz; omega) on S₁ (S₂ ++ [lv']) lv [] (Nat.le_refl _) hno.1.2 (Or.inr rfl)]
            rw [hms, hlen]
          rw [hstep]
          exact ihFroms (by simp at hsz; omega) rest S₁ S₂ lv _ (Nat.le_refl _) hno.2
    · -- Select
      intro q S₁ S₂ lv hsz hno
      cases q with
      | mk d items froms filter grp ord off lim =>
        have hsz_items : sizeOf items < n := by simp at hsz; omega
        have hsz_froms : sizeOf froms < n := by simp at hsz; omega
        have hsz_filt : sizeOf filter < n := by simp at hsz; omega
        have hsz_grp : ∀ ks, grp = some ks → sizeOf ks < n := by
          intro ks hks; subst hks; simp at hsz; omega
        clear hsz
        simp only [Select.noLevel, Bool.and_eq_true] at hno
        obtain ⟨⟨⟨hitems, hfroms⟩, hfilt⟩, hgrp⟩ := hno
        simp only [Select.shiftDown]
        apply evalSelect_mk_congr
        · rw [ihFroms hsz_froms froms S₁ S₂ lv [[]] (Nat.le_refl _) hfroms]
          apply List.filter_congr
          intro cur _
          have h1 : (S₁ ++ lv :: S₂) ++ [cur] = S₁ ++ lv :: (S₂ ++ [cur]) := by simp [List.append_assoc]
          have h2 : (S₁ ++ S₂) ++ [cur] = S₁ ++ (S₂ ++ [cur]) := by simp [List.append_assoc]
          rw [h1, h2, holdsAll_eq_evalValues, holdsAll_eq_evalValues,
            ihVals hsz_filt filter S₁ (S₂ ++ [cur]) lv [] (Nat.le_refl _) hfilt (Or.inr rfl)]
        · intro kept
          cases grp with
          | none => rfl
          | some ks =>
            simp only [optExprsNoLevel] at hgrp
            have hks_sz : sizeOf ks < n := hsz_grp ks rfl
            cases ks with
            | nil => rfl
            | cons k kt =>
              simp only [optExprsShiftDown, exprsShiftDown]
              have hfn :
                  (fun cur => evalKeys db ((S₁ ++ lv :: S₂) ++ [cur]) (k :: kt)) =
                  (fun cur => evalKeys db ((S₁ ++ S₂) ++ [cur]) (k.shiftDown S₁.length :: exprsShiftDown S₁.length kt)) := by
                funext cur
                have h1 : (S₁ ++ lv :: S₂) ++ [cur] = S₁ ++ lv :: (S₂ ++ [cur]) := by simp [List.append_assoc]
                have h2 : (S₁ ++ S₂) ++ [cur] = S₁ ++ (S₂ ++ [cur]) := by simp [List.append_assoc]
                rw [h1, h2, evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                exact ihVals hks_sz (k :: kt) S₁ (S₂ ++ [cur]) lv [] (Nat.le_refl _) hgrp (Or.inr rfl)
              rw [hfn]
        · intro p
          have h1 : (S₁ ++ lv :: S₂) ++ [p.1] = S₁ ++ lv :: (S₂ ++ [p.1]) := by simp [List.append_assoc]
          have h2 : (S₁ ++ S₂) ++ [p.1] = S₁ ++ (S₂ ++ [p.1]) := by simp [List.append_assoc]
          rw [h1, h2]
          exact ihItems hsz_items items S₁ (S₂ ++ [p.1]) lv p.2 (Nat.le_refl _) hitems (Or.inl (by simp))
      | unionAll names a b =>
        simp only [Select.noLevel, Bool.and_eq_true] at hno
        simp only [Select.shiftDown, evalSelect,
          ihSelect (by simp at hsz; omega) a S₁ S₂ lv (Nat.le_refl _) hno.1,
          ihSelect (by simp at hsz; omega) b S₁ S₂ lv (Nat.le_refl _) hno.2]

theorem evalSelect_shiftDown (db : Tables α) (q : Select) (S₁ S₂ : Stack α) (lv : Level α)
    (hno : q.noLevel S₁.length = true) :
    evalSelect db (S₁ ++ lv :: S₂) q = evalSelect db (S₁ ++ S₂) (q.shiftDown S₁.length) :=
  (shiftDown_aux db (sizeOf q)).2.2.2.2.2.2.2.2.2 q S₁ S₂ lv (Nat.le_refl _) hno

/-- **Theorem 1 (Uncorrelated `LATERAL` → Plain Derived Table):**
When a `LATERAL` subquery `q` does not reference its enclosing level `S.length`,
replacing `.lateral q` with `.derived (q.shiftDown S.length)` is **identically**
equivalent in bag semantics, multiplicities, NULL handling, and row order. -/
theorem evalItem_lateral_to_derived (db : Tables α) (S : Stack α) (lv : Level α) (q : Select)
    (hno : q.noLevel S.length = true) :
    evalItem db S lv (.lateral q) = evalItem db S lv (.derived (q.shiftDown S.length)) := by
  simp only [evalItem]
  have h := evalSelect_shiftDown db q S [] lv hno
  simpa using congrArg (List.map lookupCell) h

private theorem insertBy_false {β : Type} (x : β) :
    ∀ acc : List β, insertBy (fun _ _ => false) x acc = acc ++ [x]
  | [] => rfl
  | a :: as => by simp [insertBy, insertBy_false x as]

private theorem foldl_append_singleton {β : Type} :
    ∀ (rows acc : List β), rows.foldl (fun a x => insertBy (fun _ _ => false) x a) acc = acc ++ rows
  | [], acc => by simp
  | r :: rs, acc => by
    rw [List.foldl_cons, insertBy_false, foldl_append_singleton rs (acc ++ [r]),
      List.append_assoc, List.singleton_append]

private theorem orderRows_nil' (rows : List (OutRow α)) : orderRows [] rows = rows := by
  unfold orderRows
  have h : (fun (_ _ : OutRow α) => cmpKeys (α := α) [] [] [] == Ordering.lt) =
      fun _ _ => false := rfl
  simp only [List.map_nil, h, sortBy]
  simpa using foldl_append_singleton rows []

/-- **Theorem 2 (Correlated Filter-Pull-Up Decorrelation):**
For a correlated `CROSS JOIN LATERAL (SELECT items FROM R_froms WHERE R_local ++ R_corr)`
with `distinct = false`, `groupBy = none`, `orderBy = []`, `offset = 0`, `limit = none`,
where `items`, `R_froms`, and `R_local` do not reference the outer level `S.length`,
and `R_corr` is captured on the joined row by `lifted`:
replacing `.lateral` with an uncorrelated `.derived` table and filtering by `lifted`
preserves bag semantics, multiplicities, NULL handling, and exact row order. -/
theorem evalFroms_lateral_filter_pullup (db : Tables α) (S : Stack α)
    (L : List From) (items : List (Expr × String)) (R_froms : List From)
    (R_local R_corr outerFilter lifted : List Expr)
    (hitems : itemsNoLevel S.length items = true)
    (hfroms : fromsNoLevel S.length R_froms = true)
    (hlocal : exprsNoLevel S.length R_local = true)
    (hlift : ∀ (lv : Level α) (cur : Level α),
      holdsAll db ((S ++ [lv]) ++ [cur]) R_corr =
      holdsAll db (S ++ [lv ++ [lookupCell (evalItems db ((S ++ [lv]) ++ [cur]) [cur] items)]]) lifted) :
    let qLat := Select.mk false items R_froms (R_local ++ R_corr) none [] 0 none
    let qDer := (Select.mk false items R_froms R_local none [] 0 none).shiftDown S.length
    (evalFroms db S (L ++ [.item (.lateral qLat)]) [[]]).filter
      (fun lv => holdsAll db (S ++ [lv]) outerFilter) =
    (evalFroms db S (L ++ [.item (.derived qDer)]) [[]]).filter
      (fun lv => holdsAll db (S ++ [lv]) (lifted ++ outerFilter)) := by
  have evalFroms_append : ∀ (fs1 fs2 : List From) (acc : List (Level α)),
      evalFroms db S (fs1 ++ fs2) acc = evalFroms db S fs2 (evalFroms db S fs1 acc) := by
    intro fs1
    induction fs1 with
    | nil => intro fs2 acc; rfl
    | cons f rest ih =>
      intro fs2 acc
      cases f <;> exact ih fs2 _
  have holdsAll_append : ∀ (T : Stack α) (a b : List Expr),
      holdsAll db T (a ++ b) = (holdsAll db T a && holdsAll db T b) := by
    intro T a b
    induction a with
    | nil => simp [holdsAll]
    | cons x xs ih => simp [holdsAll, ih, Bool.and_assoc]
  intro qLat qDer
  rw [evalFroms_append, evalFroms_append]
  simp only [evalFroms, List.filter_flatMap]
  apply flatMap_congr
  intro lv _
  have hbase : evalSelect db (S ++ [lv]) (Select.mk false items R_froms R_local none [] 0 none) =
      evalSelect db S qDer := by
    have h := evalSelect_shiftDown db (Select.mk false items R_froms R_local none [] 0 none) S [] lv
      (by simp [Select.noLevel, optExprsNoLevel, hitems, hfroms, hlocal])
    simpa using h
  simp only [evalItem, qLat, evalSelect, orderRows_nil', window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
  rw [← hbase]
  simp only [evalSelect, orderRows_nil', window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
    List.map_map, Function.comp_def, List.filter_map]
  rw [List.filter_filter, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro cur _
  rw [holdsAll_append, holdsAll_append, hlift lv cur]
  simp [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

end ShiftSound

/-! ## Bottom-Up Uncorrelated LATERAL Decorrelation Pass -/

mutual
def Expr.decorrelate (lvl : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (a.decorrelate lvl) (b.decorrelate lvl)
  | .arith op a b => .arith op (a.decorrelate lvl) (b.decorrelate lvl)
  | .and a b => .and (a.decorrelate lvl) (b.decorrelate lvl)
  | .or a b => .or (a.decorrelate lvl) (b.decorrelate lvl)
  | .strPred op a b => .strPred op (a.decorrelate lvl) (b.decorrelate lvl)
  | .not a => .not (a.decorrelate lvl)
  | .isNull a => .isNull (a.decorrelate lvl)
  | .isNotNull a => .isNotNull (a.decorrelate lvl)
  | .size a => .size (a.decorrelate lvl)
  | .abs a => .abs (a.decorrelate lvl)
  | .agg fn a => .agg fn (a.decorrelate lvl)
  | .caseWhen arms e => .caseWhen (armsDecorrelate lvl arms) (e.decorrelate lvl)
  | .array xs => .array (exprsDecorrelate lvl xs)
  | .fn name xs => .fn name (exprsDecorrelate lvl xs)
  | .exists q => .exists (q.decorrelate lvl)
  | .sub q => .sub (q.decorrelate lvl)

def armsDecorrelate (lvl : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.decorrelate lvl, v.decorrelate lvl) :: armsDecorrelate lvl rest

def exprsDecorrelate (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => e.decorrelate lvl :: exprsDecorrelate lvl rest

def exprListsDecorrelate (lvl : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsDecorrelate lvl xs :: exprListsDecorrelate lvl rest

def namedExprsDecorrelate (lvl : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.decorrelate lvl) :: namedExprsDecorrelate lvl rest

def itemsDecorrelate (lvl : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.decorrelate lvl, n) :: itemsDecorrelate lvl rest

def keyFiltersDecorrelate (lvl : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.decorrelate lvl) :: keyFiltersDecorrelate lvl rest

def Item.decorrelate (lvl : Nat) : Item → Item
  | .table n => .table n
  | .derived q => .derived (q.decorrelate lvl)
  | .lateral q =>
    let q' := q.decorrelate (lvl + 1)
    if q'.noLevel lvl then .derived (q'.shiftDown lvl) else .lateral q'
  | .unnest e => .unnest (e.decorrelate (lvl + 1))
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsDecorrelate (lvl + 1) sk) (namedExprsDecorrelate (lvl + 1) sc)
      (exprListsDecorrelate (lvl + 1) prior)
      (keyFiltersDecorrelate (lvl + 1) kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (seed.decorrelate lvl) et near far eid tt tk tc md (keyFiltersDecorrelate lvl kf)

def itemListDecorrelate (lvl : Nat) : List Item → List Item
  | [] => []
  | i :: rest => i.decorrelate lvl :: itemListDecorrelate lvl rest

def fromsDecorrelate (lvl : Nat) : List From → List From
  | [] => []
  | .item i :: rest => .item (i.decorrelate lvl) :: fromsDecorrelate lvl rest
  | .leftJoin is on :: rest =>
    .leftJoin (itemListDecorrelate lvl is) (on.decorrelate (lvl + 1)) :: fromsDecorrelate lvl rest

def optExprsDecorrelate (lvl : Nat) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsDecorrelate lvl ks)

def Select.decorrelate (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (itemsDecorrelate (lvl + 1) items) (fromsDecorrelate lvl froms)
      (exprsDecorrelate (lvl + 1) filter) (optExprsDecorrelate (lvl + 1) grp) ord off lim
  | .unionAll names a b => .unionAll names (a.decorrelate lvl) (b.decorrelate lvl)
end

/-- Top-level uncorrelated LATERAL decorrelation pass. -/
def decorrelateSql (q : Query) : Query := q.decorrelate 0

section DecorrelateSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem itemListDecorrelate_map_nullRow (lvl : Nat) :
    ∀ is : List Item, (itemListDecorrelate lvl is).map (fun _ => nullRow (α := α)) =
      is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: tl => by simp [itemListDecorrelate, itemListDecorrelate_map_nullRow lvl tl]

private def DecP (db : Tables α) (n : Nat) : Prop :=
  (∀ (e : Expr) (S : Stack α) (grp : List (Level α)),
    sizeOf e ≤ n → (S ≠ [] ∨ grp = []) →
    evalExpr db S grp (e.decorrelate S.length) = evalExpr db S grp e) ∧
  (∀ (xs : List Expr) (S : Stack α) (grp : List (Level α)),
    sizeOf xs ≤ n → (S ≠ [] ∨ grp = []) →
    evalValues db S grp (exprsDecorrelate S.length xs) = evalValues db S grp xs) ∧
  (∀ (xss : List (List Expr)) (S : Stack α) (grp : List (Level α)),
    sizeOf xss ≤ n → (S ≠ [] ∨ grp = []) →
    evalValueLists db S grp (exprListsDecorrelate S.length xss) = evalValueLists db S grp xss) ∧
  (∀ (xs : List (String × Expr)) (S : Stack α) (grp : List (Level α)),
    sizeOf xs ≤ n → (S ≠ [] ∨ grp = []) →
    evalNamedExprs db S grp (namedExprsDecorrelate S.length xs) = evalNamedExprs db S grp xs) ∧
  (∀ (arms : List (Expr × Expr)) (S : Stack α) (grp : List (Level α)),
    sizeOf arms ≤ n → (S ≠ [] ∨ grp = []) →
    evalArms db S grp (armsDecorrelate S.length arms) = evalArms db S grp arms) ∧
  (∀ (its : List (Expr × String)) (S : Stack α) (grp : List (Level α)),
    sizeOf its ≤ n → (S ≠ [] ∨ grp = []) →
    evalItems db S grp (itemsDecorrelate S.length its) = evalItems db S grp its) ∧
  (∀ (it : Item) (S : Stack α) (cur : Level α),
    sizeOf it ≤ n →
    evalItem db S cur (it.decorrelate S.length) = evalItem db S cur it) ∧
  (∀ (is : List Item) (S : Stack α) (acc : List (Level α)),
    sizeOf is ≤ n →
    crossItems db S (itemListDecorrelate S.length is) acc = crossItems db S is acc) ∧
  (∀ (fs : List From) (S : Stack α) (acc : List (Level α)),
    sizeOf fs ≤ n →
    evalFroms db S (fromsDecorrelate S.length fs) acc = evalFroms db S fs acc) ∧
  (∀ (q : Select) (S : Stack α),
    sizeOf q ≤ n →
    evalSelect db S (q.decorrelate S.length) = evalSelect db S q)

private theorem decorrelate_aux (db : Tables α) : ∀ n, DecP db n := fun n =>
  Nat.strongRecOn (motive := DecP db) n fun n ih => by
    have ihExpr := fun {m} (hm : m < n) => (ih m hm).1
    have ihVals := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihValLists := fun {m} (hm : m < n) => (ih m hm).2.2.1
    have ihNamed := fun {m} (hm : m < n) => (ih m hm).2.2.2.1
    have ihArms := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.1
    have ihItems := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.1
    have ihItem := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.1
    have ihCross := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.1
    have ihFroms := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.2.1
    have ihSelect := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Expr
      intro e S grp hsz hne
      cases e with
      | col _ _ _ => rfl
      | lit _ => rfl
      | countStar => rfl
      | cmp op a b =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne,
          ihExpr (by simp at hsz; omega) b S grp (Nat.le_refl _) hne]
      | arith op a b =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne,
          ihExpr (by simp at hsz; omega) b S grp (Nat.le_refl _) hne]
      | and a b =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne,
          ihExpr (by simp at hsz; omega) b S grp (Nat.le_refl _) hne]
      | or a b =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne,
          ihExpr (by simp at hsz; omega) b S grp (Nat.le_refl _) hne]
      | strPred op a b =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne,
          ihExpr (by simp at hsz; omega) b S grp (Nat.le_refl _) hne]
      | not a =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne]
      | isNull a =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne]
      | isNotNull a =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne]
      | size a =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne]
      | abs a =>
        simp only [Expr.decorrelate, evalExpr,
          ihExpr (by simp at hsz; omega) a S grp (Nat.le_refl _) hne]
      | caseWhen arms d =>
        simp only [Expr.decorrelate, evalExpr,
          ihArms (by simp at hsz; omega) arms S grp (Nat.le_refl _) hne,
          ihExpr (by simp at hsz; omega) d S grp (Nat.le_refl _) hne]
      | array xs =>
        simp only [Expr.decorrelate, evalExpr,
          ihVals (by simp at hsz; omega) xs S grp (Nat.le_refl _) hne]
      | fn name xs =>
        simp only [Expr.decorrelate, evalExpr,
          ihVals (by simp at hsz; omega) xs S grp (Nat.le_refl _) hne]
      | agg fn a =>
        simp only [Expr.decorrelate, evalExpr]
        congr 1
        rcases hne with hSne | rfl
        · rcases List.eq_nil_or_concat S with rfl | ⟨S', last, rfl⟩
          · exact absurd rfl hSne
          · apply List.map_congr_left
            intro x _
            have hlen : (S'.concat last).length = ((S'.concat last).dropLast ++ [x]).length := by
              rw [List.concat_eq_append, List.dropLast_concat]; simp
            rw [hlen]
            exact ihExpr (by simp at hsz; omega) a ((S'.concat last).dropLast ++ [x]) [] (Nat.le_refl _) (Or.inr rfl)
        · rfl
      | «exists» q =>
        simp only [Expr.decorrelate, evalExpr,
          ihSelect (by simp at hsz; omega) q S (Nat.le_refl _)]
      | sub q =>
        simp only [Expr.decorrelate, evalExpr,
          ihSelect (by simp at hsz; omega) q S (Nat.le_refl _)]
    · -- List Expr
      intro xs S grp hsz hne
      cases xs with
      | nil => rfl
      | cons e es =>
        simp only [exprsDecorrelate, evalValues,
          ihExpr (by simp at hsz; omega) e S grp (Nat.le_refl _) hne,
          ihVals (by simp at hsz; omega) es S grp (Nat.le_refl _) hne]
    · -- List (List Expr)
      intro xss S grp hsz hne
      cases xss with
      | nil => rfl
      | cons xs rest =>
        simp only [exprListsDecorrelate, evalValueLists,
          ihVals (by simp at hsz; omega) xs S grp (Nat.le_refl _) hne,
          ihValLists (by simp at hsz; omega) rest S grp (Nat.le_refl _) hne]
    · -- List (String × Expr)
      intro xs S grp hsz hne
      cases xs with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨name, e⟩
        simp only [namedExprsDecorrelate, evalNamedExprs,
          ihExpr (by simp at hsz; omega) e S grp (Nat.le_refl _) hne,
          ihNamed (by simp at hsz; omega) rest S grp (Nat.le_refl _) hne]
    · -- List (Expr × Expr)
      intro arms S grp hsz hne
      cases arms with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨c, v⟩
        simp only [armsDecorrelate, evalArms,
          ihExpr (by simp at hsz; omega) c S grp (Nat.le_refl _) hne,
          ihExpr (by simp at hsz; omega) v S grp (Nat.le_refl _) hne,
          ihArms (by simp at hsz; omega) rest S grp (Nat.le_refl _) hne]
    · -- List (Expr × String)
      intro its S grp hsz hne
      cases its with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨e, name⟩
        simp only [itemsDecorrelate, evalItems,
          ihExpr (by simp at hsz; omega) e S grp (Nat.le_refl _) hne,
          ihItems (by simp at hsz; omega) rest S grp (Nat.le_refl _) hne]
    · -- Item
      intro it S cur hsz
      cases it with
      | table _ => rfl
      | derived q =>
        simp only [Item.decorrelate, evalItem,
          ihSelect (by simp at hsz; omega) q S (Nat.le_refl _)]
      | lateral q =>
        simp only [Item.decorrelate]
        have hlen : S.length + 1 = (S ++ [cur]).length := by simp
        have hq : evalSelect db (S ++ [cur]) (q.decorrelate (S.length + 1)) =
            evalSelect db (S ++ [cur]) q := by
          rw [hlen]
          exact ihSelect (by simp at hsz; omega) q (S ++ [cur]) (Nat.le_refl _)
        split
        · rename_i hno
          rw [← evalItem_lateral_to_derived db S cur (q.decorrelate (S.length + 1)) hno]
          simp only [evalItem, hq]
        · simp only [evalItem, hq]
      | unnest e =>
        simp only [Item.decorrelate, evalItem]
        have hlen : S.length + 1 = (S ++ [cur]).length := by simp
        rw [hlen, ihExpr (by simp at hsz; omega) e (S ++ [cur]) [] (Nat.le_refl _) (Or.inr rfl)]
      | recTrail et near far eid tt tk tc md sk sc prior kf =>
        simp only [Item.decorrelate, evalItem]
        have hlen : S.length + 1 = (S ++ [cur]).length := by simp
        have hkf : ∀ (l : List (Nat × Expr)), sizeOf l ≤ sizeOf kf →
            evalKeyFilters db (S ++ [cur]) [] (keyFiltersDecorrelate (S ++ [cur]).length l) =
            evalKeyFilters db (S ++ [cur]) [] l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons p rest ihl =>
            intro hszl
            cases p with | mk idx e =>
            simp only [keyFiltersDecorrelate, evalKeyFilters]
            have hszp : sizeOf e < sizeOf (Item.recTrail et near far eid tt tk tc md sk sc prior kf) := by
              have : sizeOf e < sizeOf ((idx, e) :: rest) := by simp; omega
              simp; omega
            have hszr : sizeOf rest ≤ sizeOf kf := by simp at hszl ⊢; omega
            rw [ihExpr (by omega) e (S ++ [cur]) [] (Nat.le_refl _) (Or.inr rfl), ihl hszr]
        rw [hlen,
          ihVals (by simp at hsz; omega) sk (S ++ [cur]) [] (Nat.le_refl _) (Or.inr rfl),
          ihNamed (by simp at hsz; omega) sc (S ++ [cur]) [] (Nat.le_refl _) (Or.inr rfl),
          ihValLists (by simp at hsz; omega) prior (S ++ [cur]) [] (Nat.le_refl _) (Or.inr rfl),
          hkf kf (Nat.le_refl _)]
      | magicRecTrail seed et near far eid tt tk tc md kf =>
        simp only [Item.decorrelate, evalItem]
        have hkf : ∀ (l : List (Nat × Expr)), sizeOf l ≤ sizeOf kf →
            evalKeyFilters db S [] (keyFiltersDecorrelate S.length l) =
            evalKeyFilters db S [] l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons p rest ihl =>
            intro hszl
            cases p with | mk idx e =>
            simp only [keyFiltersDecorrelate, evalKeyFilters]
            have hszp : sizeOf e < sizeOf (Item.magicRecTrail seed et near far eid tt tk tc md kf) := by
              have : sizeOf e < sizeOf ((idx, e) :: rest) := by simp; omega
              simp; omega
            have hszr : sizeOf rest ≤ sizeOf kf := by simp at hszl ⊢; omega
            rw [ihExpr (by omega) e S [] (Nat.le_refl _) (Or.inr rfl), ihl hszr]
        rw [ihSelect (by simp at hsz; omega) seed S (Nat.le_refl _), hkf kf (Nat.le_refl _)]
    · -- List Item
      intro is S acc hsz
      cases is with
      | nil => rfl
      | cons i rest =>
        simp only [itemListDecorrelate, crossItems]
        have hstep :
            (acc.flatMap fun cur => (evalItem db S cur (i.decorrelate S.length)).map fun row => cur ++ [row]) =
            (acc.flatMap fun cur => (evalItem db S cur i).map fun row => cur ++ [row]) := by
          apply flatMap_congr
          intro cur _
          rw [ihItem (by simp at hsz; omega) i S cur (Nat.le_refl _)]
        rw [hstep]
        exact ihCross (by simp at hsz; omega) rest S _ (Nat.le_refl _)
    · -- List From
      intro fs S acc hsz
      cases fs with
      | nil => rfl
      | cons f rest =>
        cases f with
        | item i =>
          simp only [fromsDecorrelate, evalFroms]
          have hstep :
              (acc.flatMap fun cur => (evalItem db S cur (i.decorrelate S.length)).map fun row => cur ++ [row]) =
              (acc.flatMap fun cur => (evalItem db S cur i).map fun row => cur ++ [row]) := by
            apply flatMap_congr
            intro cur _
            rw [ihItem (by simp at hsz; omega) i S cur (Nat.le_refl _)]
          rw [hstep]
          exact ihFroms (by simp at hsz; omega) rest S _ (Nat.le_refl _)
        | leftJoin is on =>
          simp only [fromsDecorrelate, evalFroms]
          have hstep :
              (acc.flatMap fun cur =>
                let ms := (crossItems db S (itemListDecorrelate S.length is) [cur]).filter fun lv' =>
                  isTrue (evalExpr db (S ++ [lv']) [] (on.decorrelate (S.length + 1)))
                if ms.isEmpty then [cur ++ (itemListDecorrelate S.length is).map fun _ => nullRow] else ms) =
              (acc.flatMap fun cur =>
                let ms := (crossItems db S is [cur]).filter fun lv' =>
                  isTrue (evalExpr db (S ++ [lv']) [] on)
                if ms.isEmpty then [cur ++ is.map fun _ => nullRow] else ms) := by
            apply flatMap_congr
            intro cur _
            have hlen := itemListDecorrelate_map_nullRow (α := α) S.length is
            have hms :
                (crossItems db S (itemListDecorrelate S.length is) [cur]).filter
                  (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (on.decorrelate (S.length + 1)))) =
                (crossItems db S is [cur]).filter
                  (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
              rw [ihCross (by simp at hsz; omega) is S [cur] (Nat.le_refl _)]
              apply List.filter_congr
              intro lv' _
              have hl : S.length + 1 = (S ++ [lv']).length := by simp
              rw [hl, ihExpr (by simp at hsz; omega) on (S ++ [lv']) [] (Nat.le_refl _) (Or.inr rfl)]
            rw [hms, hlen]
          rw [hstep]
          exact ihFroms (by simp at hsz; omega) rest S _ (Nat.le_refl _)
    · -- Select
      intro q S hsz
      cases q with
      | mk d items froms filter grp ord off lim =>
        have hsz_items : sizeOf items < n := by simp at hsz; omega
        have hsz_froms : sizeOf froms < n := by simp at hsz; omega
        have hsz_filt : sizeOf filter < n := by simp at hsz; omega
        have hsz_grp : ∀ ks, grp = some ks → sizeOf ks < n := by
          intro ks hks; subst hks; simp at hsz; omega
        clear hsz
        simp only [Select.decorrelate]
        apply evalSelect_mk_congr
        · rw [ihFroms hsz_froms froms S [[]] (Nat.le_refl _)]
          apply List.filter_congr
          intro cur _
          have hl : S.length + 1 = (S ++ [cur]).length := by simp
          rw [hl, holdsAll_eq_evalValues, holdsAll_eq_evalValues,
            ihVals hsz_filt filter (S ++ [cur]) [] (Nat.le_refl _) (Or.inr rfl)]
        · intro kept
          cases grp with
          | none => rfl
          | some ks =>
            have hks_sz : sizeOf ks < n := hsz_grp ks rfl
            cases ks with
            | nil => rfl
            | cons k kt =>
              simp only [optExprsDecorrelate, exprsDecorrelate]
              have hfn :
                  (fun cur => evalKeys db (S ++ [cur]) (k.decorrelate (S.length + 1) :: exprsDecorrelate (S.length + 1) kt)) =
                  (fun cur => evalKeys db (S ++ [cur]) (k :: kt)) := by
                funext cur
                have hl : S.length + 1 = (S ++ [cur]).length := by simp
                rw [hl, evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                exact ihVals hks_sz (k :: kt) (S ++ [cur]) [] (Nat.le_refl _) (Or.inr rfl)
              rw [hfn]
        · intro p
          have hl : S.length + 1 = (S ++ [p.1]).length := by simp
          rw [hl]
          exact ihItems hsz_items items (S ++ [p.1]) p.2 (Nat.le_refl _) (Or.inl (by simp))
      | unionAll names a b =>
        simp only [Select.decorrelate, evalSelect,
          ihSelect (by simp at hsz; omega) a S (Nat.le_refl _),
          ihSelect (by simp at hsz; omega) b S (Nat.le_refl _)]

/-- **Soundness of `decorrelateSql`:**
The bottom-up uncorrelated `LATERAL` elimination pass preserves exact bag semantics,
multiplicities, NULL handling, and row order across arbitrarily nested queries. -/
theorem decorrelateSql_sound (db : Tables α) (q : Query) :
    evalQuery db (decorrelateSql q) = evalQuery db q :=
  (decorrelate_aux db (sizeOf q)).2.2.2.2.2.2.2.2.2 q [] (Nat.le_refl _)

end DecorrelateSound

end CypherLean.Sql
