import CypherLean.Sql.Traverse

/-!
# Derived-Table Flattening and Predicate Pushdown

Two exact `evalQuery`-preserving optimizations on derived tables:

1. **Plain derived-table flattening (`flattenPlainDerived`)**: merges a plain
   derived table `FROM (SELECT iitems FROM ifroms WHERE ifilt)` (no `DISTINCT`,
   `GROUP BY`, `ORDER BY`, `OFFSET`/`LIMIT`) into the enclosing `SELECT` by
   substituting `(lvl, 0, c)` with the projected expression for `c` in `iitems`
   and combining `ifilt` with the outer `WHERE`.
2. **Predicate pushdown (`pushdownDerivedFilter`)**: pushes outer `WHERE`
   conjuncts below a derived-table barrier:
   - into `GROUP BY (k :: ks)` when the conjunct depends only on projected
     `GROUP BY` key expressions (constant within each group, so filtering
     commutes with `groupBy`);
   - into `DISTINCT` when the conjunct depends only on projected columns
     (filtering commutes with `uniqueBy id`);
   - into `UNION ALL` (pushing the column-mapped conjunct into both branches).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Pure expressions & structural expression equality -/

mutual
/-- `exprPure e = true` iff `e` contains neither aggregates (`countStar`, `agg`)
nor subqueries (`exists`, `sub`). Such expressions depend only on the stack `S`
and are independent of the group `g` and of stack levels beyond their columns. -/
def exprPure : Expr → Bool
  | .col _ _ _ | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprPure a && exprPure b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => exprPure a
  | .caseWhen arms otherwise => armsPure arms && exprPure otherwise
  | .fn _ args | .array args => exprsPure args
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

def exprsPure : List Expr → Bool
  | [] => true
  | e :: es => exprPure e && exprsPure es

def armsPure : List (Expr × Expr) → Bool
  | [] => true
  | (c, t) :: rest => exprPure c && exprPure t && armsPure rest
end

mutual
/-- Structural equality test on `Expr` (returns `false` on subqueries). -/
def exprEq (a b : Expr) : Bool :=
  match a with
  | .col l1 p1 c1 => match b with | .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2 | _ => false
  | .lit v1 => match b with | .lit v2 => v1 == v2 | _ => false
  | .cmp o1 a1 b1 => match b with | .cmp o2 a2 b2 => o1 == o2 && exprEq a1 a2 && exprEq b1 b2 | _ => false
  | .arith o1 a1 b1 => match b with | .arith o2 a2 b2 => o1 == o2 && exprEq a1 a2 && exprEq b1 b2 | _ => false
  | .and a1 b1 => match b with | .and a2 b2 => exprEq a1 a2 && exprEq b1 b2 | _ => false
  | .or a1 b1 => match b with | .or a2 b2 => exprEq a1 a2 && exprEq b1 b2 | _ => false
  | .not a1 => match b with | .not a2 => exprEq a1 a2 | _ => false
  | .isNull a1 => match b with | .isNull a2 => exprEq a1 a2 | _ => false
  | .isNotNull a1 => match b with | .isNotNull a2 => exprEq a1 a2 | _ => false
  | .caseWhen arms1 o1 => match b with | .caseWhen arms2 o2 => armsEq arms1 arms2 && exprEq o1 o2 | _ => false
  | .size a1 => match b with | .size a2 => exprEq a1 a2 | _ => false
  | .abs a1 => match b with | .abs a2 => exprEq a1 a2 | _ => false
  | .strPred o1 a1 b1 => match b with | .strPred o2 a2 b2 => o1 == o2 && exprEq a1 a2 && exprEq b1 b2 | _ => false
  | .fn n1 as1 => match b with | .fn n2 as2 => n1 == n2 && exprsEq as1 as2 | _ => false
  | .countStar => match b with | .countStar => true | _ => false
  | .agg f1 a1 => match b with | .agg f2 a2 => f1 == f2 && exprEq a1 a2 | _ => false
  | .array as1 => match b with | .array as2 => exprsEq as1 as2 | _ => false
  | .exists _ => false
  | .sub _ => false

def exprsEq : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => exprEq a b && exprsEq as bs
  | _, _ => false

def armsEq : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (c1, t1) :: r1, (c2, t2) :: r2 => exprEq c1 c2 && exprEq t1 t2 && armsEq r1 r2
  | _, _ => false
end

mutual
private theorem exprEq_eq : ∀ (a b : Expr), exprEq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | (simp only [exprEq] at h; cases h)
    | (simp only [exprEq, Bool.and_eq_true, beq_iff_eq] at h
       try (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
       try (subst h; rfl)
       try (obtain ⟨⟨rfl, ha⟩, hb⟩ := h; rw [exprEq_eq _ _ ha, exprEq_eq _ _ hb])
       try (obtain ⟨ha, hb⟩ := h; rw [exprEq_eq _ _ ha, exprEq_eq _ _ hb])
       try (obtain ⟨ha, hb⟩ := h; rw [armsEq_eq _ _ ha, exprEq_eq _ _ hb])
       try (obtain ⟨rfl, ha⟩ := h; rw [exprEq_eq _ _ ha])
       try (obtain ⟨rfl, has⟩ := h; rw [exprsEq_eq _ _ has])
       try (rw [exprEq_eq _ _ h])
       try (rw [exprsEq_eq _ _ h]))

private theorem exprsEq_eq : ∀ (a b : List Expr), exprsEq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [exprsEq, Bool.and_eq_true] at h
    rw [exprEq_eq x y h.1, exprsEq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem armsEq_eq : ∀ (a b : List (Expr × Expr)), armsEq a b = true → a = b
  | [], [], _ => rfl
  | (c1, t1) :: r1, (c2, t2) :: r2, h => by
    simp only [armsEq, Bool.and_eq_true] at h
    rw [exprEq_eq c1 c2 h.1.1, exprEq_eq t1 t2 h.1.2, armsEq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h
end

/-! ## Lookup & substitution helpers -/

/-- Lookup the expression bound to output column `c` in `iitems`. -/
def lookupItemExpr (iitems : List (Expr × String)) (c : String) : Option Expr :=
  (iitems.find? (·.2 == c)).map Prod.fst

/-- Substitute `(lvl, 0, c)` with `lookupItemExpr iitems c` (or `.lit .null` if absent). -/
def substDerivedCol (lvl : Nat) (iitems : List (Expr × String)) : Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl && p == 0 then
      match lookupItemExpr iitems c with
      | some e => e
      | none => .lit .null
    else .col l p c

/-- Check that every level-`lvl` reference is at position 0. -/
def onlyPos0At (lvl : Nat) : Nat → Nat → String → Bool :=
  fun l p _ => if l == lvl then p == 0 else true

/-- Check that every item in `iitems` is pure and only reads levels `≤ lvl`. -/
def itemsPureAt (lvl : Nat) (iitems : List (Expr × String)) : Bool :=
  iitems.all fun it => exprPure it.1 && Expr.allCols none (fun l _ _ => l <= lvl) 0 it.1

/-- Check that `e` is pure and every level-`lvl` reference is `(lvl, 0, c)` whose
projected expression `ie` in `iitems` satisfies `pred ie`. -/
def filterPushable (lvl : Nat) (iitems : List (Expr × String)) (pred : Expr → Bool) (e : Expr) : Bool :=
  exprPure e &&
  Expr.allCols none (fun l p c =>
    if l == lvl then
      p == 0 && match lookupItemExpr iitems c with
        | some ie => pred ie
        | none => true
    else l < lvl) (lvl + 1) e

/-- Check that `e` is pure and for `UNION ALL` with column names `names` and branches
`aitems`, `bitems`, every level-`lvl` ref `(lvl, 0, c)` maps to a pure level-`≤ lvl`
expression in both branches. -/
def lookupUnionExpr (names : List String) (items : List (Expr × String)) (c : String) : Option Expr :=
  match (names.zip items).find? (·.1 == c) with
  | some (_, (e, _)) => some e
  | none => none

def substUnionCol (lvl : Nat) (names : List String) (items : List (Expr × String)) :
    Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl && p == 0 then
      match lookupUnionExpr names items c with
      | some e => e
      | none => .lit .null
    else .col l p c

def unionFilterPushable (lvl : Nat) (names : List String)
    (aitems bitems : List (Expr × String)) (e : Expr) : Bool :=
  exprPure e &&
  Expr.allCols none (fun l p c =>
    if l == lvl then
      p == 0 &&
      (match lookupUnionExpr names aitems c with
       | some ie => exprPure ie && Expr.allCols none (fun l' _ _ => l' <= lvl) 0 ie
       | none => true) &&
      (match lookupUnionExpr names bitems c with
       | some ie => exprPure ie && Expr.allCols none (fun l' _ _ => l' <= lvl) 0 ie
       | none => true)
    else l < lvl) (lvl + 1) e

/-! ## Transformations -/

def grpFlattenable : Option (List Expr) → Bool
  | none => true
  | some [] => false
  | some (_ :: _) => true

def grpColsPos0At (lvl : Nat) : Option (List Expr) → Bool
  | none => true
  | some ks => exprsAllCols none (onlyPos0At lvl) (lvl + 1) ks

/-- **Pass 1: Flatten a plain derived table** `[.item (.derived inner)]` into its
enclosing `SELECT` when `inner` has no `DISTINCT`, `GROUP BY`, `ORDER BY`, `OFFSET`,
or `LIMIT`, and `outer.grp` is `none` or `some (k :: ks)`. -/
def flattenPlainDerived (lvl : Nat) : Select → Select
  | q@(.mk d items [.item (.derived (.mk false iitems ifroms ifilt none [] 0 none))] filter grp ord off lim) =>
    if !ifroms.isEmpty && grpFlattenable grp && itemsPureAt lvl iitems &&
        itemsAllCols none (onlyPos0At lvl) (lvl + 1) items &&
        exprsAllCols none (onlyPos0At lvl) (lvl + 1) filter &&
        grpColsPos0At lvl grp then
      let f := substDerivedCol lvl iitems
      let items' := itemsMapCols none f (lvl + 1) items
      let filter' := ifilt ++ exprsMapCols none f (lvl + 1) filter
      let grp' := grp.map (exprsMapCols none f (lvl + 1))
      .mk d items' ifroms filter' grp' ord off lim
    else q
  | q => q

/-- **Pass 2: Push outer `WHERE` conjuncts into derived tables** (`GROUP BY`,
`DISTINCT`, or `UNION ALL`). -/
def pushdownDerivedFilter (lvl : Nat) : Select → Select
  -- 2a. Push key-determined predicates below non-empty `GROUP BY`
  | q@(.mk d items [.item (.derived (.mk false iitems ifroms ifilt (some (k :: ks)) [] 0 none))]
      filter grp ord off lim) =>
    let keyPred (ie : Expr) : Bool :=
      exprPure ie && Expr.allCols none (fun l _ _ => l <= lvl) 0 ie &&
      (k :: ks).any (exprEq ie)
    let part := filter.partition (filterPushable lvl iitems keyPred)
    if part.1.isEmpty then q
    else
      let pushed := exprsMapCols none (substDerivedCol lvl iitems) (lvl + 1) part.1
      let inner' := Select.mk false iitems ifroms (ifilt ++ pushed) (some (k :: ks)) [] 0 none
      .mk d items [.item (.derived inner')] part.2 grp ord off lim
  -- 2b. Push predicates below `SELECT DISTINCT`
  | q@(.mk d items [.item (.derived (.mk true iitems ifroms ifilt none [] 0 none))]
      filter grp ord off lim) =>
    let projPred (ie : Expr) : Bool :=
      exprPure ie && Expr.allCols none (fun l _ _ => l <= lvl) 0 ie
    let part := filter.partition (filterPushable lvl iitems projPred)
    if part.1.isEmpty then q
    else
      let pushed := exprsMapCols none (substDerivedCol lvl iitems) (lvl + 1) part.1
      let inner' := Select.mk true iitems ifroms (ifilt ++ pushed) none [] 0 none
      .mk d items [.item (.derived inner')] part.2 grp ord off lim
  -- 2c. Push predicates into both branches of `UNION ALL`
  | q@(.mk d items [.item (.derived (.unionAll names
      (.mk false aitems afroms afilt none [] 0 none)
      (.mk false bitems bfroms bfilt none [] 0 none)))]
      filter grp ord off lim) =>
    if aitems.length == names.length && bitems.length == names.length then
      let part := filter.partition (unionFilterPushable lvl names aitems bitems)
      if part.1.isEmpty then q
      else
        let pushA := exprsMapCols none (substUnionCol lvl names aitems) (lvl + 1) part.1
        let pushB := exprsMapCols none (substUnionCol lvl names bitems) (lvl + 1) part.1
        let a' := Select.mk false aitems afroms (afilt ++ pushA) none [] 0 none
        let b' := Select.mk false bitems bfroms (bfilt ++ pushB) none [] 0 none
        .mk d items [.item (.derived (.unionAll names a' b'))] part.2 grp ord off lim
    else q
  | q => q

/-- **`derivedFlatten`**: bottom-up derived-table flattening and predicate pushdown. -/
def derivedFlatten (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (fun lvl s =>
    pushdownDerivedFilter lvl (flattenPlainDerived lvl s)) 0

/-! ## Output names -/

theorem flattenPlainDerived_outputNames (lvl : Nat) (q : Select) :
    (flattenPlainDerived lvl q).outputNames = q.outputNames := by
  unfold flattenPlainDerived
  split
  · dsimp only
    split
    · simp [Select.outputNames, itemsMapCols_names]
    · rfl
  · rfl

theorem pushdownDerivedFilter_outputNames (lvl : Nat) (q : Select) :
    (pushdownDerivedFilter lvl q).outputNames = q.outputNames := by
  unfold pushdownDerivedFilter
  split
  · dsimp only; split <;> rfl
  · dsimp only; split <;> rfl
  · split
    · dsimp only; split <;> rfl
    · rfl
  · rfl

theorem derivedFlatten_outputNames (q : Query) :
    (derivedFlatten q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl s => by
    rw [pushdownDerivedFilter_outputNames, flattenPlainDerived_outputNames]) 0 q

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ### Pure expression evaluation independence -/

mutual
private theorem evalExpr_ext_of_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (e : Expr) (d : Nat),
      Expr.allCols none (fun l _ _ => l < bound) d e = true →
      exprPure e = true →
      evalExpr db S₂ g₂ e = evalExpr db S₁ g₁ e
  | .col l p c, _, hcol, _ => by
    simp only [Expr.allCols, decide_eq_true_eq] at hcol
    simp only [evalExpr, lookupCol, hpref l hcol]
  | .lit _, _, _, _ => rfl
  | .cmp op a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .arith op a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .and a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .or a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .not a, d, hcol, hp => by
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .isNull a, d, hcol, hp => by
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .isNotNull a, d, hcol, hp => by
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .caseWhen arms o, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalArms_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref arms d hcol.1 hp.1,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref o d hcol.2 hp.2]
  | .size a, d, hcol, hp => by
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .abs a, d, hcol, hp => by
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .strPred op a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .fn name args, d, hcol, hp => by
    simp only [evalExpr, evalValues_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref args d hcol hp]
  | .array args, d, hcol, hp => by
    simp only [evalExpr, evalValues_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref args d hcol hp]
  | .countStar, _, _, hp => by cases hp
  | .agg _ _, _, _, hp => by cases hp
  | .exists _, _, _, hp => by cases hp
  | .sub _, _, _, hp => by cases hp

private theorem evalValues_ext_of_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (es : List Expr) (d : Nat),
      exprsAllCols none (fun l _ _ => l < bound) d es = true →
      exprsPure es = true →
      evalValues db S₂ g₂ es = evalValues db S₁ g₁ es
  | [], _, _, _ => rfl
  | e :: es, d, hcol, hp => by
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [evalValues, evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref e d hcol.1 hp.1,
      evalValues_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref es d hcol.2 hp.2]

private theorem evalArms_ext_of_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (arms : List (Expr × Expr)) (d : Nat),
      armsAllCols none (fun l _ _ => l < bound) d arms = true →
      armsPure arms = true →
      evalArms db S₂ g₂ arms = evalArms db S₁ g₁ arms
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, ha, hpa => by
    simp only [armsAllCols, Bool.and_eq_true] at ha
    simp only [armsPure, Bool.and_eq_true] at hpa
    simp only [evalArms,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref c d ha.1.1 hpa.1.1,
      evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref t d ha.1.2 hpa.1.2,
      evalArms_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref rest d ha.2 hpa.2]
end

/-! ### `lookupCell` on `evalItems` -/

private theorem lookupCell_evalItems (db : Tables α) (S : Stack α) (g : List (Level α))
    (iitems : List (Expr × String)) (c : String) :
    lookupCell (evalItems db S g iitems) c =
      match lookupItemExpr iitems c with
      | some e => evalExpr db S g e
      | none => none := by
  induction iitems with
  | nil => rfl
  | cons it rest ih =>
    rcases it with ⟨e, name⟩
    simp only [evalItems, lookupCell, lookupItemExpr, List.find?_cons]
    cases h : (name == c) with
    | true => rfl
    | false => exact ih

private theorem lookupCell_zip_evalItems (db : Tables α) (S : Stack α) (g : List (Level α)) :
    ∀ (names : List String) (iitems : List (Expr × String)) (c : String),
      iitems.length = names.length →
      lookupCell (names.zip ((evalItems db S g iitems).map Prod.snd)) c =
        match lookupUnionExpr names iitems c with
        | some e => evalExpr db S g e
        | none => none
  | [], [], _, _ => rfl
  | n :: ns, (e, _) :: rest, c, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [evalItems, List.map_cons, List.zip_cons_cons, lookupCell, lookupUnionExpr, List.find?_cons]
    cases h : (n == c) with
    | true => rfl
    | false => exact lookupCell_zip_evalItems db S g ns rest c hlen
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen => by simp at hlen

/-! ### `MapColsSpec` for `substDerivedCol` -/

private def DerivedFlatRel (db : Tables α) (lvl : Nat) (iitems : List (Expr × String))
    (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    lv₁ = [lookupCell (evalItems db (S₂.take (lvl + 1)) [lv₂] iitems)]

private theorem derivedFlat_spec (db : Tables α) (lvl : Nat) (iitems : List (Expr × String))
    (hpure : itemsPureAt lvl iitems = true) :
    MapColsSpec db none (onlyPos0At lvl) (substDerivedCol lvl iitems)
      (DerivedFlatRel db lvl iitems) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
    · by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hoth l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      have htake : (S₂ ++ [lv]).take (lvl + 1) = S₂.take (lvl + 1) :=
        List.take_append_of_le_length (by omega)
      rw [htake]
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ g₂ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    simp only [substDerivedCol]
    by_cases hl : l = lvl
    · subst hl
      simp only [onlyPos0At, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hpred
      subst hpred
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          have hlv1 := hlv lv₁ lv₂ h1 h2
          subst hlv1
          simp only [evalExpr, lookupCol, h1, List.getElem?_cons_zero]
          rw [lookupCell_evalItems]
          cases hlk : lookupItemExpr iitems c with
          | none => simp [evalExpr, Scalar.ofLit_null]
          | some ie =>
            have hie_mem : ∃ n, (ie, n) ∈ iitems := by
              unfold lookupItemExpr at hlk
              cases hf : iitems.find? (·.2 == c) with
              | none => rw [hf] at hlk; cases hlk
              | some pair =>
                rw [hf] at hlk; simp only [Option.map, Option.some.injEq] at hlk
                subst hlk
                exact ⟨pair.2, List.mem_of_find?_eq_some hf⟩
            obtain ⟨n, hmem⟩ := hie_mem
            have hp := List.all_eq_true.mp hpure (ie, n) hmem
            simp only [Bool.and_eq_true] at hp
            have hcol_lt : Expr.allCols none (fun l' _ _ => decide (l' < l + 1)) 0 ie = true := by
              have hle_lt : (fun (l' : Nat) (_ : Nat) (_ : String) => decide (l' ≤ l)) =
                  (fun l' _ _ => decide (l' < l + 1)) := by
                funext l' _ _; apply Bool.eq_iff_iff.mpr; simp [Nat.lt_succ_iff]
              simpa [hle_lt] using hp.2
            exact evalExpr_ext_of_pure db (S₂.take (l + 1)) S₂ [lv₂] g₂ (l + 1)
              (fun j hj => List.getElem?_take_of_lt hj) ie 0 hcol_lt hp.1
    · have hlf : (l == lvl) = false := beq_eq_false_iff_ne.mpr hl
      simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, hoth l hl]

/-! ### `groupBy` commutation lemmas -/

private theorem groupBy_map_key {β γ κ : Type} [DecidableEq κ]
    (h : β → γ) (key : γ → κ) (xs : List β) :
    groupBy key (xs.map h) = (groupBy (fun x => key (h x)) xs).map (List.map h) := by
  have haux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy key (xs.map h) = (groupBy (fun x => key (h x)) xs).map (List.map h) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [List.map_cons, groupBy]
        have h1 : (rest.map h).filter (fun y => decide (key y = key (h x))) =
            (rest.filter (fun y => decide (key (h y) = key (h x)))).map h := by
          rw [List.filter_map]; rfl
        have h2 : (rest.map h).filter (fun y => !decide (key y = key (h x))) =
            (rest.filter (fun y => !decide (key (h y) = key (h x)))).map h := by
          rw [List.filter_map]; rfl
        rw [h1, h2]
        congr 1
        exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega))
  exact haux xs.length xs (Nat.le_refl _)

private theorem groupBy_nonempty {β κ : Type} [DecidableEq κ] (key : β → κ) (xs : List β) :
    ∀ g ∈ groupBy key xs, g ≠ [] ∧ ∀ x ∈ g, key x = key (g.headD x) := by
  have haux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g ∈ groupBy key xs, g ≠ [] ∧ ∀ x ∈ g, key x = key (g.headD x) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hrest
        · refine ⟨List.cons_ne_nil _ _, fun y hy => ?_⟩
          simp only [List.headD_cons]
          rcases List.mem_cons.mp hy with rfl | hf
          · rfl
          · have := (List.mem_filter.mp hf).2
            simpa using this
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) g hrest
  exact haux xs.length xs (Nat.le_refl _)

private theorem groupBy_filter_of_key_const {β κ : Type} [DecidableEq κ]
    (key : β → κ) (P : β → Bool) (hconst : ∀ a b, key a = key b → P a = P b) (xs : List β) :
    groupBy key (xs.filter P) =
      (groupBy key xs).filter fun g => match g with | a :: _ => P a | [] => false := by
  have haux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy key (xs.filter P) =
        (groupBy key xs).filter fun g => match g with | a :: _ => P a | [] => false := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [List.filter_cons, groupBy]
        have hlen_rest : (rest.filter fun y => !decide (key y = key x)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)
        by_cases hpx : P x = true
        · simp only [hpx, ↓reduceIte, groupBy]
          congr 1
          · congr 1
            rw [List.filter_filter]
            apply List.filter_congr; intro y _
            by_cases hk : key y = key x
            · simp [hk, (hconst y x hk).trans hpx]
            · simp [hk]
          · have hcomm : (rest.filter P).filter (fun y => !decide (key y = key x)) =
                (rest.filter (fun y => !decide (key y = key x))).filter P := by
              rw [List.filter_filter, List.filter_filter]
              apply List.filter_congr; intro y _; exact Bool.and_comm _ _
            rw [hcomm]
            exact ih _ hlen_rest
        · have hpxf : P x = false := Bool.eq_false_iff.mpr hpx
          simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
          have hdrop : rest.filter P = (rest.filter (fun y => !decide (key y = key x))).filter P := by
            rw [List.filter_filter]
            apply List.filter_congr; intro y _
            by_cases hk : key y = key x
            · simp [hk, (hconst y x hk).trans hpxf]
            · simp [hk]
          rw [hdrop]
          exact ih _ hlen_rest
  exact haux xs.length xs (Nat.le_refl _)

/-! ### `uniqueBy id` commutation with `filter` -/

private theorem uniqueBy_id_filter {γ : Type} [DecidableEq γ] (P : γ → Bool) (xs : List γ) :
    uniqueBy id (xs.filter P) = (uniqueBy id xs).filter P := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, uniqueBy]
    cases hpx : P x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact ih
      · simp [List.filter_cons, hpx, ih]
    | true =>
      simp only [↓reduceIte, uniqueBy]
      have hany : ((xs.filter P).any fun y => decide (id y = id x)) =
          (xs.any fun y => decide (id y = id x)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, id_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨y, ⟨hy, _⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨hy, hpx⟩, rfl⟩
      rw [hany]
      split
      · exact ih
      · simp [List.filter_cons, hpx, ih]

/-! ### Soundness of `flattenPlainDerived` -/

theorem flattenPlainDerived_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (flattenPlainDerived S.length q) = evalSelect db S q := by
  unfold flattenPlainDerived
  split
  · rename_i d items iitems ifroms ifilt filter grp ord off lim
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨_, hgrpOk⟩, hiPure⟩, hItems⟩, hFilter⟩, hGrpCols⟩ := hcond
      let lvl := S.length
      let f := substDerivedCol lvl iitems
      let mkRow : Level α → Level α := fun lv => [lookupCell (evalItems db (S ++ [lv]) [lv] iitems)]
      have hrel : ∀ lv : Level α, DerivedFlatRel db lvl iitems (lvl + 1) (S ++ [mkRow lv]) (S ++ [lv]) := by
        intro lv
        refine ⟨by simp, by simp [lvl], fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
        · by_cases hlt : l < S.length
          · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
          · have hge : S.length + 1 ≤ l := by omega
            rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        · simp only [lvl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; rw [← h2]
          have htake : (S ++ [lv]).take (S.length + 1) = S ++ [lv] := by
            rw [List.take_of_length_le (by simp)]
          rw [htake]
      have hspec := derivedFlat_spec db lvl iitems hiPure
      -- Evaluate inner derived table
      have hfroms : evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt none [] 0 none))] [[]] =
          ((evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt).map mkRow := by
        simp [evalFroms, evalItem, evalSelect, orderRows_nil, window, List.map_map, Function.comp_def, mkRow]
      have hfilt_eq : ∀ lv : Level α,
          holdsAll db (S ++ [lv]) (exprsMapCols none f (lvl + 1) filter) =
          holdsAll db (S ++ [mkRow lv]) filter := by
        intro lv
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
        exact congrArg (·.all isTrue) (evalValues_mapCols hspec (hrel lv) .nil filter hFilter)
      have hkept : ((evalFroms db S ifroms [[]]).filter fun lv =>
            holdsAll db (S ++ [lv]) (ifilt ++ exprsMapCols none f (lvl + 1) filter)).map mkRow =
          (evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt none [] 0 none))] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter := by
        rw [hfroms, List.filter_map, List.filter_filter]
        congr 1; apply List.filter_congr; intro lv _
        simp only [holdsAll_append, Function.comp_def, hfilt_eq lv, Bool.and_comm]
      have hgrp_items : ∀ (hd : Level α) (g : List (Level α)),
          evalItems db (S ++ [hd]) g (itemsMapCols none f (lvl + 1) items) =
          evalItems db (S ++ [mkRow hd]) (g.map mkRow) items := by
        intro hd g
        have hfg : Forall2 (fun l1 l2 => DerivedFlatRel db lvl iitems (lvl + 1)
            ((S ++ [mkRow hd]).dropLast ++ [l1]) ((S ++ [hd]).dropLast ++ [l2])) (g.map mkRow) g := by
          have hdl : ∀ (x : Level α), (S ++ [x]).dropLast = S := by
            intro x; induction S with | nil => rfl | cons s ss ih => simp [List.dropLast, ih]
          rw [hdl (mkRow hd), hdl hd]
          induction g with
          | nil => exact .nil
          | cons l ls ih => exact .cons (hrel l) ih
        exact evalItems_mapCols hspec (hrel hd) hfg items hItems
      -- Compare `evalSelect` by cases on `grp`
      cases grp with
      | none =>
        simp only [Option.map_none, evalSelect]
        have hout_eq : (List.map (fun p => evalItems db (S ++ [p.1]) p.2 (itemsMapCols none f (lvl + 1) items))
              (List.map (fun lv => (lv, [lv]))
                ((evalFroms db S ifroms [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) (ifilt ++ exprsMapCols none f (lvl + 1) filter)))) =
            List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
              (List.map (fun lv => (lv, [lv]))
                ((evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt none [] 0 none))] [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) filter)) := by
          rw [← hkept]
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left; intro lv _
          exact hgrp_items lv [lv]
        dsimp only [f, lvl] at hout_eq
        congr 1; congr 1
        cases d with
        | false => exact hout_eq
        | true => exact congrArg (uniqueBy id) hout_eq
      | some ks =>
        cases ks with
        | nil => simp [grpFlattenable] at hgrpOk
        | cons k ks' =>
          simp only [Option.map_some, evalSelect]
          have hkeys_eq : ∀ lv : Level α,
              evalKeys db (S ++ [lv]) (exprsMapCols none f (lvl + 1) (k :: ks')) =
              evalKeys db (S ++ [mkRow lv]) (k :: ks') := by
            intro lv
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_mapCols hspec (hrel lv) .nil (k :: ks') hGrpCols
          have hgb : groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
              (((evalFroms db S ifroms [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (ifilt ++ exprsMapCols none f (lvl + 1) filter)).map mkRow) =
              (groupBy (fun lv => evalKeys db (S ++ [lv]) (exprsMapCols none f (lvl + 1) (k :: ks')))
                ((evalFroms db S ifroms [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) (ifilt ++ exprsMapCols none f (lvl + 1) filter))).map (List.map mkRow) := by
            rw [groupBy_map_key]
            congr 1; congr 1; funext lv; exact (hkeys_eq lv).symm
          have hne_all := groupBy_nonempty
            (fun lv => evalKeys db (S ++ [lv]) (exprsMapCols none f (lvl + 1) (k :: ks')))
            ((evalFroms db S ifroms [[]]).filter fun lv =>
              holdsAll db (S ++ [lv]) (ifilt ++ exprsMapCols none f (lvl + 1) filter))
          have hout_eq : (List.map (fun p => evalItems db (S ++ [p.1]) p.2 (itemsMapCols none f (lvl + 1) items))
                (List.map (fun g => (g.headD [], g))
                  (groupBy (fun lv => evalKeys db (S ++ [lv]) (exprsMapCols none f (lvl + 1) (k :: ks')))
                    ((evalFroms db S ifroms [[]]).filter fun lv =>
                      holdsAll db (S ++ [lv]) (ifilt ++ exprsMapCols none f (lvl + 1) filter))))) =
              List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
                (List.map (fun g => (g.headD [], g))
                  (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                    ((evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt none [] 0 none))] [[]]).filter
                      fun lv => holdsAll db (S ++ [lv]) filter))) := by
            rw [← hkept, hgb]
            simp only [List.map_map, Function.comp_def]
            apply List.map_congr_left; intro g hg
            have hgne := (hne_all g hg).1
            cases g with
            | nil => exact absurd rfl hgne
            | cons hd tl =>
              simp only [List.map_cons, List.headD_cons]
              exact hgrp_items hd (hd :: tl)
          dsimp only [f, lvl] at hout_eq
          congr 1; congr 1
          cases d with
          | false => exact hout_eq
          | true => exact congrArg (uniqueBy id) hout_eq
    · rfl
  · rfl

/-! ### Generic pure-expression substitution lemma -/

mutual
private theorem mapCols_col_id : ∀ (e : Expr) (d : Nat), exprPure e = true →
    Expr.mapCols none Expr.col d e = e
  | .col _ _ _, _, _ | .lit _, _, _ => rfl
  | .cmp _ a b, d, hp | .arith _ a b, d, hp | .and a b, d, hp | .or a b, d, hp | .strPred _ a b, d, hp => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.mapCols, mapCols_col_id a d hp.1, mapCols_col_id b d hp.2]
  | .not a, d, hp | .isNull a, d, hp | .isNotNull a, d, hp | .size a, d, hp | .abs a, d, hp => by
    simp only [Expr.mapCols, mapCols_col_id a d hp]
  | .caseWhen arms o, d, hp => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.mapCols, armsMapCols_col_id arms d hp.1, mapCols_col_id o d hp.2]
  | .fn _ args, d, hp | .array args, d, hp => by
    simp only [Expr.mapCols, exprsMapCols_col_id args d hp]
  | .countStar, _, hp | .agg _ _, _, hp | .exists _, _, hp | .sub _, _, hp => by cases hp

private theorem exprsMapCols_col_id : ∀ (es : List Expr) (d : Nat), exprsPure es = true →
    exprsMapCols none Expr.col d es = es
  | [], _, _ => rfl
  | e :: es, d, hp => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsMapCols, mapCols_col_id e d hp.1, exprsMapCols_col_id es d hp.2]

private theorem armsMapCols_col_id : ∀ (arms : List (Expr × Expr)) (d : Nat), armsPure arms = true →
    armsMapCols none Expr.col d arms = arms
  | [], _, _ => rfl
  | (c, t) :: rest, d, hp => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsMapCols, mapCols_col_id c d hp.1.1, mapCols_col_id t d hp.1.2,
      armsMapCols_col_id rest d hp.2]
end

mutual
private theorem allCols_mono_pure (P Q : Nat → Nat → String → Bool)
    (himp : ∀ l p c, P l p c = true → Q l p c = true) :
    ∀ (e : Expr) (d : Nat), exprPure e = true → Expr.allCols none P d e = true →
      Expr.allCols none Q d e = true
  | .col l p c, _, _, hc => himp l p c hc
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hp, hc | .arith _ a b, d, hp, hc | .and a b, d, hp, hc
  | .or a b, d, hp, hc | .strPred _ a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc ⊢
    exact ⟨allCols_mono_pure P Q himp a d hp.1 hc.1, allCols_mono_pure P Q himp b d hp.2 hc.2⟩
  | .not a, d, hp, hc | .isNull a, d, hp, hc | .isNotNull a, d, hp, hc
  | .size a, d, hp, hc | .abs a, d, hp, hc => allCols_mono_pure P Q himp a d hp hc
  | .caseWhen arms o, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc ⊢
    exact ⟨armsAllCols_mono_pure P Q himp arms d hp.1 hc.1, allCols_mono_pure P Q himp o d hp.2 hc.2⟩
  | .fn _ args, d, hp, hc | .array args, d, hp, hc => exprsAllCols_mono_pure P Q himp args d hp hc
  | .countStar, _, hp, _ | .agg _ _, _, hp, _ | .exists _, _, hp, _ | .sub _, _, hp, _ => by cases hp

private theorem exprsAllCols_mono_pure (P Q : Nat → Nat → String → Bool)
    (himp : ∀ l p c, P l p c = true → Q l p c = true) :
    ∀ (es : List Expr) (d : Nat), exprsPure es = true → exprsAllCols none P d es = true →
      exprsAllCols none Q d es = true
  | [], _, _, _ => rfl
  | e :: es, d, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hc ⊢
    exact ⟨allCols_mono_pure P Q himp e d hp.1 hc.1, exprsAllCols_mono_pure P Q himp es d hp.2 hc.2⟩

private theorem armsAllCols_mono_pure (P Q : Nat → Nat → String → Bool)
    (himp : ∀ l p c, P l p c = true → Q l p c = true) :
    ∀ (arms : List (Expr × Expr)) (d : Nat), armsPure arms = true → armsAllCols none P d arms = true →
      armsAllCols none Q d arms = true
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, hp, hc => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨allCols_mono_pure P Q himp c d hp.1.1 hc.1.1,
      allCols_mono_pure P Q himp t d hp.1.2 hc.1.2⟩,
      armsAllCols_mono_pure P Q himp rest d hp.2 hc.2⟩
end

mutual
private theorem evalExpr_mapCols_pure (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool) (f : Nat → Nat → String → Expr)
    (hcol : ∀ l p c, P l p c = true → evalExpr db S₂ [] (f l p c) = lookupCol S₁ l p c) :
    ∀ (e : Expr) (d : Nat), exprPure e = true → Expr.allCols none P d e = true →
      evalExpr db S₂ [] (Expr.mapCols none f d e) = evalExpr db S₁ [] e
  | .col l p c, _, _, hc => by
    simp only [Expr.allCols] at hc
    simp only [Expr.mapCols, evalExpr]
    exact hcol l p c hc
  | .lit _, _, _, _ => rfl
  | .cmp op a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp.1 hc.1,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol b d hp.2 hc.2]
  | .arith op a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp.1 hc.1,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol b d hp.2 hc.2]
  | .and a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp.1 hc.1,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol b d hp.2 hc.2]
  | .or a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp.1 hc.1,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol b d hp.2 hc.2]
  | .not a, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp hc]
  | .isNull a, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp hc]
  | .isNotNull a, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp hc]
  | .caseWhen arms o, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalArms_mapCols_pure db S₁ S₂ P f hcol arms d hp.1 hc.1,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol o d hp.2 hc.2]
  | .size a, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp hc]
  | .abs a, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp hc]
  | .strPred op a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol a d hp.1 hc.1,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol b d hp.2 hc.2]
  | .fn name args, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalValues_mapCols_pure db S₁ S₂ P f hcol args d hp hc]
  | .array args, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalValues_mapCols_pure db S₁ S₂ P f hcol args d hp hc]
  | .countStar, _, hp, _ => by cases hp
  | .agg _ _, _, hp, _ => by cases hp
  | .exists _, _, hp, _ => by cases hp
  | .sub _, _, hp, _ => by cases hp

private theorem evalValues_mapCols_pure (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool) (f : Nat → Nat → String → Expr)
    (hcol : ∀ l p c, P l p c = true → evalExpr db S₂ [] (f l p c) = lookupCol S₁ l p c) :
    ∀ (es : List Expr) (d : Nat), exprsPure es = true → exprsAllCols none P d es = true →
      evalValues db S₂ [] (exprsMapCols none f d es) = evalValues db S₁ [] es
  | [], _, _, _ => rfl
  | e :: es, d, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hc
    simp only [exprsMapCols, evalValues,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol e d hp.1 hc.1,
      evalValues_mapCols_pure db S₁ S₂ P f hcol es d hp.2 hc.2]

private theorem evalArms_mapCols_pure (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool) (f : Nat → Nat → String → Expr)
    (hcol : ∀ l p c, P l p c = true → evalExpr db S₂ [] (f l p c) = lookupCol S₁ l p c) :
    ∀ (arms : List (Expr × Expr)) (d : Nat),
      armsPure arms = true → armsAllCols none P d arms = true →
      evalArms db S₂ [] (armsMapCols none f d arms) = evalArms db S₁ [] arms
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, hpa, hca => by
    simp only [armsPure, Bool.and_eq_true] at hpa
    simp only [armsAllCols, Bool.and_eq_true] at hca
    simp only [armsMapCols, evalArms,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol c d hpa.1.1 hca.1.1,
      evalExpr_mapCols_pure db S₁ S₂ P f hcol t d hpa.1.2 hca.1.2,
      evalArms_mapCols_pure db S₁ S₂ P f hcol rest d hpa.2 hca.2]
end

private theorem holdsAll_partition (db : Tables α) (S : Stack α)
    (P : Expr → Bool) (fs : List Expr) :
    holdsAll db S fs = (holdsAll db S (fs.partition P).1 && holdsAll db S (fs.partition P).2) := by
  have haux : ∀ (fs : List Expr),
      holdsAll db S fs = (holdsAll db S (fs.filter P) && holdsAll db S (fs.filter fun e => !P e)) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons e es ih =>
      simp only [holdsAll, List.filter_cons, ih]
      cases P e <;> simp [holdsAll, Bool.and_left_comm, Bool.and_assoc]
  have hp : fs.partition P = (fs.filter P, fs.filter fun e => !P e) :=
    List.partition_eq_filter_filter
  rw [hp]
  exact haux fs

private theorem holdsAll_mapCols_derived (db : Tables α) (S : Stack α)
    (iitems : List (Expr × String)) (g : List (Level α)) (lv : Level α) (pred : Expr → Bool)
    (hpred_eval : ∀ ie, pred ie = true → evalExpr db (S ++ [lv]) [] ie = evalExpr db (S ++ [lv]) g ie) :
    ∀ (es : List Expr), (∀ e ∈ es, filterPushable S.length iitems pred e = true) →
      holdsAll db (S ++ [lv]) (exprsMapCols none (substDerivedCol S.length iitems) (S.length + 1) es) =
      holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [lv]) g iitems)]]) es
  | [], _ => rfl
  | e :: es, hall => by
    have he := hall e List.mem_cons_self
    simp only [filterPushable, Bool.and_eq_true] at he
    have hev : evalExpr db (S ++ [lv]) []
        (Expr.mapCols none (substDerivedCol S.length iitems) (S.length + 1) e) =
        evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [lv]) g iitems)]]) [] e := by
      apply evalExpr_mapCols_pure db (S ++ [[lookupCell (evalItems db (S ++ [lv]) g iitems)]]) (S ++ [lv])
        _ (substDerivedCol S.length iitems) _ e (S.length + 1) he.1 he.2
      intro l p c hc
      simp only [substDerivedCol]
      by_cases hl : l = S.length
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hlk⟩ := hc
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, lookupCol,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rw [lookupCell_evalItems]
        cases hf : lookupItemExpr iitems c with
        | none => exact Scalar.ofLit_null
        | some ie => rw [hf] at hlk; exact hpred_eval ie hlk
      · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
        simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
          List.getElem?_append_left hc]
    simp only [exprsMapCols, holdsAll, hev,
      holdsAll_mapCols_derived db S iitems g lv pred hpred_eval es
        (fun x hx => hall x (List.mem_cons_of_mem e hx))]

private theorem holdsAll_mapCols_union (db : Tables α) (S : Stack α)
    (names : List String) (iitems : List (Expr × String)) (hlen : iitems.length = names.length)
    (lv : Level α) :
    ∀ (es : List Expr),
      (∀ e ∈ es, exprPure e = true ∧ Expr.allCols none (fun l p c =>
        if l == S.length then
          p == 0 && match lookupUnionExpr names iitems c with
            | some ie => exprPure ie && Expr.allCols none (fun l' _ _ => l' <= S.length) 0 ie
            | none => true
        else l < S.length) (S.length + 1) e = true) →
      holdsAll db (S ++ [lv]) (exprsMapCols none (substUnionCol S.length names iitems) (S.length + 1) es) =
      holdsAll db (S ++ [[lookupCell (names.zip ((evalItems db (S ++ [lv]) [lv] iitems).map Prod.snd))]]) es
  | [], _ => rfl
  | e :: es, hall => by
    have he := hall e List.mem_cons_self
    have hev : evalExpr db (S ++ [lv]) []
        (Expr.mapCols none (substUnionCol S.length names iitems) (S.length + 1) e) =
        evalExpr db (S ++ [[lookupCell (names.zip ((evalItems db (S ++ [lv]) [lv] iitems).map Prod.snd))]]) [] e := by
      apply evalExpr_mapCols_pure db
        (S ++ [[lookupCell (names.zip ((evalItems db (S ++ [lv]) [lv] iitems).map Prod.snd))]])
        (S ++ [lv]) _ (substUnionCol S.length names iitems) _ e (S.length + 1) he.1 he.2
      intro l p c hc
      simp only [substUnionCol]
      by_cases hl : l = S.length
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hlk⟩ := hc
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, lookupCol,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rw [lookupCell_zip_evalItems db (S ++ [lv]) [lv] names iitems c hlen]
        cases hf : lookupUnionExpr names iitems c with
        | none => exact Scalar.ofLit_null
        | some ie =>
          rw [hf] at hlk
          simp only [Bool.and_eq_true] at hlk
          have hcol_lt : Expr.allCols none (fun l' _ _ => l' < S.length + 1) 0 ie = true := by
            have hle_lt : (fun (l' : Nat) (_ : Nat) (_ : String) => decide (l' <= S.length)) =
                (fun l' _ _ => decide (l' < S.length + 1)) := by
              funext l' _ _; simp [Nat.lt_succ_iff]
            simpa [hle_lt] using hlk.2
          exact evalExpr_ext_of_pure db (S ++ [lv]) (S ++ [lv]) [lv] [] (S.length + 1)
            (fun _ _ => rfl) ie 0 hcol_lt hlk.1
      · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
        simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
          List.getElem?_append_left hc]
    simp only [exprsMapCols, holdsAll, hev,
      holdsAll_mapCols_union db S names iitems hlen lv es
        (fun x hx => hall x (List.mem_cons_of_mem e hx))]

/-! ### Helper: `evalExpr` on key-equal rows for `GROUP BY` keys -/

private theorem evalKeys_get_eq (db : Tables α) (S : Stack α) (lv₁ lv₂ : Level α) :
    ∀ (ks : List Expr) (ie : Expr),
      evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks →
      ks.any (exprEq ie) = true →
      evalExpr db (S ++ [lv₁]) [] ie = evalExpr db (S ++ [lv₂]) [] ie
  | [], _, _, h => by cases h
  | k :: ks, ie, heq, hany => by
    simp only [evalKeys, List.cons.injEq] at heq
    simp only [List.any_cons, Bool.or_eq_true] at hany
    rcases hany with hk | hrest
    · have := exprEq_eq ie k hk; subst this; exact heq.1
    · exact evalKeys_get_eq db S lv₁ lv₂ ks ie heq.2 hrest

private theorem evalSelect_congr_kept (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (f1 f2 : List From) (flt1 flt2 : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat)
    (h : (evalFroms db S f1 [[]]).filter (fun lv => holdsAll db (S ++ [lv]) flt1) =
         (evalFroms db S f2 [[]]).filter (fun lv => holdsAll db (S ++ [lv]) flt2)) :
    evalSelect db S (.mk d items f1 flt1 grp ord off lim) =
    evalSelect db S (.mk d items f2 flt2 grp ord off lim) := by
  cases grp with
  | none => simp only [evalSelect, h]
  | some ks =>
    cases ks with
    | nil => simp only [evalSelect, h]
    | cons k ks' => simp only [evalSelect, h]

/-! ### Soundness of `pushdownDerivedFilter` -/

theorem pushdownDerivedFilter_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (pushdownDerivedFilter S.length q) = evalSelect db S q := by
  unfold pushdownDerivedFilter
  split
  -- 2a. GROUP BY pushdown
  · rename_i d items iitems ifroms ifilt k ks filter grp ord off lim
    dsimp only
    let keyPred : Expr → Bool := fun ie =>
      exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie &&
      (k :: ks).any (exprEq ie)
    let push := (filter.partition (filterPushable S.length iitems keyPred)).1
    let keep := (filter.partition (filterPushable S.length iitems keyPred)).2
    split
    · rfl
    · have hpush_all : ∀ e ∈ push, filterPushable S.length iitems keyPred e = true := by
        intro e he
        have : e ∈ filter.filter (filterPushable S.length iitems keyPred) := by
          simpa [push, List.partition_eq_filter_filter] using he
        exact (List.mem_filter.mp this).2
      let pushed := exprsMapCols none (substDerivedCol S.length iitems) (S.length + 1) push
      have hpred_eval : ∀ (lv : Level α) (g : List (Level α)) (ie : Expr),
          keyPred ie = true → evalExpr db (S ++ [lv]) [] ie = evalExpr db (S ++ [lv]) g ie := by
        intro lv g ie hkp
        simp only [keyPred, Bool.and_eq_true] at hkp
        have hcol_lt : Expr.allCols none (fun l' _ _ => l' < S.length + 1) 0 ie = true := by
          have hle_lt : (fun (l' : Nat) (_ : Nat) (_ : String) => decide (l' <= S.length)) =
              (fun l' _ _ => decide (l' < S.length + 1)) := by
            funext l' _ _; simp [Nat.lt_succ_iff]
          simpa [hle_lt] using hkp.1.2
        exact evalExpr_ext_of_pure db (S ++ [lv]) (S ++ [lv]) g [] (S.length + 1)
          (fun _ _ => rfl) ie 0 hcol_lt hkp.1.1
      -- Show `holdsAll db (S ++ [lv]) pushed` is constant on `evalKeys (k :: ks)` equivalence classes!
      have hconst : ∀ lv₁ lv₂ : Level α,
          evalKeys db (S ++ [lv₁]) (k :: ks) = evalKeys db (S ++ [lv₂]) (k :: ks) →
          holdsAll db (S ++ [lv₁]) pushed = holdsAll db (S ++ [lv₂]) pushed := by
        intro lv₁ lv₂ hkeq
        have haux : ∀ (es : List Expr), (∀ e ∈ es, filterPushable S.length iitems keyPred e = true) →
            holdsAll db (S ++ [lv₁]) (exprsMapCols none (substDerivedCol S.length iitems) (S.length + 1) es) =
            holdsAll db (S ++ [lv₂]) (exprsMapCols none (substDerivedCol S.length iitems) (S.length + 1) es) := by
          intro es hes
          induction es with
          | nil => rfl
          | cons e rest ih =>
            have he := hes e List.mem_cons_self
            simp only [filterPushable, Bool.and_eq_true] at he
            have h1 : ∀ (lv : Level α),
                evalExpr db (S ++ [lv]) []
                  (Expr.mapCols none (substDerivedCol S.length iitems) (S.length + 1) e) =
                evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [lv]) [] iitems)]]) [] e := by
              intro lv
              apply evalExpr_mapCols_pure db (S ++ [[lookupCell (evalItems db (S ++ [lv]) [] iitems)]])
                (S ++ [lv]) _ (substDerivedCol S.length iitems) _ e (S.length + 1) he.1 he.2
              intro l p c hc
              simp only [substDerivedCol]
              by_cases hl : l = S.length
              · subst hl
                simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨rfl, _⟩ := hc
                simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, lookupCol,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
                rw [lookupCell_evalItems]
                cases lookupItemExpr iitems c with
                | none => exact Scalar.ofLit_null
                | some _ => rfl
              · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
                simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
                simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
                  List.getElem?_append_left hc]
            have h2 : evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [lv₁]) [] iitems)]]) [] e =
                evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [lv₂]) [] iitems)]]) [] e := by
              have haux_e : ∀ (e' : Expr) (d : Nat), exprPure e' = true →
                  Expr.allCols none (fun l p c =>
                    if l == S.length then
                      p == 0 && match lookupItemExpr iitems c with
                        | some ie => keyPred ie
                        | none => true
                    else l < S.length) d e' = true →
                  evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [lv₁]) [] iitems)]]) [] e' =
                  evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [lv₂]) [] iitems)]]) [] e' := by
                intro e' d hp' hc'
                rw [← evalExpr_mapCols_pure db (S ++ [[lookupCell (evalItems db (S ++ [lv₂]) [] iitems)]])
                  (S ++ [[lookupCell (evalItems db (S ++ [lv₁]) [] iitems)]]) _ Expr.col
                  (fun l p c hpc => by
                    by_cases hl : l = S.length
                    · subst hl
                      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpc
                      obtain ⟨rfl, hlk⟩ := hpc
                      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                        Nat.sub_self, List.getElem?_cons_zero, lookupCell_evalItems]
                      cases hf : lookupItemExpr iitems c with
                      | none => rfl
                      | some ie =>
                        rw [hf] at hlk
                        simp only [keyPred, Bool.and_eq_true] at hlk
                        exact evalKeys_get_eq db S lv₁ lv₂ (k :: ks) ie hkeq hlk.2
                    · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
                      simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpc
                      simp only [evalExpr, lookupCol, List.getElem?_append_left hpc])
                  e' d hp' hc']
                have hmap_id : ∀ (e'' : Expr) (d' : Nat), exprPure e'' = true →
                    Expr.mapCols none Expr.col d' e'' = e'' := by
                  -- `mapCols` with `Expr.col` is the identity on pure expressions
                  intro e'' d' hp''
                  exact mapCols_col_id e'' d' hp''
                rw [hmap_id e' d hp']
              exact haux_e e (S.length + 1) he.1 he.2
            simp only [exprsMapCols, holdsAll, h1 lv₁, h1 lv₂, h2,
              ih (fun x hx => hes x (List.mem_cons_of_mem e hx))]
        exact haux push hpush_all
      -- Show outer `kept` list is identical!
      have hkept_eq :
          ((evalFroms db S [.item (.derived (.mk false iitems ifroms (ifilt ++ pushed) (some (k :: ks)) [] 0 none))] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) keep) =
          ((evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt (some (k :: ks)) [] 0 none))] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter) := by
        simp only [evalFroms, evalItem, evalSelect, orderRows_nil, window, List.drop_zero,
          Bool.false_eq_true, ↓reduceIte, List.flatMap_singleton, List.nil_append, List.map_map,
          Function.comp_def]
        have hflt_app : (evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (ifilt ++ pushed)) =
            ((evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) ifilt)).filter
              (fun lv => holdsAll db (S ++ [lv]) pushed) := by
          rw [List.filter_filter]
          apply List.filter_congr; intro lv _
          simp only [holdsAll_append, Bool.and_comm]
        rw [hflt_app, groupBy_filter_of_key_const _ _ hconst]
        rw [List.filter_map, List.filter_map, List.filter_filter]
        congr 1
        have hne := groupBy_nonempty (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
          ((evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt)
        apply List.filter_congr; intro g hg
        have hgne := (hne g hg).1
        cases g with
        | nil => exact absurd rfl hgne
        | cons hd tl =>
          simp only [Function.comp_def, List.headD_cons]
          rw [holdsAll_partition db (S ++ [[lookupCell (evalItems db (S ++ [hd]) (hd :: tl) iitems)]])
            (filterPushable S.length iitems keyPred) filter]
          have hpush_eq := holdsAll_mapCols_derived db S iitems (hd :: tl) hd keyPred
            (hpred_eval hd (hd :: tl)) push hpush_all
          rw [Bool.and_comm, hpush_eq]
      exact evalSelect_congr_kept db S d items _ _ _ _ grp ord off lim hkept_eq
  -- 2b. DISTINCT pushdown
  · rename_i d items iitems ifroms ifilt filter grp ord off lim
    dsimp only
    let projPred : Expr → Bool := fun ie =>
      exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie
    let push := (filter.partition (filterPushable S.length iitems projPred)).1
    let keep := (filter.partition (filterPushable S.length iitems projPred)).2
    split
    · rfl
    · have hpush_all : ∀ e ∈ push, filterPushable S.length iitems projPred e = true := by
        intro e he
        have : e ∈ filter.filter (filterPushable S.length iitems projPred) := by
          simpa [push, List.partition_eq_filter_filter] using he
        exact (List.mem_filter.mp this).2
      let pushed := exprsMapCols none (substDerivedCol S.length iitems) (S.length + 1) push
      have hpred_eval : ∀ (lv : Level α) (ie : Expr),
          projPred ie = true → evalExpr db (S ++ [lv]) [] ie = evalExpr db (S ++ [lv]) [lv] ie := by
        intro lv ie hpp
        simp only [projPred, Bool.and_eq_true] at hpp
        have hcol_lt : Expr.allCols none (fun l' _ _ => l' < S.length + 1) 0 ie = true := by
          have hle_lt : (fun (l' : Nat) (_ : Nat) (_ : String) => decide (l' <= S.length)) =
              (fun l' _ _ => decide (l' < S.length + 1)) := by
            funext l' _ _; simp [Nat.lt_succ_iff]
          simpa [hle_lt] using hpp.2
        exact evalExpr_ext_of_pure db (S ++ [lv]) (S ++ [lv]) [lv] [] (S.length + 1)
          (fun _ _ => rfl) ie 0 hcol_lt hpp.1
      have hkept_eq :
          ((evalFroms db S [.item (.derived (.mk true iitems ifroms (ifilt ++ pushed) none [] 0 none))] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) keep) =
          ((evalFroms db S [.item (.derived (.mk true iitems ifroms ifilt none [] 0 none))] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter) := by
        simp only [evalFroms, evalItem, evalSelect, orderRows_nil, window, List.drop_zero,
          ↓reduceIte, List.flatMap_singleton, List.nil_append, List.map_map, Function.comp_def]
        have hflt_app : (evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (ifilt ++ pushed)) =
            ((evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) ifilt)).filter
              (fun lv => holdsAll db (S ++ [lv]) pushed) := by
          rw [List.filter_filter]
          apply List.filter_congr; intro lv _
          simp only [holdsAll_append, Bool.and_comm]
        rw [hflt_app]
        have hmap_flt : (((evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt).filter
              fun lv => holdsAll db (S ++ [lv]) pushed).map (fun lv => evalItems db (S ++ [lv]) [lv] iitems) =
            (((evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt).map
              fun lv => evalItems db (S ++ [lv]) [lv] iitems).filter
              fun row => holdsAll db (S ++ [[lookupCell row]]) push := by
          rw [List.filter_map]
          congr 1; apply List.filter_congr; intro lv _
          exact holdsAll_mapCols_derived db S iitems [lv] lv projPred (hpred_eval lv) push hpush_all
        rw [hmap_flt, uniqueBy_id_filter]
        rw [List.filter_map, List.filter_map, List.filter_filter]
        congr 1; apply List.filter_congr; intro row _
        simp only [Function.comp_def]
        rw [holdsAll_partition db (S ++ [[lookupCell row]]) (filterPushable S.length iitems projPred) filter,
          Bool.and_comm]
      exact evalSelect_congr_kept db S d items _ _ _ _ grp ord off lim hkept_eq
  -- 2c. UNION ALL pushdown
  · rename_i d items names aitems afroms afilt bitems bfroms bfilt filter grp ord off lim
    dsimp only
    split
    · rename_i hlen
      simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      obtain ⟨hlenA, hlenB⟩ := hlen
      let push := (filter.partition (unionFilterPushable S.length names aitems bitems)).1
      let keep := (filter.partition (unionFilterPushable S.length names aitems bitems)).2
      split
      · rfl
      · have hpush_all : ∀ e ∈ push, unionFilterPushable S.length names aitems bitems e = true := by
          intro e he
          have : e ∈ filter.filter (unionFilterPushable S.length names aitems bitems) := by
            simpa [push, List.partition_eq_filter_filter] using he
          exact (List.mem_filter.mp this).2
        let pushA := exprsMapCols none (substUnionCol S.length names aitems) (S.length + 1) push
        let pushB := exprsMapCols none (substUnionCol S.length names bitems) (S.length + 1) push
        have hbranch : ∀ (iitems : List (Expr × String)) (ifroms : List From) (ifilt : List Expr),
            iitems.length = names.length →
            (∀ e ∈ push, exprPure e = true ∧ Expr.allCols none (fun l p c =>
              if l == S.length then
                p == 0 && match lookupUnionExpr names iitems c with
                  | some ie => exprPure ie && Expr.allCols none (fun l' _ _ => l' <= S.length) 0 ie
                  | none => true
              else l < S.length) (S.length + 1) e = true) →
            ((evalSelect db S (.mk false iitems ifroms
                (ifilt ++ exprsMapCols none (substUnionCol S.length names iitems) (S.length + 1) push)
                none [] 0 none)).map fun row => names.zip (row.map Prod.snd)) =
            ((evalSelect db S (.mk false iitems ifroms ifilt none [] 0 none)).map
                fun row => names.zip (row.map Prod.snd)).filter
              fun row => holdsAll db (S ++ [[lookupCell row]]) push := by
          intro iitems ifroms ifilt hli hpa
          simp only [evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true,
            ↓reduceIte, List.map_map, Function.comp_def]
          rw [List.filter_map]
          congr 1
          rw [List.filter_filter]
          apply List.filter_congr; intro lv _
          simp only [holdsAll_append, Function.comp_def]
          rw [holdsAll_mapCols_union db S names iitems hli lv push hpa, Bool.and_comm]
        have hpa : ∀ e ∈ push, exprPure e = true ∧ Expr.allCols none (fun l p c =>
            if l == S.length then
              p == 0 && match lookupUnionExpr names aitems c with
                | some ie => exprPure ie && Expr.allCols none (fun l' _ _ => l' <= S.length) 0 ie
                | none => true
            else l < S.length) (S.length + 1) e = true := by
          intro e he
          have hp := hpush_all e he
          simp only [unionFilterPushable, Bool.and_eq_true] at hp
          refine ⟨hp.1, allCols_mono_pure _ _ (fun l p c hc => ?_) e (S.length + 1) hp.1 hp.2⟩
          by_cases hl : l = S.length
          · subst hl
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hc ⊢
            exact ⟨hc.1.1, hc.1.2⟩
          · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
            simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hc
        have hpb : ∀ e ∈ push, exprPure e = true ∧ Expr.allCols none (fun l p c =>
            if l == S.length then
              p == 0 && match lookupUnionExpr names bitems c with
                | some ie => exprPure ie && Expr.allCols none (fun l' _ _ => l' <= S.length) 0 ie
                | none => true
            else l < S.length) (S.length + 1) e = true := by
          intro e he
          have hp := hpush_all e he
          simp only [unionFilterPushable, Bool.and_eq_true] at hp
          refine ⟨hp.1, allCols_mono_pure _ _ (fun l p c hc => ?_) e (S.length + 1) hp.1 hp.2⟩
          by_cases hl : l = S.length
          · subst hl
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hc ⊢
            exact ⟨hc.1.1, hc.2⟩
          · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
            simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hc
        have hkept_eq :
            ((evalFroms db S [.item (.derived (.unionAll names
                (.mk false aitems afroms (afilt ++ pushA) none [] 0 none)
                (.mk false bitems bfroms (bfilt ++ pushB) none [] 0 none)))] [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) keep) =
            ((evalFroms db S [.item (.derived (.unionAll names
                (.mk false aitems afroms afilt none [] 0 none)
                (.mk false bitems bfroms bfilt none [] 0 none)))] [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) filter) := by
          simp only [evalFroms, evalItem, List.flatMap_singleton, List.nil_append, List.map_map]
          dsimp only [pushA, pushB]
          have hunion : ∀ a b : Select,
              evalSelect db S (.unionAll names a b) =
                (evalSelect db S a).map (fun row => names.zip (row.map Prod.snd)) ++
                (evalSelect db S b).map (fun row => names.zip (row.map Prod.snd)) := fun _ _ => rfl
          rw [hunion, hunion]
          rw [hbranch aitems afroms afilt hlenA hpa, hbranch bitems bfroms bfilt hlenB hpb]
          rw [← List.filter_append, List.filter_map, List.filter_map, List.filter_filter]
          congr 1; apply List.filter_congr; intro row _
          simp only [Function.comp_def]
          rw [holdsAll_partition db (S ++ [[lookupCell row]])
            (unionFilterPushable S.length names aitems bitems) filter, Bool.and_comm]
        exact evalSelect_congr_kept db S d items _ _ _ _ grp ord off lim hkept_eq
    · rfl
  · rfl

/-- **`derivedFlatten_sound`**: bottom-up derived-table flattening and predicate
pushdown preserves `evalQuery` exactly. -/
theorem derivedFlatten_sound (db : Tables α) (q : Query) :
    evalQuery db (derivedFlatten q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    rw [pushdownDerivedFilter_sound, flattenPlainDerived_sound]) [] q

end Soundness

end CypherLean.Sql

