import CypherLean.Optimize.DerivedFlatten

/-!
# Projection Filter Pushdown, Union/Join Column Pruning, and Nested Field Pruning

Three formally verified projection/derived-table optimizations in `CypherLean.Sql`:

1. **`pushFilterIntoDerived`** (`pred.pushdown-project`):
   Explicitly pushes outer `WHERE` conjuncts into non-flattened derived-table
   projections at any `FROM` position (plain, `DISTINCT`, or non-empty `GROUP BY`
   derived tables without `ORDER BY`/`OFFSET`/`LIMIT`, guarding against empty-`FROM`
   constant derived tables and `.unnest` derived tables). Substitutes projected
   expressions into the inner `WHERE` and preserves `evalQuery` unconditionally.
   (Note: `ORDER BY` on the inner derived table is left untouched so soundness is
   completely unconditional without requiring `Scalar.OrderLaws`.)

2. **`pruneUnionAndJoinCols`** (`proj.prune`):
   Extends derived-table column pruning to propagate column demand through
   arbitrary-depth `UNION ALL` derived tables (pruning unused columns in lockstep
   across all branches while always keeping at least one column) and across
   `INNER JOIN` (multi-item `FROM`) and `LEFT JOIN` derived-table inputs.
   Preserves `evalQuery` unconditionally.

3. **`pruneNestedFields`** (`proj.nested-field-prune`):
   When a derived table projects a JSON/struct/map construction (`jsonb_build_object`,
   `json_build_object`, `map`) with literal string keys and the enclosing query only
   extracts a subset of those keys (`jsonb_extract`, `json_extract`, `->`, `->>`,
   `__pg_jsonb_get`, `__pg_jsonb_text`, `__graph_field`), prunes unused key-value
   pairs from the inner builder expression. Sound under `JsonExtractLaws`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Shared Private Helpers -/

section SharedHelpers
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem pp_holdsAll_partition (db : Tables α) (S : Stack α)
    (P : Expr → Bool) (fs : List Expr) :
    holdsAll db S fs =
      (holdsAll db S (fs.partition P).1 && holdsAll db S (fs.partition P).2) := by
  induction fs with
  | nil => simp [List.partition_eq_filter_filter, holdsAll]
  | cons f rest ih =>
    simp only [List.partition_eq_filter_filter, List.filter_cons, Function.comp_def, holdsAll] at ih ⊢
    cases hpf : P f with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, holdsAll, Bool.and_assoc]
      rw [ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, holdsAll]
      rw [ih, ← Bool.and_assoc, Bool.and_comm (isTrue (evalExpr db S [] f)), Bool.and_assoc]

private theorem pp_uniqueBy_id_filter {γ : Type} [DecidableEq γ] (P : γ → Bool) (xs : List γ) :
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

private theorem pp_lookupCell_evalItems (db : Tables α) (S : Stack α) (g : List (Level α))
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
    cases (name == c) with
    | true => rfl
    | false => exact ih

mutual
private theorem pp_evalExpr_ext_of_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (e : Expr) (d : Nat),
      Expr.allCols none (fun l _ _ => l < bound) d e = true →
      exprPure e = true →
      evalExpr db S₂ g₂ e = evalExpr db S₁ g₁ e
  | .col l p c, _, hcol, _ => by
    simp only [Expr.allCols, decide_eq_true_eq] at hcol
    simp only [evalExpr, lookupCol, hpref l hcol]
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hcol, hp | .arith _ a b, d, hcol, hp | .and a b, d, hcol, hp
  | .or a b, d, hcol, hp | .strPred _ a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, pp_evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      pp_evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .not a, d, hcol, hp | .isNull a, d, hcol, hp | .isNotNull a, d, hcol, hp
  | .size a, d, hcol, hp | .abs a, d, hcol, hp => by
    simp only [evalExpr, pp_evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .caseWhen arms o, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, pp_evalArms_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref arms d hcol.1 hp.1,
      pp_evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref o d hcol.2 hp.2]
  | .fn _ args, d, hcol, hp | .array args, d, hcol, hp => by
    simp only [evalExpr, pp_evalValues_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref args d hcol hp]
  | .countStar, _, _, hp | .agg _ _, _, _, hp | .exists _, _, _, hp | .sub _, _, _, hp => by
    cases hp

private theorem pp_evalValues_ext_of_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (es : List Expr) (d : Nat),
      exprsAllCols none (fun l _ _ => l < bound) d es = true →
      exprsPure es = true →
      evalValues db S₂ g₂ es = evalValues db S₁ g₁ es
  | [], _, _, _ => rfl
  | e :: es, d, hcol, hp => by
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [evalValues, pp_evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref e d hcol.1 hp.1,
      pp_evalValues_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref es d hcol.2 hp.2]

private theorem pp_evalArms_ext_of_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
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
      pp_evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref c d ha.1.1 hpa.1.1,
      pp_evalExpr_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref t d ha.1.2 hpa.1.2,
      pp_evalArms_ext_of_pure db S₁ S₂ g₁ g₂ bound hpref rest d ha.2 hpa.2]
end

private theorem pp_dropLast_append_singleton (S : Stack α) (x : Level α) :
    (S ++ [x]).dropLast = S := by
  induction S with
  | nil => rfl
  | cons s ss ih => simp [List.dropLast, ih]

end SharedHelpers

/-! ## Pass 1: `pred.pushdown-project` (`pushFilterIntoDerived`) -/

private def ppItemNoUnnest : Item → Bool
  | .unnest _ => false
  | _ => true

private def ppFromNoUnnest : From → Bool
  | .item i => ppItemNoUnnest i
  | .leftJoin is _ => is.all ppItemNoUnnest

private def ppSubstDerivedColAt (lvl pos : Nat) (iitems : List (Expr × String)) :
    Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl && p == pos then
      match lookupItemExpr iitems c with
      | some e => e
      | none => .lit .null
    else .col l p c

private def ppFilterPushableAt (lvl pos : Nat) (iitems : List (Expr × String))
    (pred : Expr → Bool) (e : Expr) : Bool :=
  exprPure e &&
  Expr.allCols none (fun l p c =>
    if l == lvl then
      p == pos && match lookupItemExpr iitems c with
        | some ie => pred ie
        | none => true
    else l < lvl) (lvl + 1) e

/-- Push eligible outer `WHERE` conjuncts into a single `.derived` item at position `pos`. -/
private def ppPushIntoOneDerived (lvl pos : Nat) (inner : Select) (filter : List Expr) :
    Select × List Expr :=
  match inner with
  | .mk id iitems ifroms ifilt none [] 0 none =>
    if !ifroms.isEmpty && ifroms.all ppFromNoUnnest then
      let projPred (ie : Expr) : Bool :=
        exprPure ie && Expr.allCols none (fun l _ _ => l <= lvl) 0 ie
      let part := filter.partition (ppFilterPushableAt lvl pos iitems projPred)
      if part.1.isEmpty then (inner, filter)
      else
        let pushed := exprsMapCols none (ppSubstDerivedColAt lvl pos iitems) (lvl + 1) part.1
        (.mk id iitems ifroms (ifilt ++ pushed) none [] 0 none, part.2)
    else (inner, filter)
  | .mk id iitems ifroms ifilt (some (k :: ks)) [] 0 none =>
    if !ifroms.isEmpty && ifroms.all ppFromNoUnnest then
      let keyPred (ie : Expr) : Bool :=
        exprPure ie && Expr.allCols none (fun l _ _ => l <= lvl) 0 ie &&
        (k :: ks).any (exprEq ie)
      let part := filter.partition (ppFilterPushableAt lvl pos iitems keyPred)
      if part.1.isEmpty then (inner, filter)
      else
        let pushed := exprsMapCols none (ppSubstDerivedColAt lvl pos iitems) (lvl + 1) part.1
        (.mk id iitems ifroms (ifilt ++ pushed) (some (k :: ks)) [] 0 none, part.2)
    else (inner, filter)
  | _ => (inner, filter)

private def ppPushIntoFroms (lvl : Nat) :
    Nat → List From → List Expr → List From × List Expr
  | _, [], filter => ([], filter)
  | pos, .item (.derived inner) :: rest, filter =>
    let (inner', filter') := ppPushIntoOneDerived lvl pos inner filter
    let (rest', filter'') := ppPushIntoFroms lvl (pos + 1) rest filter'
    (.item (.derived inner') :: rest', filter'')
  | pos, f :: rest, filter =>
    let (rest', filter') := ppPushIntoFroms lvl (pos + f.width) rest filter
    (f :: rest', filter')

/-- Local `pred.pushdown-project` step on a single `Select`. -/
def pushFilterIntoDerivedOnSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let (froms', filter') := ppPushIntoFroms lvl 0 froms filter
    .mk d items froms' filter' grp ord off lim
  | q@(.unionAll ..) => q

/-- **`pushFilterIntoDerived`** (`pred.pushdown-project`): bottom-up filter pushdown
through non-flattened derived-table projections (plain, `DISTINCT`, or grouped
derived tables without `ORDER BY`/`OFFSET`/`LIMIT`, guarding against empty-`FROM`
and `.unnest` derived tables). -/
def pushFilterIntoDerived (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) pushFilterIntoDerivedOnSelect 0

theorem pushFilterIntoDerivedOnSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (pushFilterIntoDerivedOnSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem pushFilterIntoDerived_outputNames (q : Query) :
    (pushFilterIntoDerived q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ pushFilterIntoDerivedOnSelect_outputNames 0 q

section PushFilterSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem pp_evalExpr_substAt_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (hpred_pure : ∀ ie, pred ie = true → exprPure ie = true ∧
      Expr.allCols none (fun l _ _ => l <= S.length) 0 ie = true)
    (lvIn : Level α) (gIn : List (Level α)) (lvOut : Level α)
    (hget : lvOut[pos]? = some (lookupCell (evalItems db (S ++ [lvIn]) gIn iitems))) :
    ∀ (e : Expr), exprPure e = true →
      Expr.allCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with | some ie => pred ie | none => true
        else l < S.length) (S.length + 1) e = true →
      evalExpr db (S ++ [lvIn]) [] (e.mapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1)) =
      evalExpr db (S ++ [lvOut]) [] e
  | .col l p c, _, hcol => by
    simp only [Expr.allCols] at hcol
    simp only [Expr.mapCols, ppSubstDerivedColAt]
    by_cases hl : l = S.length
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcol
      obtain ⟨rfl, hlk⟩ := hcol
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, hget]
      rw [pp_lookupCell_evalItems]
      cases hfind : lookupItemExpr iitems c with
      | none => simp [evalExpr, Scalar.ofLit_null]
      | some ie =>
        rw [hfind] at hlk
        obtain ⟨hie_pure, hie_cols⟩ := hpred_pure ie hlk
        have hcol_lt : Expr.allCols none (fun l' _ _ => decide (l' < S.length + 1)) 0 ie = true := by
          have hle_lt : (fun (l' : Nat) (_ : Nat) (_ : String) => decide (l' ≤ S.length)) =
              (fun l' _ _ => decide (l' < S.length + 1)) := by
            funext l' _ _; apply Bool.eq_iff_iff.mpr; simp [Nat.lt_succ_iff]
          simpa [hle_lt] using hie_cols
        exact pp_evalExpr_ext_of_pure db (S ++ [lvIn]) (S ++ [lvIn]) gIn [] (S.length + 1)
          (fun _ _ => rfl) ie 0 hcol_lt hie_pure
    · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcol
      simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
        List.getElem?_append_left hcol]
  | .lit _, _, _ => rfl
  | .cmp _ a b, hp, hcol | .arith _ a b, hp, hcol | .and a b, hp, hcol
  | .or a b, hp, hcol | .strPred _ a b, hp, hcol => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [Expr.mapCols, evalExpr,
      pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget a hp.1 hcol.1,
      pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget b hp.2 hcol.2]
  | .not a, hp, hcol | .isNull a, hp, hcol | .isNotNull a, hp, hcol
  | .size a, hp, hcol | .abs a, hp, hcol => by
    simp only [Expr.mapCols, evalExpr,
      pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget a hp hcol]
  | .caseWhen arms o, hp, hcol => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [Expr.mapCols, evalExpr,
      pp_evalArms_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget arms hp.1 hcol.1,
      pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget o hp.2 hcol.2]
  | .fn _ args, hp, hcol | .array args, hp, hcol => by
    simp only [Expr.mapCols, evalExpr,
      pp_evalValues_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget args hp hcol]
  | .countStar, hp, _ | .agg _ _, hp, _ | .exists _, hp, _ | .sub _, hp, _ => by cases hp

private theorem pp_evalValues_substAt_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (hpred_pure : ∀ ie, pred ie = true → exprPure ie = true ∧
      Expr.allCols none (fun l _ _ => l <= S.length) 0 ie = true)
    (lvIn : Level α) (gIn : List (Level α)) (lvOut : Level α)
    (hget : lvOut[pos]? = some (lookupCell (evalItems db (S ++ [lvIn]) gIn iitems))) :
    ∀ (es : List Expr), exprsPure es = true →
      exprsAllCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with | some ie => pred ie | none => true
        else l < S.length) (S.length + 1) es = true →
      evalValues db (S ++ [lvIn]) [] (exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) es) =
      evalValues db (S ++ [lvOut]) [] es
  | [], _, _ => rfl
  | e :: es, hp, hcol => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [exprsMapCols, evalValues,
      pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget e hp.1 hcol.1,
      pp_evalValues_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget es hp.2 hcol.2]

private theorem pp_evalArms_substAt_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (hpred_pure : ∀ ie, pred ie = true → exprPure ie = true ∧
      Expr.allCols none (fun l _ _ => l <= S.length) 0 ie = true)
    (lvIn : Level α) (gIn : List (Level α)) (lvOut : Level α)
    (hget : lvOut[pos]? = some (lookupCell (evalItems db (S ++ [lvIn]) gIn iitems))) :
    ∀ (arms : List (Expr × Expr)), armsPure arms = true →
      armsAllCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with | some ie => pred ie | none => true
        else l < S.length) (S.length + 1) arms = true →
      evalArms db (S ++ [lvIn]) [] (armsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) arms) =
      evalArms db (S ++ [lvOut]) [] arms
  | [], _, _ => rfl
  | (c, t) :: rest, hp, hcol => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hcol
    simp only [armsMapCols, evalArms,
      pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget c hp.1.1 hcol.1.1,
      pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget t hp.1.2 hcol.1.2,
      pp_evalArms_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget rest hp.2 hcol.2]
end

private theorem pp_evalExpr_substAt (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (hpred_pure : ∀ ie, pred ie = true → exprPure ie = true ∧
      Expr.allCols none (fun l _ _ => l <= S.length) 0 ie = true)
    (lvIn : Level α) (gIn : List (Level α)) (lvOut : Level α)
    (hget : lvOut[pos]? = some (lookupCell (evalItems db (S ++ [lvIn]) gIn iitems)))
    (e : Expr) (he : ppFilterPushableAt S.length pos iitems pred e = true) :
    evalExpr db (S ++ [lvIn]) [] (e.mapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1)) =
    evalExpr db (S ++ [lvOut]) [] e := by
  simp only [ppFilterPushableAt, Bool.and_eq_true] at he
  exact pp_evalExpr_substAt_aux db S pos iitems pred hpred_pure lvIn gIn lvOut hget e he.1 he.2

private theorem pp_holdsAll_substAt (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (hpred_pure : ∀ ie, pred ie = true → exprPure ie = true ∧
      Expr.allCols none (fun l _ _ => l <= S.length) 0 ie = true)
    (lvIn : Level α) (gIn : List (Level α)) (lvOut : Level α)
    (hget : lvOut[pos]? = some (lookupCell (evalItems db (S ++ [lvIn]) gIn iitems)))
    (fs : List Expr) (hfs : ∀ e ∈ fs, ppFilterPushableAt S.length pos iitems pred e = true) :
    holdsAll db (S ++ [lvIn]) (exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) fs) =
    holdsAll db (S ++ [lvOut]) fs := by
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    simp only [exprsMapCols, holdsAll]
    rw [pp_evalExpr_substAt db S pos iitems pred hpred_pure lvIn gIn lvOut hget e
      (hfs e (List.mem_cons_self ..)),
      ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))]

mutual
private theorem pp_evalExpr_at_pos_ext_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (lv₁ lv₂ : Level α) (hget : lv₁[pos]? = lv₂[pos]?) :
    ∀ (e : Expr), exprPure e = true →
      Expr.allCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with | some ie => pred ie | none => true
        else l < S.length) (S.length + 1) e = true →
      evalExpr db (S ++ [lv₁]) [] e = evalExpr db (S ++ [lv₂]) [] e
  | .col l p c, _, hcol => by
    simp only [Expr.allCols] at hcol
    by_cases hl : l = S.length
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcol
      obtain ⟨rfl, _⟩ := hcol
      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, hget]
    · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcol
      simp only [evalExpr, lookupCol, List.getElem?_append_left hcol]
  | .lit _, _, _ => rfl
  | .cmp _ a b, hp, hcol | .arith _ a b, hp, hcol | .and a b, hp, hcol
  | .or a b, hp, hcol | .strPred _ a b, hp, hcol => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [evalExpr,
      pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget a hp.1 hcol.1,
      pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget b hp.2 hcol.2]
  | .not a, hp, hcol | .isNull a, hp, hcol | .isNotNull a, hp, hcol
  | .size a, hp, hcol | .abs a, hp, hcol => by
    simp only [evalExpr,
      pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget a hp hcol]
  | .caseWhen arms o, hp, hcol => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [evalExpr,
      pp_evalArms_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget arms hp.1 hcol.1,
      pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget o hp.2 hcol.2]
  | .fn _ args, hp, hcol | .array args, hp, hcol => by
    simp only [evalExpr,
      pp_evalValues_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget args hp hcol]
  | .countStar, hp, _ | .agg _ _, hp, _ | .exists _, hp, _ | .sub _, hp, _ => by cases hp

private theorem pp_evalValues_at_pos_ext_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (lv₁ lv₂ : Level α) (hget : lv₁[pos]? = lv₂[pos]?) :
    ∀ (es : List Expr), exprsPure es = true →
      exprsAllCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with | some ie => pred ie | none => true
        else l < S.length) (S.length + 1) es = true →
      evalValues db (S ++ [lv₁]) [] es = evalValues db (S ++ [lv₂]) [] es
  | [], _, _ => rfl
  | e :: es, hp, hcol => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [evalValues,
      pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget e hp.1 hcol.1,
      pp_evalValues_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget es hp.2 hcol.2]

private theorem pp_evalArms_at_pos_ext_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (lv₁ lv₂ : Level α) (hget : lv₁[pos]? = lv₂[pos]?) :
    ∀ (arms : List (Expr × Expr)), armsPure arms = true →
      armsAllCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with | some ie => pred ie | none => true
        else l < S.length) (S.length + 1) arms = true →
      evalArms db (S ++ [lv₁]) [] arms = evalArms db (S ++ [lv₂]) [] arms
  | [], _, _ => rfl
  | (c, t) :: rest, hp, hcol => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hcol
    simp only [evalArms,
      pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget c hp.1.1 hcol.1.1,
      pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget t hp.1.2 hcol.1.2,
      pp_evalArms_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget rest hp.2 hcol.2]
end

private theorem pp_evalExpr_at_pos_ext (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (lv₁ lv₂ : Level α) (hget : lv₁[pos]? = lv₂[pos]?)
    (e : Expr) (he : ppFilterPushableAt S.length pos iitems pred e = true) :
    evalExpr db (S ++ [lv₁]) [] e = evalExpr db (S ++ [lv₂]) [] e := by
  simp only [ppFilterPushableAt, Bool.and_eq_true] at he
  exact pp_evalExpr_at_pos_ext_aux db S pos iitems pred lv₁ lv₂ hget e he.1 he.2

private theorem pp_holdsAll_at_pos_ext (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (lv₁ lv₂ : Level α) (hget : lv₁[pos]? = lv₂[pos]?)
    (fs : List Expr) (hfs : ∀ e ∈ fs, ppFilterPushableAt S.length pos iitems pred e = true) :
    holdsAll db (S ++ [lv₁]) fs = holdsAll db (S ++ [lv₂]) fs := by
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    simp only [holdsAll]
    rw [pp_evalExpr_at_pos_ext db S pos iitems pred lv₁ lv₂ hget e (hfs e (List.mem_cons_self ..)),
      ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))]

private theorem pp_evalKeys_mem_eq (db : Tables α) (S : Stack α) (lv₁ lv₂ : Level α) :
    ∀ (ks : List Expr) (e : Expr),
      e ∈ ks →
      evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks →
      evalExpr db (S ++ [lv₁]) [] e = evalExpr db (S ++ [lv₂]) [] e
  | [], _, hm, _ => by cases hm
  | k :: rest, e, hm, heq => by
    simp only [evalKeys, List.cons.injEq] at heq
    rcases List.mem_cons.mp hm with rfl | hr
    · exact heq.1
    · exact pp_evalKeys_mem_eq db S lv₁ lv₂ rest e hr heq.2

mutual
private theorem pp_evalExpr_key_det_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (ks : List Expr)
    (lv₁ lv₂ : Level α)
    (hkeys : evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks) :
    ∀ (e : Expr), exprPure e = true →
      Expr.allCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with
            | some ie => exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie && ks.any (exprEq ie)
            | none => true
        else l < S.length) (S.length + 1) e = true →
      evalExpr db (S ++ [lv₁]) []
        (e.mapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1)) =
      evalExpr db (S ++ [lv₂]) []
        (e.mapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1))
  | .col l p c, _, hcol => by
    simp only [Expr.allCols] at hcol
    simp only [Expr.mapCols, ppSubstDerivedColAt]
    by_cases hl : l = S.length
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcol
      obtain ⟨rfl, hlk⟩ := hcol
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      cases hfind : lookupItemExpr iitems c with
      | none => rfl
      | some ie =>
        rw [hfind] at hlk
        simp only [Bool.and_eq_true, List.any_eq_true] at hlk
        obtain ⟨_, k, hk_mem, hkeq⟩ := hlk
        have hie_eq : ie = k := exprEq_eq ie k hkeq
        subst hie_eq
        exact pp_evalKeys_mem_eq db S lv₁ lv₂ ks ie hk_mem hkeys
    · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcol
      simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
        List.getElem?_append_left hcol]
  | .lit _, _, _ => rfl
  | .cmp _ a b, hp, hcol | .arith _ a b, hp, hcol | .and a b, hp, hcol
  | .or a b, hp, hcol | .strPred _ a b, hp, hcol => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [Expr.mapCols, evalExpr,
      pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys a hp.1 hcol.1,
      pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys b hp.2 hcol.2]
  | .not a, hp, hcol | .isNull a, hp, hcol | .isNotNull a, hp, hcol
  | .size a, hp, hcol | .abs a, hp, hcol => by
    simp only [Expr.mapCols, evalExpr,
      pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys a hp hcol]
  | .caseWhen arms o, hp, hcol => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [Expr.mapCols, evalExpr,
      pp_evalArms_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys arms hp.1 hcol.1,
      pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys o hp.2 hcol.2]
  | .fn _ args, hp, hcol | .array args, hp, hcol => by
    simp only [Expr.mapCols, evalExpr,
      pp_evalValues_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys args hp hcol]
  | .countStar, hp, _ | .agg _ _, hp, _ | .exists _, hp, _ | .sub _, hp, _ => by cases hp

private theorem pp_evalValues_key_det_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (ks : List Expr)
    (lv₁ lv₂ : Level α)
    (hkeys : evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks) :
    ∀ (es : List Expr), exprsPure es = true →
      exprsAllCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with
            | some ie => exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie && ks.any (exprEq ie)
            | none => true
        else l < S.length) (S.length + 1) es = true →
      evalValues db (S ++ [lv₁]) []
        (exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) es) =
      evalValues db (S ++ [lv₂]) []
        (exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) es)
  | [], _, _ => rfl
  | e :: es, hp, hcol => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [exprsMapCols, evalValues,
      pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys e hp.1 hcol.1,
      pp_evalValues_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys es hp.2 hcol.2]

private theorem pp_evalArms_key_det_aux (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (ks : List Expr)
    (lv₁ lv₂ : Level α)
    (hkeys : evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks) :
    ∀ (arms : List (Expr × Expr)), armsPure arms = true →
      armsAllCols none (fun l p c =>
        if l == S.length then
          p == pos && match lookupItemExpr iitems c with
            | some ie => exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie && ks.any (exprEq ie)
            | none => true
        else l < S.length) (S.length + 1) arms = true →
      evalArms db (S ++ [lv₁]) []
        (armsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) arms) =
      evalArms db (S ++ [lv₂]) []
        (armsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) arms)
  | [], _, _ => rfl
  | (c, t) :: rest, hp, hcol => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hcol
    simp only [armsMapCols, evalArms,
      pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys c hp.1.1 hcol.1.1,
      pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys t hp.1.2 hcol.1.2,
      pp_evalArms_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys rest hp.2 hcol.2]
end

private theorem pp_evalExpr_key_det (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (ks : List Expr)
    (lv₁ lv₂ : Level α)
    (hkeys : evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks)
    (e : Expr)
    (he : ppFilterPushableAt S.length pos iitems
      (fun ie => exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie &&
        ks.any (exprEq ie)) e = true) :
    evalExpr db (S ++ [lv₁]) []
      (e.mapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1)) =
    evalExpr db (S ++ [lv₂]) []
      (e.mapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1)) := by
  simp only [ppFilterPushableAt, Bool.and_eq_true] at he
  exact pp_evalExpr_key_det_aux db S pos iitems ks lv₁ lv₂ hkeys e he.1 he.2

private theorem pp_holdsAll_key_det (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (ks : List Expr)
    (lv₁ lv₂ : Level α)
    (hkeys : evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks)
    (fs : List Expr)
    (hfs : ∀ e ∈ fs, ppFilterPushableAt S.length pos iitems
      (fun ie => exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie &&
        ks.any (exprEq ie)) e = true) :
    holdsAll db (S ++ [lv₁])
      (exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) fs) =
    holdsAll db (S ++ [lv₂])
      (exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) fs) := by
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    simp only [exprsMapCols, holdsAll]
    rw [pp_evalExpr_key_det db S pos iitems ks lv₁ lv₂ hkeys e (hfs e (List.mem_cons_self ..)),
      ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))]

private theorem pp_pushOneDerived_spec (db : Tables α) (S : Stack α) (pos : Nat)
    (inner : Select) (filter : List Expr) :
    let (inner', filter') := ppPushIntoOneDerived S.length pos inner filter
    ∃ P : Row α → Bool,
      evalSelect db S inner' = (evalSelect db S inner).filter (fun r => P (lookupCell r)) ∧
      ∀ (lv : Level α) (row : Row α), lv[pos]? = some row →
        holdsAll db (S ++ [lv]) filter = (P row && holdsAll db (S ++ [lv]) filter') := by
  cases inner with
  | unionAll _ _ _ =>
    refine ⟨fun _ => true, ?_, fun _ _ _ => by simp [ppPushIntoOneDerived]⟩
    simp only [ppPushIntoOneDerived]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | mk id iitems ifroms ifilt igrp iord ioff ilim =>
    cases iord with
    | cons _ _ =>
      refine ⟨fun _ => true, ?_, fun _ _ _ => by simp [ppPushIntoOneDerived]⟩
      simp only [ppPushIntoOneDerived]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
    | nil =>
      cases ioff with
      | succ _ =>
        refine ⟨fun _ => true, ?_, fun _ _ _ => by simp [ppPushIntoOneDerived]⟩
        simp only [ppPushIntoOneDerived]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
      | zero =>
        cases ilim with
        | some _ =>
          refine ⟨fun _ => true, ?_, fun _ _ _ => by simp [ppPushIntoOneDerived]⟩
          simp only [ppPushIntoOneDerived]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
        | none =>
          cases igrp with
          | none =>
            simp only [ppPushIntoOneDerived]
            by_cases hguard : (!ifroms.isEmpty && ifroms.all ppFromNoUnnest) = true
            · rw [if_pos hguard]
              let projPred (ie : Expr) : Bool :=
                exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie
              let part := filter.partition (ppFilterPushableAt S.length pos iitems projPred)
              by_cases hemp : part.1.isEmpty = true
              · rw [if_pos hemp]
                refine ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ _ => by simp⟩
              · rw [if_neg hemp]
                let pushed := exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) part.1
                let mkLv (row : Row α) : Level α := List.replicate pos nullRow ++ [row]
                let P (row : Row α) : Bool := holdsAll db (S ++ [mkLv row]) part.1
                have hpart1 : ∀ e ∈ part.1, ppFilterPushableAt S.length pos iitems projPred e = true := by
                  intro e he
                  have hmem : e ∈ filter.filter (ppFilterPushableAt S.length pos iitems projPred) := by
                    simpa [part, List.partition_eq_filter_filter] using he
                  exact (List.mem_filter.mp hmem).2
                have hpred_pure : ∀ ie, projPred ie = true →
                    exprPure ie = true ∧ Expr.allCols none (fun l _ _ => l <= S.length) 0 ie = true := by
                  intro ie h; simp only [projPred, Bool.and_eq_true] at h; exact h
                have hmkLv_get : ∀ row : Row α, (mkLv row)[pos]? = some row := by
                  intro row
                  simp [mkLv, List.getElem?_append_right]
                refine ⟨P, ?_, ?_⟩
                · simp only [evalSelect, orderRows_nil, window, List.drop_zero, List.map_map, Function.comp_def]
                  have hstep :
                      ((evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (ifilt ++ pushed))).map
                        (fun lv => evalItems db (S ++ [lv]) [lv] iitems) =
                      (((evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) ifilt)).map
                        (fun lv => evalItems db (S ++ [lv]) [lv] iitems)).filter (fun r => P (lookupCell r)) := by
                    rw [List.filter_map, List.filter_filter]
                    congr 1
                    apply List.filter_congr
                    intro lv _
                    simp only [holdsAll_append, Function.comp_def, P]
                    rw [pp_holdsAll_substAt db S pos iitems projPred hpred_pure lv [lv]
                      (mkLv (lookupCell (evalItems db (S ++ [lv]) [lv] iitems)))
                      (hmkLv_get _) part.1 hpart1]
                    exact Bool.and_comm _ _
                  cases id with
                  | false => simpa [pushed, part, projPred] using hstep
                  | true =>
                    simp only [↓reduceIte]
                    rw [hstep, pp_uniqueBy_id_filter]
                · intro lv row hget
                  have hpart := pp_holdsAll_partition db (S ++ [lv])
                    (ppFilterPushableAt S.length pos iitems projPred) filter
                  rw [hpart]
                  have heq : holdsAll db (S ++ [lv]) part.1 = P row :=
                    pp_holdsAll_at_pos_ext db S pos iitems projPred lv (mkLv row)
                      (by rw [hget, hmkLv_get]) part.1 hpart1
                  rw [heq]
            · rw [if_neg hguard]
              refine ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ _ => by simp⟩
          | some ks =>
            cases ks with
            | nil =>
              exact ⟨fun _ => true, by simp [ppPushIntoOneDerived, List.filter_eq_self.mpr fun _ _ => rfl],
                fun _ _ _ => by simp [ppPushIntoOneDerived]⟩
            | cons k ks =>
              simp only [ppPushIntoOneDerived]
              by_cases hguard : (!ifroms.isEmpty && ifroms.all ppFromNoUnnest) = true
              · rw [if_pos hguard]
                let keyPred (ie : Expr) : Bool :=
                  exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie &&
                  (k :: ks).any (exprEq ie)
                let part := filter.partition (ppFilterPushableAt S.length pos iitems keyPred)
                by_cases hemp : part.1.isEmpty = true
                · rw [if_pos hemp]
                  refine ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ _ => by simp⟩
                · rw [if_neg hemp]
                  let pushed := exprsMapCols none (ppSubstDerivedColAt S.length pos iitems) (S.length + 1) part.1
                  let mkLv (row : Row α) : Level α := List.replicate pos nullRow ++ [row]
                  let P (row : Row α) : Bool := holdsAll db (S ++ [mkLv row]) part.1
                  have hpart1 : ∀ e ∈ part.1, ppFilterPushableAt S.length pos iitems keyPred e = true := by
                    intro e he
                    have hmem : e ∈ filter.filter (ppFilterPushableAt S.length pos iitems keyPred) := by
                      simpa [part, List.partition_eq_filter_filter] using he
                    exact (List.mem_filter.mp hmem).2
                  have hpred_pure : ∀ ie, keyPred ie = true →
                      exprPure ie = true ∧ Expr.allCols none (fun l _ _ => l <= S.length) 0 ie = true := by
                    intro ie h; simp only [keyPred, Bool.and_eq_true] at h; exact h.1
                  have hmkLv_get : ∀ row : Row α, (mkLv row)[pos]? = some row := by
                    intro row; simp [mkLv, List.getElem?_append_right]
                  refine ⟨P, ?_, ?_⟩
                  · simp only [evalSelect, orderRows_nil, window, List.drop_zero, List.map_map, Function.comp_def]
                    let kept0 := (evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) ifilt)
                    have hkept_eq :
                        (evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (ifilt ++ pushed)) =
                        kept0.filter (fun lv => holdsAll db (S ++ [lv]) pushed) := by
                      rw [List.filter_filter]
                      apply List.filter_congr; intro lv _
                      simp only [holdsAll_append, Bool.and_comm]
                    have hconst : ∀ a ∈ kept0, ∀ b ∈ kept0,
                        evalKeys db (S ++ [a]) (k :: ks) = evalKeys db (S ++ [b]) (k :: ks) →
                        holdsAll db (S ++ [a]) pushed = holdsAll db (S ++ [b]) pushed :=
                      fun a _ b _ h => pp_holdsAll_key_det db S pos iitems (k :: ks) a b h part.1 hpart1
                    have hgb := groupBy_filter_of_key_det (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
                      (fun lv => holdsAll db (S ++ [lv]) pushed) kept0 hconst
                    have hne := groupBy_nonempty (fun lv => evalKeys db (S ++ [lv]) (k :: ks)) kept0
                    have hstep :
                        (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
                          ((evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (ifilt ++ pushed)))).map
                            (fun g => evalItems db (S ++ [g.headD []]) g iitems) =
                        ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks)) kept0).map
                            (fun g => evalItems db (S ++ [g.headD []]) g iitems)).filter (fun r => P (lookupCell r)) := by
                      rw [hkept_eq, hgb, List.filter_map]
                      congr 1
                      apply List.filter_congr
                      intro g hg
                      have hgne := hne g hg
                      cases g with
                      | nil => exact absurd rfl hgne
                      | cons hd tl =>
                        simp only [List.headD_cons, Function.comp_def, P]
                        exact pp_holdsAll_substAt db S pos iitems keyPred hpred_pure hd (hd :: tl)
                          (mkLv (lookupCell (evalItems db (S ++ [hd]) (hd :: tl) iitems)))
                          (hmkLv_get _) part.1 hpart1
                    cases id with
                    | false =>
                      simpa [kept0, pushed, part, keyPred] using hstep
                    | true =>
                      simp only [↓reduceIte]
                      rw [hstep, pp_uniqueBy_id_filter]
                  · intro lv row hget
                    have hpart := pp_holdsAll_partition db (S ++ [lv])
                      (ppFilterPushableAt S.length pos iitems keyPred) filter
                    rw [hpart]
                    have heq : holdsAll db (S ++ [lv]) part.1 = P row :=
                      pp_holdsAll_at_pos_ext db S pos iitems keyPred lv (mkLv row)
                        (by rw [hget, hmkLv_get]) part.1 hpart1
                    rw [heq]
              · rw [if_neg hguard]
                refine ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ _ => by simp⟩

private theorem pp_pushIntoFroms_sound (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (acc : List (Level α)) (filter : List Expr),
      (∀ lv ∈ acc, lv.length = pos) →
      let (froms', filter') := ppPushIntoFroms S.length pos froms filter
      (evalFroms db S froms' acc).filter (fun lv => holdsAll db (S ++ [lv]) filter') =
      (evalFroms db S froms acc).filter (fun lv => holdsAll db (S ++ [lv]) filter)
  | [], _, _, _, _ => rfl
  | .item (.derived inner) :: rest, pos, acc, filter, hlen => by
    simp only [ppPushIntoFroms]
    have hone := pp_pushOneDerived_spec db S pos inner filter
    rcases h1 : ppPushIntoOneDerived S.length pos inner filter with ⟨inner', filter'⟩
    rw [h1] at hone
    obtain ⟨P, hsel, hfilt⟩ := hone
    dsimp only
    have hacc1_len : ∀ lv ∈ acc.flatMap (fun lv => (evalItem db S lv (.derived inner')).map fun r => lv ++ [r]),
        lv.length = pos + 1 := by
      intro lv hlv
      simp only [List.mem_flatMap, List.mem_map] at hlv
      obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv
      simp [hlen lv0 hlv0]
    have ih := pp_pushIntoFroms_sound db S rest (pos + 1)
      (acc.flatMap fun lv => (evalItem db S lv (.derived inner')).map fun r => lv ++ [r])
      filter' hacc1_len
    rcases h2 : ppPushIntoFroms S.length (pos + 1) rest filter' with ⟨rest', filter''⟩
    rw [h2] at ih
    dsimp only at ih ⊢
    simp only [evalFroms]
    rw [ih]
    -- Now compare filtering `evalFroms db S rest` over `inner'` with `filter'` vs `inner` with `filter`.
    rw [evalFroms_flatMap_fn, evalFroms_flatMap_fn, List.filter_flatMap, List.filter_flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro lv0 hlv0
    have hlv0_len := hlen lv0 hlv0
    simp only [evalItem, hsel]
    rw [evalFroms_flatMap, evalFroms_flatMap]
    simp only [List.flatMap_map, List.filter_flatMap]
    -- Show `((evalSelect db S inner).filter (P ∘ lookupCell)).flatMap g = (evalSelect db S inner).flatMap h`
    have haux : ∀ (rows : List (OutRow α)),
        (rows.filter (fun r => P (lookupCell r))).flatMap
          (fun r => (evalFroms db S rest [lv0 ++ [lookupCell r]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter') =
        rows.flatMap
          (fun r => (evalFroms db S rest [lv0 ++ [lookupCell r]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter) := by
      intro rows
      induction rows with
      | nil => rfl
      | cons r rs ihr =>
        simp only [List.filter_cons, List.flatMap_cons]
        have hpos_get : ∀ lv ∈ evalFroms db S rest [lv0 ++ [lookupCell r]],
            lv[pos]? = some (lookupCell r) := by
          intro lv hlv
          obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S rest (lv0 ++ [lookupCell r]) lv hlv
          rw [List.append_assoc, List.getElem?_append_right (by omega), hlv0_len, Nat.sub_self]
          rfl
        cases hPr : P (lookupCell r) with
        | true =>
          simp only [↓reduceIte, List.flatMap_cons, ihr]
          congr 1
          apply List.filter_congr
          intro lv hlv
          rw [hfilt lv (lookupCell r) (hpos_get lv hlv), hPr, Bool.true_and]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ihr]
          have hempty : (evalFroms db S rest [lv0 ++ [lookupCell r]]).filter
              (fun lv => holdsAll db (S ++ [lv]) filter) = [] := by
            rw [List.filter_eq_nil_iff]
            intro lv hlv
            rw [hfilt lv (lookupCell r) (hpos_get lv hlv), hPr, Bool.false_and]
            decide
          rw [hempty, List.nil_append]
    simpa [List.map_map, Function.comp_def] using haux (evalSelect db S inner)
  | .item (.table t) :: rest, pos, acc, filter, hlen
  | .item (.lateral q) :: rest, pos, acc, filter, hlen
  | .item (.unnest e) :: rest, pos, acc, filter, hlen
  | .item (.recTrail ..) :: rest, pos, acc, filter, hlen
  | .item (.magicRecTrail ..) :: rest, pos, acc, filter, hlen
  | .item (.reach ..) :: rest, pos, acc, filter, hlen
  | .item (.minDepthReach ..) :: rest, pos, acc, filter, hlen
  | .item (.windowAgg ..) :: rest, pos, acc, filter, hlen => by
    simp only [ppPushIntoFroms, From.width, evalFroms]
    apply pp_pushIntoFroms_sound db S rest (pos + 1) _ filter
    intro lv hlv
    simp only [List.mem_flatMap, List.mem_map] at hlv
    obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv
    simp [hlen lv0 hlv0]
  | .leftJoin is on :: rest, pos, acc, filter, hlen => by
    simp only [ppPushIntoFroms, From.width, evalFroms]
    apply pp_pushIntoFroms_sound db S rest (pos + is.length) _ filter
    intro lv hlv
    simp only [List.mem_flatMap] at hlv
    obtain ⟨lv0, hlv0, hmem⟩ := hlv
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      simp [hlen lv0 hlv0]
    · obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S is lv0 lv (List.mem_filter.mp hmem).1
      simp [hlen lv0 hlv0, hext]

theorem pushFilterIntoDerivedOnSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (pushFilterIntoDerivedOnSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [pushFilterIntoDerivedOnSelect]
    have hfrom := pp_pushIntoFroms_sound db S froms 0 [[]] filter
      (fun lv hlv => by simp only [List.mem_singleton] at hlv; subst hlv; rfl)
    rcases h : ppPushIntoFroms S.length 0 froms filter with ⟨froms', filter'⟩
    rw [h] at hfrom
    exact evalSelect_mk_congr db S S d items items froms' froms filter' filter grp grp ord off lim
      hfrom (fun _ => rfl) (fun _ => rfl)

/-- **Unconditional soundness of `pushFilterIntoDerived` (`pred.pushdown-project`).** -/
theorem pushFilterIntoDerived_sound (db : Tables α) (q : Query) :
    evalQuery db (pushFilterIntoDerived q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (pushFilterIntoDerivedOnSelect_sound db) [] q

end PushFilterSound

/-! ## Pass 2: `proj.prune` (`pruneUnionAndJoinCols`) -/

/-- Keep elements of `xs` at positions where `mask` is `true`. -/
private def ppMaskList : List Bool → List β → List β
  | [], _ => []
  | _, [] => []
  | true :: ms, x :: xs => x :: ppMaskList ms xs
  | false :: ms, _ :: xs => ppMaskList ms xs

/-- Whether `q` can be pruned in lockstep by positional column mask `mask`
(supports arbitrary-depth `UNION ALL` trees and non-`DISTINCT`, unordered `Select.mk`). -/
private def ppCanPruneByMask (mask : List Bool) : Select → Bool
  | .mk false items _ _ _ [] _ _ => items.length == mask.length
  | .unionAll names a b =>
    names.length == mask.length && ppCanPruneByMask mask a && ppCanPruneByMask mask b
  | _ => false

/-- Prune output columns of `q` according to positional mask `mask`, propagating
through all `UNION ALL` branches in lockstep. -/
private def ppPruneByMask (mask : List Bool) : Select → Select
  | .mk false items froms filter grp [] off lim =>
    .mk false (ppMaskList mask items) froms filter grp [] off lim
  | .unionAll names a b =>
    .unionAll (ppMaskList mask names) (ppPruneByMask mask a) (ppPruneByMask mask b)
  | q => q

/-- Compute a non-empty column mask for a derived table with output names `names` at
`(lvl, pos)` given the enclosing `SELECT` clauses (`items`, `filter`, `grp`, `froms`). -/
private def ppDemandMask (lvl pos : Nat) (names : List String)
    (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (grp : Option (List Expr)) : List Bool :=
  let isLive (c : String) : Bool :=
    let notRef : Nat → Nat → String → Bool := fun l p col => !(l == lvl && p == pos && col == c)
    !itemsAllCols (some lvl) notRef (lvl + 1) items ||
    !exprsAllCols (some lvl) notRef (lvl + 1) filter ||
    !optExprsAllCols (some lvl) notRef (lvl + 1) grp ||
    !fromsAllCols (some lvl) notRef lvl froms
  let raw := names.map isLive
  if raw.any id then raw
  else match names with
    | [] => []
    | _ :: rest => true :: rest.map fun _ => false

/-- Attempt to prune unused columns from a single derived table `inner` at `(lvl, pos)`. -/
private def ppTryPruneDerived (lvl pos : Nat)
    (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (grp : Option (List Expr)) (inner : Select) : Select :=
  let names := inner.outputNames
  if decide names.Nodup then
    let mask := ppDemandMask lvl pos names items froms filter grp
    let keptNames := ppMaskList mask names
    let keptPred : Nat → Nat → String → Bool := fun l p c =>
      if l == lvl && p == pos then keptNames.contains c else true
    if mask.any (!·) &&
        ppCanPruneByMask mask inner &&
        itemsAllCols (some lvl) keptPred (lvl + 1) items &&
        exprsAllCols (some lvl) keptPred (lvl + 1) filter &&
        optExprsAllCols (some lvl) keptPred (lvl + 1) grp &&
        fromsAllCols (some lvl) keptPred lvl froms then
      ppPruneByMask mask inner
    else inner
  else inner

private def ppPruneAtItemList (lvl : Nat)
    (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (fullFroms : List From) : Nat → List Item → List Item
  | _, [] => []
  | pos, .derived inner :: rest =>
    let inner' := ppTryPruneDerived lvl pos items fullFroms filter grp inner
    .derived inner' :: ppPruneAtItemList lvl items filter grp fullFroms (pos + 1) rest
  | pos, i :: rest =>
    i :: ppPruneAtItemList lvl items filter grp fullFroms (pos + 1) rest

/-- Prune derived-table columns at position `targetIdx` (a single `From` entry) in `froms`,
rebuilding `froms` step by step so soundness follows by transitivity across positions. -/
private def ppPruneFromsStep (lvl : Nat)
    (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (froms : List From) (idx : Nat) : List From :=
  let rec go (pos cur : Nat) : List From → List From
    | [] => []
    | .item (.derived inner) :: rest =>
      if cur == idx then
        .item (.derived (ppTryPruneDerived lvl pos items froms filter grp inner)) :: rest
      else
        .item (.derived inner) :: go (pos + 1) (cur + 1) rest
    | .leftJoin is on :: rest =>
      if cur == idx then
        .leftJoin (ppPruneAtItemList lvl items filter grp froms pos is) on :: rest
      else
        .leftJoin is on :: go (pos + is.length) (cur + 1) rest
    | f :: rest =>
      f :: go (pos + f.width) (cur + 1) rest
  go 0 0 froms

/-- Local `proj.prune` rewrite on a single `Select`: prunes unused columns from every
derived table in `froms` (including `UNION ALL` trees and `INNER`/`LEFT JOIN` inputs). -/
def pruneUnionAndJoinColsOnSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let froms' := (List.range froms.length).foldl
      (fun fs idx => ppPruneFromsStep lvl items filter grp fs idx) froms
    .mk d items froms' filter grp ord off lim
  | q@(.unionAll ..) => q

/-- **`pruneUnionAndJoinCols`** (`proj.prune`): bottom-up column pruning across
`UNION ALL` derived tables and `INNER`/`LEFT JOIN` derived-table inputs. -/
def pruneUnionAndJoinCols (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) pruneUnionAndJoinColsOnSelect 0

theorem pruneUnionAndJoinColsOnSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (pruneUnionAndJoinColsOnSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem pruneUnionAndJoinCols_outputNames (q : Query) :
    (pruneUnionAndJoinCols q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ pruneUnionAndJoinColsOnSelect_outputNames 0 q

section PruneUnionJoinSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem pp_maskList_map {β γ : Type} (f : β → γ) :
    ∀ (mask : List Bool) (xs : List β),
      ppMaskList mask (xs.map f) = (ppMaskList mask xs).map f
  | [], _ => by simp [ppMaskList]
  | _ :: _, [] => by simp [ppMaskList]
  | true :: ms, x :: xs => by simp [ppMaskList, pp_maskList_map f ms xs]
  | false :: ms, _ :: xs => by simp [ppMaskList, pp_maskList_map f ms xs]

private theorem pp_maskList_zip {β γ : Type} :
    ∀ (mask : List Bool) (xs : List β) (ys : List γ),
      ppMaskList mask (xs.zip ys) = (ppMaskList mask xs).zip (ppMaskList mask ys)
  | [], _, _ => by simp [ppMaskList]
  | _ :: _, [], _ => by simp [ppMaskList]
  | _ :: _, _ :: _, [] => by simp [ppMaskList]
  | true :: ms, x :: xs, y :: ys => by simp [ppMaskList, pp_maskList_zip ms xs ys]
  | false :: ms, _ :: xs, _ :: ys => by simp [ppMaskList, pp_maskList_zip ms xs ys]

private theorem pp_evalItems_maskList (db : Tables α) (S : Stack α) (g : List (Level α)) :
    ∀ (mask : List Bool) (items : List (Expr × String)),
      evalItems db S g (ppMaskList mask items) = ppMaskList mask (evalItems db S g items)
  | [], _ => by simp [ppMaskList, evalItems]
  | _ :: _, [] => by simp [ppMaskList, evalItems]
  | true :: ms, (_, _) :: rest => by simp [ppMaskList, evalItems, pp_evalItems_maskList db S g ms rest]
  | false :: ms, (_, _) :: rest => by simp [ppMaskList, evalItems, pp_evalItems_maskList db S g ms rest]

private theorem pp_window_map {β γ : Type} (f : β → γ) (off : Nat) (lim : Option Nat) (xs : List β) :
    window off lim (xs.map f) = (window off lim xs).map f := by
  cases lim with
  | none => simp [window, List.map_drop]
  | some n => simp [window, List.map_drop, List.map_take]

private theorem pp_evalSelect_pruneByMask (db : Tables α) (S : Stack α) (mask : List Bool) :
    ∀ (q : Select), ppCanPruneByMask mask q = true →
      evalSelect db S (ppPruneByMask mask q) = (evalSelect db S q).map (ppMaskList mask)
  | .mk false items froms filter grp [] off lim, _ => by
    cases grp with
    | none =>
      simp only [ppPruneByMask, evalSelect, orderRows_nil, Bool.false_eq_true, ↓reduceIte]
      rw [← pp_window_map]
      congr 1
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left; intro lv _
      exact pp_evalItems_maskList db (S ++ [lv]) [lv] mask items
    | some ks =>
      cases ks with
      | nil =>
        simp only [ppPruneByMask, evalSelect, orderRows_nil, Bool.false_eq_true, ↓reduceIte]
        rw [← pp_window_map]
        congr 1
        simp only [List.map_cons, List.map_nil]
        exact congrArg (· :: []) (pp_evalItems_maskList db _ _ mask items)
      | cons _ _ =>
        simp only [ppPruneByMask, evalSelect, orderRows_nil, Bool.false_eq_true, ↓reduceIte]
        rw [← pp_window_map]
        congr 1
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left; intro g _
        exact pp_evalItems_maskList db (S ++ [g.headD []]) g mask items
  | .unionAll names a b, hok => by
    simp only [ppCanPruneByMask, Bool.and_eq_true] at hok
    simp only [ppPruneByMask, evalSelect]
    rw [pp_evalSelect_pruneByMask db S mask a hok.1.2,
      pp_evalSelect_pruneByMask db S mask b hok.2,
      List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 1
    · apply List.map_congr_left; intro r _
      simp only [Function.comp_def, ← pp_maskList_map, ← pp_maskList_zip]
    · apply List.map_congr_left; intro r _
      simp only [Function.comp_def, ← pp_maskList_map, ← pp_maskList_zip]
  | .mk true .., hok => by cases hok
  | .mk false _ _ _ _ (_ :: _) _ _, hok => by cases hok

private theorem pp_evalSelect_outputNames_eq (db : Tables α) (S : Stack α) (mask : List Bool) :
    ∀ (q : Select), ppCanPruneByMask mask q = true →
      q.outputNames.length = mask.length ∧
      ∀ r ∈ evalSelect db S q, r.map Prod.fst = q.outputNames
  | .mk false items froms filter grp [] off lim, hok => by
    simp only [ppCanPruneByMask, beq_iff_eq] at hok
    refine ⟨by simpa [Select.outputNames] using hok, fun r hr => ?_⟩
    have hmem_win : ∀ {β : Type} {x : β} {xs : List β}, x ∈ window off lim xs → x ∈ xs := by
      intro β x xs hx
      cases lim with
      | none => exact List.mem_of_mem_drop hx
      | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    cases grp with
    | none =>
      simp only [evalSelect, orderRows_nil, Bool.false_eq_true, ↓reduceIte] at hr
      have hr' := hmem_win hr
      simp only [List.mem_map] at hr'
      obtain ⟨p, _, rfl⟩ := hr'
      exact evalItems_map_fst db (S ++ [p.1]) p.2 items
    | some ks =>
      cases ks with
      | nil =>
        simp only [evalSelect, orderRows_nil, Bool.false_eq_true, ↓reduceIte] at hr
        have hr' := hmem_win hr
        simp only [List.mem_map] at hr'
        obtain ⟨p, _, rfl⟩ := hr'
        exact evalItems_map_fst db (S ++ [p.1]) p.2 items
      | cons _ _ =>
        simp only [evalSelect, orderRows_nil, Bool.false_eq_true, ↓reduceIte] at hr
        have hr' := hmem_win hr
        simp only [List.mem_map] at hr'
        obtain ⟨p, _, rfl⟩ := hr'
        exact evalItems_map_fst db (S ++ [p.1]) p.2 items
  | .unionAll names a b, hok => by
    simp only [ppCanPruneByMask, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hlen, ha⟩, hb⟩ := hok
    obtain ⟨hlenA, hrowsA⟩ := pp_evalSelect_outputNames_eq db S mask a ha
    obtain ⟨hlenB, hrowsB⟩ := pp_evalSelect_outputNames_eq db S mask b hb
    refine ⟨hlen, fun r hr => ?_⟩
    simp only [evalSelect, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r0, hr0, rfl⟩ | ⟨r0, hr0, rfl⟩
    · have hlen0 : (r0.map Prod.snd).length = names.length := by
        have h1 := congrArg List.length (hrowsA r0 hr0)
        simp only [List.length_map] at h1 ⊢
        omega
      have hzip : ∀ {β γ : Type} (xs : List β) (ys : List γ), xs.length = ys.length →
          (xs.zip ys).map Prod.fst = xs := by
        intro β γ xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro ys h
          cases ys with
          | nil => simp at h
          | cons y ys => simp at h; simp [ih ys h]
      simp [Select.outputNames, hzip names (r0.map Prod.snd) hlen0.symm]
    · have hlen0 : (r0.map Prod.snd).length = names.length := by
        have h1 := congrArg List.length (hrowsB r0 hr0)
        simp only [List.length_map] at h1 ⊢
        omega
      have hzip : ∀ {β γ : Type} (xs : List β) (ys : List γ), xs.length = ys.length →
          (xs.zip ys).map Prod.fst = xs := by
        intro β γ xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro ys h
          cases ys with
          | nil => simp at h
          | cons y ys => simp at h; simp [ih ys h]
      simp [Select.outputNames, hzip names (r0.map Prod.snd) hlen0.symm]
  | .mk true .., hok => by cases hok
  | .mk false _ _ _ _ (_ :: _) _ _, hok => by cases hok

private theorem pp_lookupCell_maskList :
    ∀ (mask : List Bool) (r : OutRow α) (c : String),
      (r.map Prod.fst).Nodup →
      (ppMaskList mask (r.map Prod.fst)).contains c = true →
      lookupCell (ppMaskList mask r) c = lookupCell r c
  | [], _, _, _, hc => by simp [ppMaskList] at hc
  | _ :: _, [], _, _, hc => by simp [ppMaskList] at hc
  | true :: ms, (k, v) :: rest, c, hnd, hc => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, ppMaskList, lookupCell, List.find?_cons] at hc ⊢
    cases hkc : (k == c) with
    | true => rfl
    | false =>
      have hne : c ≠ k := fun h => by subst h; simp at hkc
      simp only [List.contains_cons, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hc
      exact pp_lookupCell_maskList ms rest c hnd.2 hc
  | false :: ms, (k, v) :: rest, c, hnd, hc => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, ppMaskList] at hc ⊢
    have hmem : c ∈ rest.map Prod.fst := by
      have hsub : ∀ (m : List Bool) (xs : List String), ∀ x ∈ ppMaskList m xs, x ∈ xs := by
        intro m xs x hx
        induction m generalizing xs with
        | nil => simp [ppMaskList] at hx
        | cons b bs ihm =>
          cases xs with
          | nil => simp [ppMaskList] at hx
          | cons y ys =>
            cases b with
            | true =>
              simp only [ppMaskList, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ihm ys hx')
            | false => exact List.mem_cons_of_mem _ (ihm ys hx)
      exact hsub ms (rest.map Prod.fst) c (List.contains_iff_mem.mp hc)
    have hne : k ≠ c := fun h => hnd.1 (h ▸ hmem)
    simp only [lookupCell, List.find?_cons, beq_eq_false_iff_ne.mpr hne]
    exact pp_lookupCell_maskList ms rest c hnd.2 hc

private def PpLvPruneRel (pos : Nat) (livePred : String → Bool) (lv₁ lv₂ : Level α) : Prop :=
  lv₁.length = lv₂.length ∧
  (∀ p, p ≠ pos → lv₁[p]? = lv₂[p]?) ∧
  ∀ r₁ r₂, lv₁[pos]? = some r₁ → lv₂[pos]? = some r₂ →
    ∀ c, livePred c = true → r₂ c = r₁ c

private def PpPosPruneRel (lvl pos : Nat) (livePred : String → Bool)
    (d : Nat) (S₁ S₂ : Stack α) : Prop :=
  d = S₁.length ∧ S₁.length = S₂.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    PpLvPruneRel pos livePred lv₁ lv₂

private theorem pp_posPrune_spec (db : Tables α) (lvl pos : Nat) (livePred : String → Bool) :
    MapColsSpec db (some lvl)
      (fun l p c => if l == lvl && p == pos then livePred c else true)
      Expr.col (PpPosPruneRel lvl pos livePred) where
  push d S₁ S₂ lv h hstop := by
    obtain ⟨hd, hlen, hoth, hlv⟩ := h
    have hne : d ≠ lvl := fun heq => hstop (by simp [heq])
    refine ⟨by simp [nextDepth, hd], by simp [hlen], fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
    · by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hoth l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · by_cases hlt : lvl < S₁.length
      · rw [List.getElem?_append_left hlt] at h1
        rw [List.getElem?_append_left (by omega)] at h2
        exact hlv lv₁ lv₂ h1 h2
      · exfalso
        have hgt : S₁.length + 1 ≤ lvl := by omega
        rw [List.getElem?_eq_none (by simp; omega)] at h1; cases h1
  onStop d S₁ S₂ h hstop := by
    obtain ⟨hd, hlen, hoth, _⟩ := h
    simp only [beq_iff_eq, Option.some.injEq] at hstop
    apply List.ext_getElem?
    intro l
    by_cases hl : l = lvl
    · subst hl
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · exact hoth l hl
  onCol d S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨_, hlen, hoth, hlv⟩ := h
    by_cases hl : l = lvl
    · subst hl
      cases h1 : S₁[l]? with
      | none =>
        have hge : S₁.length ≤ l := List.getElem?_eq_none_iff.mp h1
        have h2 : S₂[l]? = none := List.getElem?_eq_none (by omega)
        simp [evalExpr, lookupCol, h1, h2]
      | some lv₁ =>
        have hlt : l < S₁.length := (List.getElem?_eq_some_iff.mp h1).1
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨_, hp_oth, hp_eq⟩ := hlv lv₁ lv₂ h1 h2
          by_cases hp : p = pos
          · subst hp
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hpred
            simp only [evalExpr, lookupCol, h1, h2]
            cases hr1 : lv₁[p]? with
            | none =>
              have hlenlv := (hlv lv₁ lv₂ h1 h2).1
              have hge : lv₁.length ≤ p := List.getElem?_eq_none_iff.mp hr1
              rw [List.getElem?_eq_none (by omega)]
            | some r₁ =>
              have hlenlv := (hlv lv₁ lv₂ h1 h2).1
              have hltlv : p < lv₁.length := (List.getElem?_eq_some_iff.mp hr1).1
              cases hr2 : lv₂[p]? with
              | none => exact absurd (List.getElem?_eq_none_iff.mp hr2) (Nat.not_le.mpr (by omega))
              | some r₂ => exact hp_eq r₁ r₂ hr1 hr2 c hpred
          · simp only [evalExpr, lookupCol, h1, h2, hp_oth p hp]
    · simp only [evalExpr, lookupCol, hoth l hl]

private theorem pp_posPrune_stack (S : Stack α) (pos : Nat) (livePred : String → Bool)
    {lv₁ lv₂ : Level α} (h : PpLvPruneRel pos livePred lv₁ lv₂) :
    PpPosPruneRel S.length pos livePred (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]) := by
  refine ⟨by simp, by simp, fun l hl => ?_, fun a b ha hb => ?_⟩
  · by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha; subst hb; exact h

private theorem pp_lvPrune_append_same {pos : Nat} {livePred : String → Bool}
    {lv₁ lv₂ : Level α} (h : PpLvPruneRel pos livePred lv₁ lv₂) (row : Row α) :
    PpLvPruneRel pos livePred (lv₁ ++ [row]) (lv₂ ++ [row]) := by
  obtain ⟨hlen, hoth, heq⟩ := h
  refine ⟨by simp [hlen], fun p hp => ?_, fun r₁ r₂ h1 h2 c hc => ?_⟩
  · by_cases hlt : p < lv₁.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]
      exact hoth p hp
    · by_cases hlt2 : p < lv₁.length + 1
      · have heq' : p = lv₁.length := by omega
        subst heq'; simp [hlen]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · by_cases hlt : pos < lv₁.length
    · rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact heq r₁ r₂ h1 h2 c hc
    · by_cases hlt2 : pos < lv₁.length + 1
      · have heq' : pos = lv₁.length := by omega
        subst heq'
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at h1
        rw [hlen] at h2
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at h2
        subst h1; subst h2; rfl
      · rw [List.getElem?_eq_none (by simp; omega)] at h1; cases h1

private theorem pp_lvPrune_append_at {pos : Nat} {livePred : String → Bool}
    {lv₁ lv₂ : Level α} (h : PpLvPruneRel pos livePred lv₁ lv₂)
    (hlenPos : lv₁.length = pos) {r₁ r₂ : Row α}
    (hr : ∀ c, livePred c = true → r₂ c = r₁ c) :
    PpLvPruneRel pos livePred (lv₁ ++ [r₁]) (lv₂ ++ [r₂]) := by
  obtain ⟨hlen, hoth, _⟩ := h
  refine ⟨by simp [hlen], fun p hp => ?_, fun a b ha hb c hc => ?_⟩
  · by_cases hlt : p < lv₁.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]
      exact hoth p hp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · rw [List.getElem?_append_right (by omega), hlenPos, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at ha
    rw [List.getElem?_append_right (by omega), ← hlen, hlenPos, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hb
    subst ha; subst hb; exact hr c hc

private theorem pp_lvPrune_append_nulls {pos : Nat} {livePred : String → Bool}
    {lv₁ lv₂ : Level α} (h : PpLvPruneRel pos livePred lv₁ lv₂) (n : Nat) :
    PpLvPruneRel pos livePred (lv₁ ++ List.replicate n nullRow) (lv₂ ++ List.replicate n nullRow) := by
  induction n with
  | zero => simpa using h
  | succ m ih =>
    have hrep : ∀ k, List.replicate (k + 1) (nullRow (α := α)) = List.replicate k nullRow ++ [nullRow] := by
      intro k
      induction k with
      | zero => rfl
      | succ j ihj =>
        calc List.replicate (j + 2) (nullRow (α := α))
            = nullRow :: List.replicate (j + 1) nullRow := List.replicate_succ ..
          _ = nullRow :: (List.replicate j nullRow ++ [nullRow]) := congrArg (nullRow :: ·) ihj
          _ = (nullRow :: List.replicate j nullRow) ++ [nullRow] := rfl
          _ = List.replicate (j + 1) nullRow ++ [nullRow] := congrArg (· ++ [nullRow]) (List.replicate_succ ..).symm
    rw [hrep m, ← List.append_assoc, ← List.append_assoc]
    exact pp_lvPrune_append_same ih nullRow

private theorem pp_evalItem_eq_of_lvRel (db : Tables α) (S : Stack α) (pos : Nat)
    (livePred : String → Bool) (it : Item)
    (hcol : it.allCols (some S.length)
      (fun l p c => if l == S.length && p == pos then livePred c else true) S.length = true)
    {lv₁ lv₂ : Level α} (hrel : PpLvPruneRel pos livePred lv₁ lv₂) :
    evalItem db S lv₂ it = evalItem db S lv₁ it := by
  have hspec := pp_posPrune_spec db S.length pos livePred
  have hst := pp_posPrune_stack S pos livePred hrel
  cases it with
  | table _ => rfl
  | derived _ => rfl
  | magicRecTrail _ _ _ _ _ _ _ _ _ _ => rfl
  | windowAgg _ _ _ _ => rfl
  | unnest e =>
    simp only [Item.allCols, nextDepth] at hcol
    have he := evalExpr_mapCols hspec hst .nil e hcol
    rw [Expr.mapCols_id] at he
    simp [evalItem, he]
  | lateral q =>
    simp only [Item.allCols, nextDepth] at hcol
    have hq := evalSelect_mapCols hspec hst q hcol
    rw [Select.mapCols_id] at hq
    simp [evalItem, hq]
  | reach et near far tt tk sk =>
    simp only [Item.allCols, nextDepth] at hcol
    have hv := evalValues_mapCols hspec hst .nil sk hcol
    rw [exprsMapCols_id] at hv
    simp [evalItem, hv]
  | minDepthReach et near far tt tk sk =>
    simp only [Item.allCols, nextDepth] at hcol
    have hv := evalValues_mapCols hspec hst .nil sk hcol
    rw [exprsMapCols_id] at hv
    simp [evalItem, hv]
  | recTrail et near far eid tt tk tcols minD sk sc prior kf =>
    simp only [Item.allCols, nextDepth] at hcol
    obtain ⟨h123, h4c⟩ := Bool.and_eq_true _ _ |>.mp hcol
    obtain ⟨h12, h3c⟩ := Bool.and_eq_true _ _ |>.mp h123
    obtain ⟨h1c, h2c⟩ := Bool.and_eq_true _ _ |>.mp h12
    have h1 := evalValues_mapCols hspec hst .nil sk h1c
    have h2 := evalNamedExprs_mapCols hspec hst .nil sc h2c
    have h3 := evalValueLists_mapCols hspec hst .nil prior h3c
    have h4 := evalKeyFilters_mapCols hspec hst .nil kf h4c
    rw [exprsMapCols_id] at h1; rw [namedExprsMapCols_id] at h2
    rw [exprListsMapCols_id] at h3; rw [keyFiltersMapCols_id] at h4
    simp [evalItem, h1, h2, h3, h4]

private theorem pp_forall2_flatMap {β γ δ ε : Type} {R : β → γ → Prop} {Q : δ → ε → Prop}
    {xs : List β} {ys : List γ} {f : β → List δ} {g : γ → List ε}
    (h : Forall2 R xs ys) (hf : ∀ x y, R x y → Forall2 Q (f x) (g y)) :
    Forall2 Q (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact Forall2.append (hf _ _ hxy) ih

private theorem pp_forall2_filter {β γ : Type} {R : β → γ → Prop}
    {P₁ : β → Bool} {P₂ : γ → Bool} {xs : List β} {ys : List γ}
    (h : Forall2 R xs ys) (hP : ∀ x y, R x y → P₂ y = P₁ x) :
    Forall2 R (xs.filter P₁) (ys.filter P₂) := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih =>
    simp only [List.filter_cons, hP _ _ hxy]
    split
    · exact .cons hxy ih
    · exact ih

private theorem pp_forall2_groupBy {β γ κ : Type} [DecidableEq κ] {R : β → γ → Prop}
    {k₁ : β → κ} {k₂ : γ → κ} {xs : List β} {ys : List γ}
    (h : Forall2 R xs ys) (hk : ∀ x y, R x y → k₂ y = k₁ x) :
    Forall2 (Forall2 R) (groupBy k₁ xs) (groupBy k₂ ys) := by
  have haux : ∀ (n : Nat) (xs : List β) (ys : List γ), xs.length ≤ n →
      Forall2 R xs ys → Forall2 (Forall2 R) (groupBy k₁ xs) (groupBy k₂ ys) := by
    intro n
    induction n with
    | zero =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => simp [groupBy]; exact .nil
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs ys hlen hrel
      cases xs with
      | nil => cases hrel; simp [groupBy]; exact .nil
      | cons x xs' =>
        cases ys with
        | nil => cases hrel
        | cons y ys' =>
          cases hrel with
          | cons hxy htail =>
            simp only [groupBy]
            have heq_k : k₂ y = k₁ x := hk x y hxy
            have hsame := pp_forall2_filter (P₁ := fun a => decide (k₁ a = k₁ x))
              (P₂ := fun b => decide (k₂ b = k₂ y)) htail (fun a b hab => by simp only [hk a b hab, heq_k])
            have hdiff := pp_forall2_filter (P₁ := fun a => !decide (k₁ a = k₁ x))
              (P₂ := fun b => !decide (k₂ b = k₂ y)) htail (fun a b hab => by simp only [hk a b hab, heq_k])
            exact .cons (.cons hxy hsame)
              (ih _ _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) hdiff)
  exact haux xs.length xs ys (Nat.le_refl _) h

private theorem pp_crossItems_rel_same (db : Tables α) (S : Stack α) (pos : Nat)
    (livePred : String → Bool) :
    ∀ (is : List Item) (acc₁ acc₂ : List (Level α)),
      itemListAllCols (some S.length)
        (fun l p c => if l == S.length && p == pos then livePred c else true) S.length is = true →
      Forall2 (PpLvPruneRel pos livePred) acc₁ acc₂ →
      Forall2 (PpLvPruneRel pos livePred) (crossItems db S is acc₁) (crossItems db S is acc₂)
  | [], _, _, _, hacc => hacc
  | i :: rest, acc₁, acc₂, hcol, hacc => by
    simp only [itemListAllCols] at hcol
    obtain ⟨hc1, hc2⟩ := Bool.and_eq_true _ _ |>.mp hcol
    simp only [crossItems]
    apply pp_crossItems_rel_same db S pos livePred rest _ _ hc2
    apply pp_forall2_flatMap hacc
    intro lv₁ lv₂ hlv
    rw [pp_evalItem_eq_of_lvRel db S pos livePred i hc1 hlv]
    induction (evalItem db S lv₁ i) with
    | nil => exact .nil
    | cons r rs ih => exact .cons (pp_lvPrune_append_same hlv r) ih

private theorem pp_evalFroms_rel_same (db : Tables α) (S : Stack α) (pos : Nat)
    (livePred : String → Bool) :
    ∀ (fs : List From) (acc₁ acc₂ : List (Level α)),
      fromsAllCols (some S.length)
        (fun l p c => if l == S.length && p == pos then livePred c else true) S.length fs = true →
      Forall2 (PpLvPruneRel pos livePred) acc₁ acc₂ →
      Forall2 (PpLvPruneRel pos livePred) (evalFroms db S fs acc₁) (evalFroms db S fs acc₂)
  | [], _, _, _, hacc => hacc
  | .item i :: rest, acc₁, acc₂, hcol, hacc => by
    simp only [fromsAllCols] at hcol
    obtain ⟨hc1, hc2⟩ := Bool.and_eq_true _ _ |>.mp hcol
    simp only [evalFroms]
    apply pp_evalFroms_rel_same db S pos livePred rest _ _ hc2
    apply pp_forall2_flatMap hacc
    intro lv₁ lv₂ hlv
    rw [pp_evalItem_eq_of_lvRel db S pos livePred i hc1 hlv]
    induction (evalItem db S lv₁ i) with
    | nil => exact .nil
    | cons r rs ih => exact .cons (pp_lvPrune_append_same hlv r) ih
  | .leftJoin is on :: rest, acc₁, acc₂, hcol, hacc => by
    simp only [fromsAllCols, nextDepth] at hcol
    obtain ⟨hc12, hc3⟩ := Bool.and_eq_true _ _ |>.mp hcol
    obtain ⟨hc1, hc2⟩ := Bool.and_eq_true _ _ |>.mp hc12
    simp only [evalFroms]
    apply pp_evalFroms_rel_same db S pos livePred rest _ _ hc3
    apply pp_forall2_flatMap hacc
    intro lv₁ lv₂ hlv
    have hcr := pp_crossItems_rel_same db S pos livePred is [lv₁] [lv₂] hc1 (.cons hlv .nil)
    have hspec := pp_posPrune_spec db S.length pos livePred
    have hms := pp_forall2_filter (P₁ := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
      (P₂ := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) hcr (fun a b hab => by
        have he := evalExpr_mapCols hspec (pp_posPrune_stack S pos livePred hab) .nil on hc2
        rw [Expr.mapCols_id] at he
        exact congrArg isTrue he)
    have hemp : ((crossItems db S is [lv₂]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))).isEmpty =
        ((crossItems db S is [lv₁]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))).isEmpty := by
      have haux : ∀ {xs ys : List (Level α)}, Forall2 (PpLvPruneRel pos livePred) xs ys → ys.isEmpty = xs.isEmpty := by
        intro xs ys h; cases h <;> rfl
      exact haux hms
    rw [hemp]
    split
    · have hmap : ∀ (js : List Item), js.map (fun _ => nullRow (α := α)) = List.replicate js.length nullRow := by
        intro js; induction js with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.length_cons, List.replicate_succ, ih]
      rw [hmap is]
      exact .cons (pp_lvPrune_append_nulls hlv is.length) .nil
    · exact hms

private theorem pp_evalSelect_eq_of_froms_rel (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (froms₁ froms₂ : List From)
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (pos : Nat) (livePred : String → Bool)
    (hItems : itemsAllCols (some S.length)
      (fun l p c => if l == S.length && p == pos then livePred c else true) (S.length + 1) items = true)
    (hFilter : exprsAllCols (some S.length)
      (fun l p c => if l == S.length && p == pos then livePred c else true) (S.length + 1) filter = true)
    (hGrp : optExprsAllCols (some S.length)
      (fun l p c => if l == S.length && p == pos then livePred c else true) (S.length + 1) grp = true)
    (hfroms : Forall2 (PpLvPruneRel pos livePred)
      (evalFroms db S froms₁ [[]]) (evalFroms db S froms₂ [[]])) :
    evalSelect db S (.mk d items froms₂ filter grp ord off lim) =
    evalSelect db S (.mk d items froms₁ filter grp ord off lim) := by
  have hspec := pp_posPrune_spec db S.length pos livePred
  have hkept : Forall2 (PpLvPruneRel pos livePred)
      ((evalFroms db S froms₁ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
      ((evalFroms db S froms₂ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
    apply pp_forall2_filter hfroms
    intro lv₁ lv₂ hlv
    rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
    have hv := evalValues_mapCols hspec (pp_posPrune_stack S pos livePred hlv) .nil filter hFilter
    rw [exprsMapCols_id] at hv
    exact congrArg (·.all isTrue) hv
  have hitems_eq : ∀ {hd₁ hd₂ : Level α} {g₁ g₂ : List (Level α)},
      PpLvPruneRel pos livePred hd₁ hd₂ →
      Forall2 (PpLvPruneRel pos livePred) g₁ g₂ →
      evalItems db (S ++ [hd₂]) g₂ items = evalItems db (S ++ [hd₁]) g₁ items := by
    intro hd₁ hd₂ g₁ g₂ hhd hg
    have hfg : Forall2 (fun l1 l2 => PpPosPruneRel S.length pos livePred (S.length + 1)
        ((S ++ [hd₁]).dropLast ++ [l1]) ((S ++ [hd₂]).dropLast ++ [l2])) g₁ g₂ := by
      rw [pp_dropLast_append_singleton, pp_dropLast_append_singleton]
      induction hg with
      | nil => exact .nil
      | cons h1 _ ih => exact .cons (pp_posPrune_stack S pos livePred h1) ih
    have hi := evalItems_mapCols hspec (pp_posPrune_stack S pos livePred hhd) hfg items hItems
    rw [itemsMapCols_id] at hi
    exact hi
  cases grp with
  | none =>
    simp only [evalSelect]
    have hout :
        (((evalFroms db S froms₂ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
          fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) =
        (((evalFroms db S froms₁ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
          fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
      simp only [List.map_map, Function.comp_def]
      exact (Forall2.map_eq (R := PpLvPruneRel pos livePred)
        (fun a b hab => (hitems_eq hab (.cons hab .nil)).symm) hkept).symm
    rw [hout]
  | some ks =>
    cases ks with
    | nil =>
      simp only [evalSelect]
      have hout :
          evalItems db (S ++ [((evalFroms db S froms₂ [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) filter).headD []])
            ((evalFroms db S froms₂ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) items =
          evalItems db (S ++ [((evalFroms db S froms₁ [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) filter).headD []])
            ((evalFroms db S froms₁ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) items := by
        have hstep : ∀ {xs₁ xs₂ : List (Level α)},
            Forall2 (PpLvPruneRel pos livePred) xs₁ xs₂ →
            evalItems db (S ++ [xs₂.headD []]) xs₂ items =
            evalItems db (S ++ [xs₁.headD []]) xs₁ items := by
          intro xs₁ xs₂ hxs
          cases hxs with
          | nil => rfl
          | cons h1 htail => exact hitems_eq h1 (.cons h1 htail)
        exact hstep hkept
      exact congrArg (fun x => window off lim (orderRows ord (if d = true then uniqueBy id [x] else [x]))) hout
    | cons k ks' =>
      simp only [evalSelect]
      have hgb : Forall2 (Forall2 (PpLvPruneRel pos livePred))
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
            ((evalFroms db S froms₁ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter))
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
            ((evalFroms db S froms₂ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)) := by
        apply pp_forall2_groupBy hkept
        intro lv₁ lv₂ hlv
        rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
        have hv := evalValues_mapCols hspec (pp_posPrune_stack S pos livePred hlv) .nil (k :: ks') hGrp
        rw [exprsMapCols_id] at hv
        exact hv
      have hne := groupBy_nonempty (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
        ((evalFroms db S froms₁ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
      have hout :
          ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
            ((evalFroms db S froms₂ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map
              fun g => (g.headD [], g)).map (fun p => evalItems db (S ++ [p.1]) p.2 items) =
          ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
            ((evalFroms db S froms₁ [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map
              fun g => (g.headD [], g)).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        simp only [List.map_map, Function.comp_def]
        have hstep : ∀ {gs₁ gs₂ : List (List (Level α))},
            Forall2 (Forall2 (PpLvPruneRel pos livePred)) gs₁ gs₂ →
            (∀ g ∈ gs₁, g ≠ []) →
            gs₂.map (fun g => evalItems db (S ++ [g.headD []]) g items) =
            gs₁.map (fun g => evalItems db (S ++ [g.headD []]) g items) := by
          intro gs₁ gs₂ hgs hne'
          induction hgs with
          | nil => rfl
          | cons hg _ ih =>
            rename_i g₁ g₂ _ _
            have hgne := hne' _ List.mem_cons_self
            cases hg with
            | nil => exact absurd rfl hgne
            | cons hhd htl =>
              simp only [List.map_cons, List.headD_cons]
              rw [hitems_eq hhd (.cons hhd htl), ih (fun g hmem => hne' g (List.mem_cons_of_mem _ hmem))]
        exact hstep hgb hne
      rw [hout]

private theorem pp_tryPruneDerived_rel (db : Tables α) (S : Stack α) (pos : Nat)
    (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (grp : Option (List Expr)) (inner : Select) :
    let inner' := ppTryPruneDerived S.length pos items froms filter grp inner
    inner' = inner ∨
    ∃ livePred : String → Bool,
      itemsAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) (S.length + 1) items = true ∧
      exprsAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) (S.length + 1) filter = true ∧
      optExprsAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) (S.length + 1) grp = true ∧
      fromsAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) S.length froms = true ∧
      Forall2 (fun r₁ r₂ => ∀ c, livePred c = true → r₂ c = r₁ c)
        ((evalSelect db S inner).map lookupCell)
        ((evalSelect db S inner').map lookupCell) := by
  unfold ppTryPruneDerived
  dsimp only
  split
  · rename_i hnd
    simp only [decide_eq_true_eq] at hnd
    let names := inner.outputNames
    let mask := ppDemandMask S.length pos names items froms filter grp
    let keptNames := ppMaskList mask names
    let keptPred : Nat → Nat → String → Bool := fun l p c =>
      if l == S.length && p == pos then keptNames.contains c else true
    by_cases hcond : (mask.any (!·) &&
        ppCanPruneByMask mask inner &&
        itemsAllCols (some S.length) keptPred (S.length + 1) items &&
        exprsAllCols (some S.length) keptPred (S.length + 1) filter &&
        optExprsAllCols (some S.length) keptPred (S.length + 1) grp &&
        fromsAllCols (some S.length) keptPred S.length froms) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨_, hcan⟩, hI⟩, hF⟩, hG⟩, hFr⟩ := hcond
      right
      refine ⟨fun c => keptNames.contains c, hI, hF, hG, hFr, ?_⟩
      rw [pp_evalSelect_pruneByMask db S mask inner hcan, List.map_map]
      obtain ⟨_, hrows⟩ := pp_evalSelect_outputNames_eq db S mask inner hcan
      have haux : ∀ (rs : List (OutRow α)), (∀ r ∈ rs, r.map Prod.fst = names) →
          Forall2 (fun r₁ r₂ => ∀ c, keptNames.contains c = true → r₂ c = r₁ c)
            (rs.map lookupCell) (rs.map (lookupCell ∘ ppMaskList mask)) := by
        intro rs hrs
        induction rs with
        | nil => exact .nil
        | cons r rest ih =>
          refine .cons (fun c hc => ?_) (ih fun x hx => hrs x (List.mem_cons_of_mem _ hx))
          have hr_nm := hrs r (List.mem_cons_self ..)
          simp only [Function.comp_def]
          exact pp_lookupCell_maskList mask r c (hr_nm ▸ hnd) (hr_nm ▸ hc)
      exact haux (evalSelect db S inner) hrows
    · rw [if_neg hcond]; left; rfl
  · left; rfl

private theorem pp_pruneAtItemList_sound (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (pre suf : List From) (on : Expr) :
    ∀ (isPre isSuf : List Item),
      evalSelect db S (.mk d items
        (pre ++ [.leftJoin (isPre ++ ppPruneAtItemList S.length items filter grp
          (pre ++ [.leftJoin (isPre ++ isSuf) on] ++ suf) (width pre + isPre.length) isSuf) on] ++ suf)
        filter grp ord off lim) =
      evalSelect db S (.mk d items (pre ++ [.leftJoin (isPre ++ isSuf) on] ++ suf) filter grp ord off lim)
  | isPre, [] => by simp [ppPruneAtItemList]
  | isPre, i :: rest => by
    let pos := width pre + isPre.length
    cases hi : i with
    | derived inner =>
      let fullFroms := pre ++ [.leftJoin (isPre ++ .derived inner :: rest) on] ++ suf
      simp only [ppPruneAtItemList]
      let inner' := ppTryPruneDerived S.length pos items fullFroms filter grp inner
      -- Step 1: replace `inner` with `inner'` in `fullFroms`
      have hstep1 :
          evalSelect db S (.mk d items
            (pre ++ [.leftJoin (isPre ++ .derived inner' :: rest) on] ++ suf) filter grp ord off lim) =
          evalSelect db S (.mk d items fullFroms filter grp ord off lim) := by
        rcases pp_tryPruneDerived_rel db S pos items fullFroms filter grp inner with heq | ⟨livePred, hI, hF, hG, hFr, hrows⟩
        · have heq' : inner' = inner := heq
          rw [heq']
        · refine pp_evalSelect_eq_of_froms_rel db S d items fullFroms _
            filter grp ord off lim pos livePred hI hF hG ?_
          have hFr_split :
              fromsAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) S.length pre = true ∧
              itemListAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) S.length (isPre ++ .derived inner :: rest) = true ∧
              on.allCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) (S.length + 1) = true ∧
              fromsAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) S.length suf = true := by
            have happ : ∀ (fs gs : List From) (P : Nat → Nat → String → Bool),
                fromsAllCols (some S.length) P S.length (fs ++ gs) =
                (fromsAllCols (some S.length) P S.length fs && fromsAllCols (some S.length) P S.length gs) := by
              intro fs gs P; induction fs with
              | nil => simp [fromsAllCols]
              | cons f fs ih =>
                cases f with
                | item _ => simp [fromsAllCols, ih, Bool.and_assoc]
                | leftJoin _ _ => simp [fromsAllCols, ih, Bool.and_assoc]
            rw [happ, happ] at hFr
            simp only [fromsAllCols, nextDepth, Bool.and_true] at hFr
            obtain ⟨hFr12, hFrSuf'⟩ := Bool.and_eq_true _ _ |>.mp hFr
            obtain ⟨hFrPre', hFrMid⟩ := Bool.and_eq_true _ _ |>.mp hFr12
            obtain ⟨hIsAll', hOnAll'⟩ := Bool.and_eq_true _ _ |>.mp hFrMid
            exact ⟨hFrPre', hIsAll', hOnAll', hFrSuf'⟩
          obtain ⟨hFrPre, hIsAll, hOnAll, hFrSuf⟩ := hFr_split
          have hIs_split :
              itemListAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) S.length isPre = true ∧
              itemListAllCols (some S.length) (fun l p c => if l == S.length && p == pos then livePred c else true) S.length rest = true := by
            have happ : ∀ (xs ys : List Item) (P : Nat → Nat → String → Bool),
                itemListAllCols (some S.length) P S.length (xs ++ ys) =
                (itemListAllCols (some S.length) P S.length xs && itemListAllCols (some S.length) P S.length ys) := by
              intro xs ys P; induction xs with
              | nil => simp [itemListAllCols]
              | cons x xs ih => simp [itemListAllCols, ih, Bool.and_assoc]
            rw [happ] at hIsAll
            obtain ⟨hIs1, hIs23⟩ := Bool.and_eq_true _ _ |>.mp hIsAll
            simp only [itemListAllCols] at hIs23
            obtain ⟨_, hIs3⟩ := Bool.and_eq_true _ _ |>.mp hIs23
            exact ⟨hIs1, hIs3⟩
          rw [evalFroms_append, evalFroms_append, evalFroms_append, evalFroms_append]
          apply pp_evalFroms_rel_same db S pos livePred suf _ _ hFrSuf
          simp only [evalFroms]
          have hpre_len : ∀ lv ∈ evalFroms db S pre [[]], lv.length = width pre := fun lv hlv => by
            simpa using evalFroms_width_eq db S pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
          -- Apply `leftJoin` step
          have hlj : ∀ (acc : List (Level α)), (∀ lv ∈ acc, lv.length = width pre) →
              Forall2 (PpLvPruneRel pos livePred)
                (acc.flatMap fun lv =>
                  let ms := (crossItems db S (isPre ++ .derived inner :: rest) [lv]).filter
                    fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
                  if ms.isEmpty then [lv ++ (isPre ++ .derived inner :: rest).map fun _ => nullRow] else ms)
                (acc.flatMap fun lv =>
                  let ms := (crossItems db S (isPre ++ .derived inner' :: rest) [lv]).filter
                    fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
                  if ms.isEmpty then [lv ++ (isPre ++ .derived inner' :: rest).map fun _ => nullRow] else ms) := by
            intro acc hacc
            induction acc with
            | nil => exact .nil
            | cons lv lvs iha =>
              simp only [List.flatMap_cons]
              apply Forall2.append _ (iha fun x hx => hacc x (List.mem_cons_of_mem _ hx))
              have hlv_len := hacc lv List.mem_cons_self
              have hcross_eq : Forall2 (PpLvPruneRel pos livePred)
                  (crossItems db S (isPre ++ .derived inner :: rest) [lv])
                  (crossItems db S (isPre ++ .derived inner' :: rest) [lv]) := by
                have hcross_app : ∀ (xs ys : List Item) (a : List (Level α)),
                    crossItems db S (xs ++ ys) a = crossItems db S ys (crossItems db S xs a) := by
                  intro xs ys a; rw [← evalFroms_items, ← evalFroms_items, ← evalFroms_items,
                    List.map_append, evalFroms_append]
                rw [hcross_app, hcross_app]
                simp only [crossItems]
                apply pp_crossItems_rel_same db S pos livePred rest _ _ hIs_split.2
                have hpre_lv_len : ∀ x ∈ crossItems db S isPre [lv], x.length = pos := by
                  intro x hx
                  obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S isPre lv x hx
                  simp [hlv_len, hext, pos]
                have hmid : ∀ (xs : List (Level α)), (∀ x ∈ xs, x.length = pos) →
                    Forall2 (PpLvPruneRel pos livePred)
                      (xs.flatMap fun x => (evalItem db S x (.derived inner)).map fun r => x ++ [r])
                      (xs.flatMap fun x => (evalItem db S x (.derived inner')).map fun r => x ++ [r]) := by
                  intro xs hxs
                  induction xs with
                  | nil => exact .nil
                  | cons x xs' ihx =>
                    simp only [List.flatMap_cons, evalItem]
                    apply Forall2.append _ (ihx fun y hy => hxs y (List.mem_cons_of_mem _ hy))
                    have hx_len := hxs x List.mem_cons_self
                    have hx_refl : PpLvPruneRel pos livePred x x :=
                      ⟨rfl, fun _ _ => rfl, fun r₁ r₂ h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl⟩
                    have hmap : ∀ {rs₁ rs₂ : List (Row α)},
                        Forall2 (fun r₁ r₂ => ∀ c, livePred c = true → r₂ c = r₁ c) rs₁ rs₂ →
                        Forall2 (PpLvPruneRel pos livePred)
                          (rs₁.map fun r => x ++ [r]) (rs₂.map fun r => x ++ [r]) := by
                      intro rs₁ rs₂ hrs
                      induction hrs with
                      | nil => exact .nil
                      | cons hr _ ihr => exact .cons (pp_lvPrune_append_at hx_refl hx_len hr) ihr
                    exact hmap hrows
                exact hmid (crossItems db S isPre [lv]) hpre_lv_len
              have hspec := pp_posPrune_spec db S.length pos livePred
              have hms := pp_forall2_filter (P₁ := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
                (P₂ := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) hcross_eq (fun a b hab => by
                  have he := evalExpr_mapCols hspec (pp_posPrune_stack S pos livePred hab) .nil on hOnAll
                  rw [Expr.mapCols_id] at he
                  exact congrArg isTrue he)
              have hemp : ((crossItems db S (isPre ++ .derived inner' :: rest) [lv]).filter
                    fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty =
                  ((crossItems db S (isPre ++ .derived inner :: rest) [lv]).filter
                    fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty := by
                have haux : ∀ {xs ys : List (Level α)}, Forall2 (PpLvPruneRel pos livePred) xs ys → ys.isEmpty = xs.isEmpty := by
                  intro xs ys h; cases h <;> rfl
                exact haux hms
              rw [hemp]
              split
              · have hnull_eq : (isPre ++ .derived inner' :: rest).map (fun _ => nullRow (α := α)) =
                    (isPre ++ .derived inner :: rest).map (fun _ => nullRow (α := α)) := by
                  simp
                rw [hnull_eq]
                exact .cons ⟨rfl, fun _ _ => rfl, fun r₁ r₂ h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl⟩ .nil
              · exact hms
          exact hlj (evalFroms db S pre [[]]) hpre_len
      have hfroms_allCols_eq : ∀ (P : Nat → Nat → String → Bool),
          fromsAllCols (some S.length) P S.length (pre ++ [.leftJoin (isPre ++ .derived inner' :: rest) on] ++ suf) =
          fromsAllCols (some S.length) P S.length fullFroms := by
        intro P
        have happF : ∀ (fs gs : List From),
            fromsAllCols (some S.length) P S.length (fs ++ gs) =
            (fromsAllCols (some S.length) P S.length fs && fromsAllCols (some S.length) P S.length gs) := by
          intro fs gs; induction fs with
          | nil => simp [fromsAllCols]
          | cons f fs ih => cases f <;> simp [fromsAllCols, ih, Bool.and_assoc]
        have happI : ∀ (xs ys : List Item),
            itemListAllCols (some S.length) P S.length (xs ++ ys) =
            (itemListAllCols (some S.length) P S.length xs && itemListAllCols (some S.length) P S.length ys) := by
          intro xs ys; induction xs with
          | nil => simp [itemListAllCols]
          | cons x xs ih => simp [itemListAllCols, ih, Bool.and_assoc]
        simp only [fullFroms, happF, fromsAllCols, happI, itemListAllCols, Item.allCols, beq_self_eq_true,
          Bool.true_or]
      have hprune_congr : ∀ (p : Nat) (xs : List Item),
          ppPruneAtItemList S.length items filter grp fullFroms p xs =
          ppPruneAtItemList S.length items filter grp
            (pre ++ [.leftJoin (isPre ++ .derived inner' :: rest) on] ++ suf) p xs := by
        intro p xs
        induction xs generalizing p with
        | nil => rfl
        | cons x xs ih =>
          cases x with
          | derived q =>
            simp only [ppPruneAtItemList, ppTryPruneDerived, ppDemandMask, hfroms_allCols_eq, ih]
          | _ =>
            simp only [ppPruneAtItemList, ih]
      rw [hprune_congr (pos + 1) rest]
      have hrew : isPre ++ .derived inner' ::
          ppPruneAtItemList S.length items filter grp
            (pre ++ [.leftJoin (isPre ++ .derived inner' :: rest) on] ++ suf) (pos + 1) rest =
          (isPre ++ [Item.derived inner']) ++
          ppPruneAtItemList S.length items filter grp
            (pre ++ [.leftJoin ((isPre ++ [Item.derived inner']) ++ rest) on] ++ suf)
            (width pre + (isPre ++ [Item.derived inner']).length) rest := by
        simp [pos, List.append_assoc, Nat.add_assoc]
      rw [hrew]
      have hstep2 := pp_pruneAtItemList_sound db S d items filter grp ord off lim pre suf on
        (isPre ++ [.derived inner']) rest
      have hstep1' :
          evalSelect db S (.mk d items
            (pre ++ [.leftJoin ((isPre ++ [.derived inner']) ++ rest) on] ++ suf) filter grp ord off lim) =
          evalSelect db S (.mk d items fullFroms filter grp ord off lim) := by
        simpa [List.append_assoc] using hstep1
      exact hstep2.trans hstep1'
    | _ =>
      let fullFroms := pre ++ [.leftJoin (isPre ++ i :: rest) on] ++ suf
      simp only [ppPruneAtItemList]
      have h1 : isPre ++ i :: ppPruneAtItemList S.length items filter grp fullFroms (pos + 1) rest =
          (isPre ++ [i]) ++ ppPruneAtItemList S.length items filter grp
            (pre ++ [.leftJoin ((isPre ++ [i]) ++ rest) on] ++ suf)
            (width pre + (isPre ++ [i]).length) rest := by
        simp [fullFroms, pos, hi, List.append_assoc, Nat.add_assoc]
      rw [← hi, h1]
      have := pp_pruneAtItemList_sound db S d items filter grp ord off lim pre suf on (isPre ++ [i]) rest
      simpa [hi, List.append_assoc] using this

private theorem pp_pruneFromsStep_sound (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (froms : List From) (idx : Nat) :
    evalSelect db S (.mk d items (ppPruneFromsStep S.length items filter grp froms idx) filter grp ord off lim) =
    evalSelect db S (.mk d items froms filter grp ord off lim) := by
  have hgen : ∀ (pre suf : List From),
      evalSelect db S (.mk d items
        (pre ++ ppPruneFromsStep.go S.length items filter grp (pre ++ suf) idx (width pre) pre.length suf)
        filter grp ord off lim) =
      evalSelect db S (.mk d items (pre ++ suf) filter grp ord off lim) := by
    intro pre suf
    induction suf generalizing pre with
    | nil => simp [ppPruneFromsStep.go]
    | cons f rest ih =>
      cases f with
      | item i =>
        cases hi : i with
        | derived inner =>
          simp only [ppPruneFromsStep.go]
          by_cases hidx : (pre.length == idx) = true
          · rw [if_pos hidx]
            let fullFroms := pre ++ .item (.derived inner) :: rest
            let pos := width pre
            let inner' := ppTryPruneDerived S.length pos items fullFroms filter grp inner
            rcases pp_tryPruneDerived_rel db S pos items fullFroms filter grp inner with
              heq | ⟨livePred, hI, hF, hG, hFr, hrows⟩
            · rw [heq]
            · apply pp_evalSelect_eq_of_froms_rel db S d items fullFroms
                (pre ++ .item (.derived inner') :: rest)
                filter grp ord off lim pos livePred hI hF hG
              have hFrSuf : fromsAllCols (some S.length)
                  (fun l p c => if l == S.length && p == pos then livePred c else true) S.length rest = true := by
                have happ : ∀ (fs gs : List From) (P : Nat → Nat → String → Bool),
                    fromsAllCols (some S.length) P S.length (fs ++ gs) =
                    (fromsAllCols (some S.length) P S.length fs && fromsAllCols (some S.length) P S.length gs) := by
                  intro fs gs P; induction fs with
                  | nil => simp [fromsAllCols]
                  | cons g gs ihg => cases g <;> simp [fromsAllCols, ihg, Bool.and_assoc]
                rw [happ] at hFr
                obtain ⟨_, hFr2⟩ := Bool.and_eq_true _ _ |>.mp hFr
                simp only [fromsAllCols, Item.allCols, beq_self_eq_true, Bool.true_or, Bool.true_and] at hFr2
                exact hFr2
              rw [evalFroms_append, evalFroms_append]
              simp only [evalFroms]
              apply pp_evalFroms_rel_same db S pos livePred rest _ _ hFrSuf
              have hpre_len : ∀ lv ∈ evalFroms db S pre [[]], lv.length = pos := fun lv hlv => by
                simpa [pos] using evalFroms_width_eq db S pre 0 [[]]
                  (fun x hx => by simp at hx; subst hx; rfl) lv hlv
              have hmid : ∀ (xs : List (Level α)), (∀ x ∈ xs, x.length = pos) →
                  Forall2 (PpLvPruneRel pos livePred)
                    (xs.flatMap fun x => (evalItem db S x (.derived inner)).map fun r => x ++ [r])
                    (xs.flatMap fun x => (evalItem db S x (.derived inner')).map fun r => x ++ [r]) := by
                intro xs hxs
                induction xs with
                | nil => exact .nil
                | cons x xs' ihx =>
                  simp only [List.flatMap_cons, evalItem]
                  apply Forall2.append _ (ihx fun y hy => hxs y (List.mem_cons_of_mem _ hy))
                  have hx_len := hxs x List.mem_cons_self
                  have hx_refl : PpLvPruneRel pos livePred x x :=
                    ⟨rfl, fun _ _ => rfl, fun r₁ r₂ h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl⟩
                  have hmap : ∀ {rs₁ rs₂ : List (Row α)},
                      Forall2 (fun r₁ r₂ => ∀ c, livePred c = true → r₂ c = r₁ c) rs₁ rs₂ →
                      Forall2 (PpLvPruneRel pos livePred)
                        (rs₁.map fun r => x ++ [r]) (rs₂.map fun r => x ++ [r]) := by
                    intro rs₁ rs₂ hrs
                    induction hrs with
                    | nil => exact .nil
                    | cons hr _ ihr => exact .cons (pp_lvPrune_append_at hx_refl hx_len hr) ihr
                  exact hmap hrows
              exact hmid (evalFroms db S pre [[]]) hpre_len
          · rw [if_neg hidx]
            have hstep := ih (pre ++ [.item (.derived inner)])
            have hw : width (pre ++ [.item (.derived inner)]) = width pre + 1 := by
              rw [width_append]; rfl
            rw [hw] at hstep
            simpa [List.append_assoc] using hstep
        | _ =>
          simp only [ppPruneFromsStep.go, From.width]
          have hstep := ih (pre ++ [.item i])
          have hw : width (pre ++ [.item i]) = width pre + 1 := by
            rw [width_append]; rfl
          rw [hw] at hstep
          simpa [hi, List.append_assoc] using hstep
      | leftJoin is on =>
        simp only [ppPruneFromsStep.go]
        by_cases hidx : (pre.length == idx) = true
        · rw [if_pos hidx]
          have hlj := pp_pruneAtItemList_sound db S d items filter grp ord off lim pre rest on [] is
          simpa [List.append_assoc] using hlj
        · rw [if_neg hidx]
          have hstep := ih (pre ++ [.leftJoin is on])
          have hw : width (pre ++ [.leftJoin is on]) = width pre + is.length := by
            rw [width_append]; simp [width, From.width]
          rw [hw] at hstep
          simpa [List.append_assoc] using hstep
  simpa [ppPruneFromsStep, width] using hgen [] froms

theorem pruneUnionAndJoinColsOnSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (pruneUnionAndJoinColsOnSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [pruneUnionAndJoinColsOnSelect]
    have hfold : ∀ (idxs : List Nat) (fs : List From),
        evalSelect db S (.mk d items
          (idxs.foldl (fun cur idx => ppPruneFromsStep S.length items filter grp cur idx) fs)
          filter grp ord off lim) =
        evalSelect db S (.mk d items fs filter grp ord off lim) := by
      intro idxs
      induction idxs with
      | nil => intro _; rfl
      | cons i rest ih =>
        intro fs
        simp only [List.foldl_cons]
        exact (ih _).trans (pp_pruneFromsStep_sound db S d items filter grp ord off lim fs i)
    exact hfold (List.range froms.length) froms

/-- **Unconditional soundness of `pruneUnionAndJoinCols` (`proj.prune`).** -/
theorem pruneUnionAndJoinCols_sound (db : Tables α) (q : Query) :
    evalQuery db (pruneUnionAndJoinCols q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (pruneUnionAndJoinColsOnSelect_sound db) [] q

end PruneUnionJoinSound

/-! ## Pass 3: `proj.nested-field-prune` (`pruneNestedFields`) -/

/-- Recognized JSON/struct/map object builder functions taking alternating `(key, value)` pairs. -/
def isJsonBuilderFn (name : String) : Bool :=
  name == "jsonb_build_object" || name == "json_build_object" || name == "map"

/-- Recognized JSON/struct/map key extraction functions taking `(obj, key)`. -/
def isJsonExtractFn (name : String) : Bool :=
  name == "jsonb_extract" || name == "json_extract" ||
  name == "->" || name == "->>" ||
  name == "__pg_jsonb_get" || name == "__pg_jsonb_text" || name == "__graph_field"

/-- Flatten `(key, val)` pairs into the argument list passed to `Scalar.evalFn buildFn`. -/
def flattenJsonValPairs {α : Type} [Scalar α] : List (String × Option α) → List (Option α)
  | [] => []
  | (k, v) :: rest => Scalar.ofLit (.string k) :: v :: flattenJsonValPairs rest

/-- Semantic laws for JSON/struct/map object construction and key extraction:
extracting a string key `k` from a built object depends only on the matching key's
value (pruning any subset of other keys preserves extraction of `k`). -/
structure JsonExtractLaws (α : Type) [Scalar α] : Prop where
  extract_prune :
    ∀ (buildFn extFn : String),
      isJsonBuilderFn buildFn = true →
      isJsonExtractFn extFn = true →
      ∀ (pairs pruned : List (String × Option α)) (k : String),
        (pairs.map Prod.fst).Nodup →
        (∀ p ∈ pruned, p ∈ pairs) →
        (pruned.map Prod.fst).Nodup →
        (∀ v, (k, v) ∈ pairs → (k, v) ∈ pruned) →
        Scalar.evalFn extFn
          [Scalar.evalFn buildFn (flattenJsonValPairs pruned), Scalar.ofLit (.string k)] =
        Scalar.evalFn extFn
          [Scalar.evalFn buildFn (flattenJsonValPairs pairs), Scalar.ofLit (.string k)]

private def ppParseJsonPairs : List Expr → Option (List (String × Expr))
  | [] => some []
  | .lit (.string k) :: v :: rest =>
    (ppParseJsonPairs rest).map fun ps => (k, v) :: ps
  | _ => none

private def ppFlattenJsonPairs : List (String × Expr) → List Expr
  | [] => []
  | (k, v) :: rest => .lit (.string k) :: v :: ppFlattenJsonPairs rest

mutual
/-- Collect all literal string keys extracted from `(lvl, 0, colName)` in an expression. -/
private def ppCollectJsonKeys (lvl : Nat) (colName : String) : Expr → List String
  | .fn extFn [.col l p c, .lit (.string k)] =>
    if isJsonExtractFn extFn && l == lvl && p == 0 && c == colName then [k] else []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    ppCollectJsonKeys lvl colName a ++ ppCollectJsonKeys lvl colName b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    ppCollectJsonKeys lvl colName a
  | .caseWhen arms o =>
    ppCollectJsonKeysArms lvl colName arms ++ ppCollectJsonKeys lvl colName o
  | .fn _ args | .array args => ppCollectJsonKeysList lvl colName args
  | .col _ _ _ | .lit _ | .countStar | .exists _ | .sub _ => []

private def ppCollectJsonKeysList (lvl : Nat) (colName : String) : List Expr → List String
  | [] => []
  | e :: rest => ppCollectJsonKeys lvl colName e ++ ppCollectJsonKeysList lvl colName rest

private def ppCollectJsonKeysArms (lvl : Nat) (colName : String) :
    List (Expr × Expr) → List String
  | [] => []
  | (c, t) :: rest =>
    ppCollectJsonKeys lvl colName c ++ ppCollectJsonKeys lvl colName t ++
      ppCollectJsonKeysArms lvl colName rest
end

private def ppCollectJsonKeysItems (lvl : Nat) (colName : String) :
    List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest => ppCollectJsonKeys lvl colName e ++ ppCollectJsonKeysItems lvl colName rest

private def ppCollectJsonKeysGrp (lvl : Nat) (colName : String) :
    Option (List Expr) → List String
  | none => []
  | some ks => ppCollectJsonKeysList lvl colName ks

mutual
/-- Verify that every reference to `(lvl, 0, colName)` in `e` occurs solely as the object
argument of a recognized JSON extraction with a literal string key satisfying `allowed`,
and that nested subqueries do not reference `(lvl, 0, colName)` at all. -/
private def ppOnlyJsonExtract (lvl : Nat) (colName : String) (allowed : String → Bool) :
    Expr → Bool
  | .col l p c => !(l == lvl && p == 0 && c == colName)
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    ppOnlyJsonExtract lvl colName allowed a && ppOnlyJsonExtract lvl colName allowed b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    ppOnlyJsonExtract lvl colName allowed a
  | .caseWhen arms o =>
    ppOnlyJsonExtractArms lvl colName allowed arms && ppOnlyJsonExtract lvl colName allowed o
  | .fn extFn args =>
    match isJsonExtractFn extFn, args with
    | true, [.col l p c, .lit (.string k)] =>
      if l == lvl && p == 0 && c == colName then allowed k
      else !(l == lvl && p == 0 && c == colName)
    | _, _ => ppOnlyJsonExtractList lvl colName allowed args
  | .array args => ppOnlyJsonExtractList lvl colName allowed args
  | .exists q | .sub q =>
    q.allCols none (fun l p c => !(l == lvl && p == 0 && c == colName)) 0

private def ppOnlyJsonExtractList (lvl : Nat) (colName : String) (allowed : String → Bool) :
    List Expr → Bool
  | [] => true
  | e :: rest => ppOnlyJsonExtract lvl colName allowed e && ppOnlyJsonExtractList lvl colName allowed rest

private def ppOnlyJsonExtractArms (lvl : Nat) (colName : String) (allowed : String → Bool) :
    List (Expr × Expr) → Bool
  | [] => true
  | (c, t) :: rest =>
    ppOnlyJsonExtract lvl colName allowed c && ppOnlyJsonExtract lvl colName allowed t &&
      ppOnlyJsonExtractArms lvl colName allowed rest
end

private def ppOnlyJsonExtractItems (lvl : Nat) (colName : String) (allowed : String → Bool) :
    List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => ppOnlyJsonExtract lvl colName allowed e && ppOnlyJsonExtractItems lvl colName allowed rest

private def ppOnlyJsonExtractGrp (lvl : Nat) (colName : String) (allowed : String → Bool) :
    Option (List Expr) → Bool
  | none => true
  | some ks => ppOnlyJsonExtractList lvl colName allowed ks

/-- Prune unused JSON builder keys from a single inner projection item `(e, colName)`. -/
private def ppPruneOneJsonItem (lvl : Nat) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (it : Expr × String) : Expr × String :=
  match it with
  | (.fn buildFn args, colName) =>
    if isJsonBuilderFn buildFn then
      match ppParseJsonPairs args with
      | some pairs =>
        if decide (pairs.map Prod.fst).Nodup then
          let usedKeys :=
            ppCollectJsonKeysItems lvl colName items ++
            ppCollectJsonKeysList lvl colName filter ++
            ppCollectJsonKeysGrp lvl colName grp
          let allowKey (k : String) : Bool := usedKeys.contains k
          let pruned := pairs.filter fun p => allowKey p.1
          if pruned.length < pairs.length &&
              ppOnlyJsonExtractItems lvl colName allowKey items &&
              ppOnlyJsonExtractList lvl colName allowKey filter &&
              ppOnlyJsonExtractGrp lvl colName allowKey grp then
            (.fn buildFn (ppFlattenJsonPairs pruned), colName)
          else it
        else it
      | none => it
    else it
  | _ => it

/-- Local `proj.nested-field-prune` step on a single `Select`. -/
def pruneNestedFieldsOnSelect (lvl : Nat) : Select → Select
  | q@(.mk d items [.item (.derived (.mk false iitems ifroms ifilt igrp [] 0 none))]
      filter grp ord off lim) =>
    if decide (iitems.map Prod.snd).Nodup then
      let iitems' := iitems.map (ppPruneOneJsonItem lvl items filter grp)
      .mk d items [.item (.derived (.mk false iitems' ifroms ifilt igrp [] 0 none))]
        filter grp ord off lim
    else q
  | q => q

/-- **`pruneNestedFields`** (`proj.nested-field-prune`): bottom-up pruning of unused
key-value pairs from JSON/struct/map builder expressions projected by derived tables. -/
def pruneNestedFields (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) pruneNestedFieldsOnSelect 0

theorem pruneNestedFieldsOnSelect_outputNames (lvl : Nat) (q : Select) :
    (pruneNestedFieldsOnSelect lvl q).outputNames = q.outputNames := by
  unfold pruneNestedFieldsOnSelect
  split
  · split <;> rfl
  · rfl

theorem pruneNestedFields_outputNames (q : Query) :
    (pruneNestedFields q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ pruneNestedFieldsOnSelect_outputNames 0 q

section PruneNestedSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem pp_parseJsonPairs_eval (db : Tables α) (S : Stack α) (g : List (Level α)) :
    ∀ (args : List Expr) (pairs : List (String × Expr)),
      ppParseJsonPairs args = some pairs →
      evalValues db S g args =
        flattenJsonValPairs (pairs.map fun p => (p.1, evalExpr db S g p.2))
  | [], pairs, h => by
    simp only [ppParseJsonPairs, Option.some.injEq] at h; subst h; rfl
  | .lit (.string k) :: v :: rest, pairs, h => by
    simp only [ppParseJsonPairs] at h
    cases hr : ppParseJsonPairs rest with
    | none => rw [hr] at h; cases h
    | some ps =>
      rw [hr] at h
      simp only [Option.map, Option.some.injEq] at h
      subst h
      simp only [evalValues, evalExpr, List.map_cons, flattenJsonValPairs]
      exact congrArg (Scalar.ofLit (.string k) :: evalExpr db S g v :: ·)
        (pp_parseJsonPairs_eval db S g rest ps hr)
  | .lit (.bool _) :: _, _, h | .lit (.int _) :: _, _, h | .lit (.float _) :: _, _, h
  | .lit .null :: _, _, h | .col _ _ _ :: _, _, h | .cmp _ _ _ :: _, _, h
  | .arith _ _ _ :: _, _, h | .and _ _ :: _, _, h | .or _ _ :: _, _, h
  | .not _ :: _, _, h | .isNull _ :: _, _, h | .isNotNull _ :: _, _, h
  | .caseWhen _ _ :: _, _, h | .size _ :: _, _, h | .abs _ :: _, _, h
  | .strPred _ _ _ :: _, _, h | .fn _ _ :: _, _, h | .countStar :: _, _, h
  | .agg _ _ :: _, _, h | .exists _ :: _, _, h | .sub _ :: _, _, h
  | .array _ :: _, _, h | [.lit (.string _)], _, h => by cases h

private theorem pp_flattenJsonPairs_eval (db : Tables α) (S : Stack α) (g : List (Level α)) :
    ∀ (pairs : List (String × Expr)),
      evalValues db S g (ppFlattenJsonPairs pairs) =
        flattenJsonValPairs (pairs.map fun p => (p.1, evalExpr db S g p.2))
  | [] => rfl
  | (k, v) :: rest => by
    simp only [ppFlattenJsonPairs, evalValues, evalExpr, List.map_cons, flattenJsonValPairs]
    exact congrArg (Scalar.ofLit (.string k) :: evalExpr db S g v :: ·)
      (pp_flattenJsonPairs_eval db S g rest)

private def PpJsonRowRel (colName : String) (allowed : String → Bool) (r₁ r₂ : Row α) : Prop :=
  (∀ c, c ≠ colName → r₂ c = r₁ c) ∧
  ∀ extFn k, isJsonExtractFn extFn = true → allowed k = true →
    Scalar.evalFn extFn [r₂ colName, Scalar.ofLit (.string k)] =
    Scalar.evalFn extFn [r₁ colName, Scalar.ofLit (.string k)]

private def PpJsonStackRel (lvl : Nat) (colName : String) (allowed : String → Bool)
    (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    ∃ r₁ r₂, lv₁ = [r₁] ∧ lv₂ = [r₂] ∧ PpJsonRowRel colName allowed r₁ r₂

private theorem pp_jsonStack_to_posPrune (lvl : Nat) (colName : String) (allowed : String → Bool)
    (S₁ S₂ : Stack α) (h : PpJsonStackRel lvl colName allowed S₁ S₂) :
    PpPosPruneRel lvl 0 (fun c => c != colName) S₁.length S₁ S₂ := by
  obtain ⟨hlen, _, hoth, hlv⟩ := h
  refine ⟨rfl, hlen, hoth, fun lv₁ lv₂ h1 h2 => ?_⟩
  obtain ⟨r₁, r₂, rfl, rfl, hrow⟩ := hlv lv₁ lv₂ h1 h2
  refine ⟨rfl, fun p hp => ?_, fun a b ha hb c hc => ?_⟩
  · cases p with
    | zero => exact absurd rfl hp
    | succ _ => rfl
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha; subst hb
    simp only [bne_iff_ne, ne_eq] at hc
    exact hrow.1 c hc

private theorem pp_jsonNoCol_spec (db : Tables α) (lvl : Nat) (colName : String) :
    MapColsSpec db none (fun l p c => !(l == lvl && p == 0 && c == colName))
      Expr.col (fun _ S₁ S₂ =>
        S₁.length = S₂.length ∧ lvl < S₁.length ∧
        (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
        ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
          ∃ r₁ r₂, lv₁ = [r₁] ∧ lv₂ = [r₂] ∧ ∀ c, c ≠ colName → r₂ c = r₁ c) where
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
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    by_cases hl : l = lvl
    · subst hl
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨r₁, r₂, rfl, rfl, hrc⟩ := hlv lv₁ lv₂ h1 h2
          cases p with
          | zero =>
            simp only [beq_self_eq_true, Bool.and_self, Bool.true_and, Bool.not_eq_true',
              beq_eq_false_iff_ne] at hpred
            simp only [evalExpr, lookupCol, h1, h2, List.getElem?_cons_zero]
            exact hrc c hpred
          | succ _ =>
            simp only [evalExpr, lookupCol, h1, h2, List.getElem?_cons_succ, List.getElem?_nil]
    · simp only [evalExpr, lookupCol, hoth l hl]

mutual
private theorem pp_evalExpr_jsonPrune (db : Tables α) (lvl : Nat) (colName : String)
    (allowed : String → Bool)
    {S₁ S₂ : Stack α} {g₁ g₂ : List (Level α)}
    (hS : PpJsonStackRel lvl colName allowed S₁ S₂)
    (hgrp : Forall2 (fun l1 l2 => PpJsonStackRel lvl colName allowed
      (S₁.dropLast ++ [l1]) (S₂.dropLast ++ [l2])) g₁ g₂) :
    ∀ e : Expr, ppOnlyJsonExtract lvl colName allowed e = true →
      evalExpr db S₂ g₂ e = evalExpr db S₁ g₁ e
  | .col l p c, h => by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := hS
    simp only [ppOnlyJsonExtract, Bool.not_eq_true'] at h
    by_cases hl : l = lvl
    · subst hl
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨r₁, r₂, rfl, rfl, hrow⟩ := hlv lv₁ lv₂ h1 h2
          cases p with
          | zero =>
            simp only [beq_self_eq_true, Bool.and_self, Bool.true_and, beq_eq_false_iff_ne] at h
            simp only [evalExpr, lookupCol, h1, h2, List.getElem?_cons_zero]
            exact hrow.1 c h
          | succ _ =>
            simp only [evalExpr, lookupCol, h1, h2, List.getElem?_cons_succ, List.getElem?_nil]
    · simp only [evalExpr, lookupCol, hoth l hl]
  | .lit _, _ => rfl
  | .countStar, _ => by simp only [evalExpr, Forall2.length hgrp]
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [ppOnlyJsonExtract, Bool.and_eq_true] at h
    simp only [evalExpr,
      pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp a h.1,
      pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [ppOnlyJsonExtract] at h
    simp only [evalExpr, pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp a h]
  | .caseWhen arms o, h => by
    simp only [ppOnlyJsonExtract, Bool.and_eq_true] at h
    simp only [evalExpr,
      pp_evalArms_jsonPrune db lvl colName allowed hS hgrp arms h.1,
      pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp o h.2]
  | .array args, h => by
    simp only [ppOnlyJsonExtract] at h
    simp only [evalExpr, pp_evalValues_jsonPrune db lvl colName allowed hS hgrp args h]
  | .agg fn a, h => by
    simp only [ppOnlyJsonExtract] at h
    simp only [evalExpr]
    congr 1
    exact (Forall2.map_eq
      (R := fun l1 l2 => PpJsonStackRel lvl colName allowed (S₁.dropLast ++ [l1]) (S₂.dropLast ++ [l2]))
      (fun l1 l2 hl => (pp_evalExpr_jsonPrune db lvl colName allowed hl .nil a h).symm) hgrp).symm
  | .exists q, h => by
    simp only [ppOnlyJsonExtract] at h
    have hspec := pp_jsonNoCol_spec db lvl colName
    obtain ⟨hlen, hlt, hoth, hlv⟩ := hS
    have hR : S₁.length = S₂.length ∧ lvl < S₁.length ∧
        (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
        ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
          ∃ r₁ r₂, lv₁ = [r₁] ∧ lv₂ = [r₂] ∧ ∀ c, c ≠ colName → r₂ c = r₁ c :=
      ⟨hlen, hlt, hoth, fun lv₁ lv₂ h1 h2 => by
        obtain ⟨r₁, r₂, rfl, rfl, hrow⟩ := hlv lv₁ lv₂ h1 h2
        exact ⟨r₁, r₂, rfl, rfl, hrow.1⟩⟩
    have hq := evalSelect_mapCols hspec hR q h
    rw [Select.mapCols_id] at hq
    simp [evalExpr, hq]
  | .sub q, h => by
    simp only [ppOnlyJsonExtract] at h
    have hspec := pp_jsonNoCol_spec db lvl colName
    obtain ⟨hlen, hlt, hoth, hlv⟩ := hS
    have hR : S₁.length = S₂.length ∧ lvl < S₁.length ∧
        (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
        ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
          ∃ r₁ r₂, lv₁ = [r₁] ∧ lv₂ = [r₂] ∧ ∀ c, c ≠ colName → r₂ c = r₁ c :=
      ⟨hlen, hlt, hoth, fun lv₁ lv₂ h1 h2 => by
        obtain ⟨r₁, r₂, rfl, rfl, hrow⟩ := hlv lv₁ lv₂ h1 h2
        exact ⟨r₁, r₂, rfl, rfl, hrow.1⟩⟩
    have hq := evalSelect_mapCols hspec hR q h
    rw [Select.mapCols_id] at hq
    simp [evalExpr, hq]
  | .fn extFn args, h => by
    simp only [ppOnlyJsonExtract] at h
    split at h
    · rename_i l p c k hext
      by_cases hmatch : (l == lvl && p == 0 && c == colName) = true
      · rw [if_pos hmatch] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
        obtain ⟨hlen, hlt, _, hlv⟩ := hS
        cases h1 : S₁[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
        | some lv₁ =>
          cases h2 : S₂[l]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
          | some lv₂ =>
            obtain ⟨r₁, r₂, rfl, rfl, hrow⟩ := hlv lv₁ lv₂ h1 h2
            simp only [evalExpr, evalValues, lookupCol, h1, h2, List.getElem?_cons_zero]
            exact hrow.2 extFn k hext h
      · rw [if_neg hmatch] at h
        have hcol : ppOnlyJsonExtract lvl colName allowed (.col l p c) = true := h
        have heq := pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp (.col l p c) hcol
        simp only [evalExpr] at heq
        simp only [evalExpr, evalValues, heq]
    · rename_i args' _ _ _
      simp only [evalExpr, pp_evalValues_jsonPrune db lvl colName allowed hS hgrp args' h]

private theorem pp_evalValues_jsonPrune (db : Tables α) (lvl : Nat) (colName : String)
    (allowed : String → Bool)
    {S₁ S₂ : Stack α} {g₁ g₂ : List (Level α)}
    (hS : PpJsonStackRel lvl colName allowed S₁ S₂)
    (hgrp : Forall2 (fun l1 l2 => PpJsonStackRel lvl colName allowed
      (S₁.dropLast ++ [l1]) (S₂.dropLast ++ [l2])) g₁ g₂) :
    ∀ es : List Expr, ppOnlyJsonExtractList lvl colName allowed es = true →
      evalValues db S₂ g₂ es = evalValues db S₁ g₁ es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [ppOnlyJsonExtractList, Bool.and_eq_true] at h
    simp only [evalValues,
      pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp e h.1,
      pp_evalValues_jsonPrune db lvl colName allowed hS hgrp rest h.2]

private theorem pp_evalArms_jsonPrune (db : Tables α) (lvl : Nat) (colName : String)
    (allowed : String → Bool)
    {S₁ S₂ : Stack α} {g₁ g₂ : List (Level α)}
    (hS : PpJsonStackRel lvl colName allowed S₁ S₂)
    (hgrp : Forall2 (fun l1 l2 => PpJsonStackRel lvl colName allowed
      (S₁.dropLast ++ [l1]) (S₂.dropLast ++ [l2])) g₁ g₂) :
    ∀ arms : List (Expr × Expr), ppOnlyJsonExtractArms lvl colName allowed arms = true →
      evalArms db S₂ g₂ arms = evalArms db S₁ g₁ arms
  | [], _ => rfl
  | (c, t) :: rest, h => by
    simp only [ppOnlyJsonExtractArms, Bool.and_eq_true] at h
    simp only [evalArms,
      pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp c h.1.1,
      pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp t h.1.2,
      pp_evalArms_jsonPrune db lvl colName allowed hS hgrp rest h.2]
end

private theorem pp_evalItems_jsonPrune (db : Tables α) (lvl : Nat) (colName : String)
    (allowed : String → Bool)
    {S₁ S₂ : Stack α} {g₁ g₂ : List (Level α)}
    (hS : PpJsonStackRel lvl colName allowed S₁ S₂)
    (hgrp : Forall2 (fun l1 l2 => PpJsonStackRel lvl colName allowed
      (S₁.dropLast ++ [l1]) (S₂.dropLast ++ [l2])) g₁ g₂) :
    ∀ items : List (Expr × String), ppOnlyJsonExtractItems lvl colName allowed items = true →
      evalItems db S₂ g₂ items = evalItems db S₁ g₁ items
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [ppOnlyJsonExtractItems, Bool.and_eq_true] at h
    simp only [evalItems,
      pp_evalExpr_jsonPrune db lvl colName allowed hS hgrp e h.1,
      pp_evalItems_jsonPrune db lvl colName allowed hS hgrp rest h.2]

private theorem pp_pruneOneJsonItem_sound_step (hjson : JsonExtractLaws α) (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String))
    (ifroms : List From) (ifilt : List Expr) (igrp : Option (List Expr))
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (pre suf : List (Expr × String)) (it : Expr × String)
    (hnd : ((pre ++ it :: suf).map Prod.snd).Nodup) :
    evalSelect db S (.mk d items
      [.item (.derived (.mk false (pre ++ ppPruneOneJsonItem S.length items filter grp it :: suf)
        ifroms ifilt igrp [] 0 none))] filter grp ord off lim) =
    evalSelect db S (.mk d items
      [.item (.derived (.mk false (pre ++ it :: suf) ifroms ifilt igrp [] 0 none))]
      filter grp ord off lim) := by
  unfold ppPruneOneJsonItem
  split
  · rename_i buildFn args colName
    split
    · rename_i hbuild
      split
      · rename_i pairs hparse
        split
        · rename_i hndP
          simp only [decide_eq_true_eq] at hndP
          dsimp only
          let usedKeys :=
            ppCollectJsonKeysItems S.length colName items ++
            ppCollectJsonKeysList S.length colName filter ++
            ppCollectJsonKeysGrp S.length colName grp
          let allowKey (k : String) : Bool := usedKeys.contains k
          let pruned := pairs.filter fun p => allowKey p.1
          by_cases hcond : (pruned.length < pairs.length &&
              ppOnlyJsonExtractItems S.length colName allowKey items &&
              ppOnlyJsonExtractList S.length colName allowKey filter &&
              ppOnlyJsonExtractGrp S.length colName allowKey grp) = true
          · rw [if_pos hcond]
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨⟨_, hItems⟩, hFilter⟩, hGrp⟩ := hcond
            let iitems₁ := pre ++ (.fn buildFn args, colName) :: suf
            let iitems₂ := pre ++ (.fn buildFn (ppFlattenJsonPairs pruned), colName) :: suf
            let kept_in := (evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt
            let groups_in : List (Level α × List (Level α)) := match igrp with
              | none => kept_in.map fun lv => (lv, [lv])
              | some [] => [(kept_in.headD [], kept_in)]
              | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept_in).map fun g => (g.headD [], g)
            have hfroms_eq : ∀ its : List (Expr × String),
                evalFroms db S [.item (.derived (.mk false its ifroms ifilt igrp [] 0 none))] [[]] =
                groups_in.map fun p => [lookupCell (evalItems db (S ++ [p.1]) p.2 its)] := by
              intro its
              cases igrp with
              | none => simp [evalFroms, evalItem, evalSelect, orderRows_nil, window, groups_in, kept_in, List.map_map, Function.comp_def]
              | some ks =>
                cases ks with
                | nil => simp [evalFroms, evalItem, evalSelect, orderRows_nil, window, groups_in, kept_in, List.map_map, Function.comp_def]
                | cons _ _ => simp [evalFroms, evalItem, evalSelect, orderRows_nil, window, groups_in, kept_in, List.map_map, Function.comp_def]
            let mk1 : Level α × List (Level α) → Level α := fun p => [lookupCell (evalItems db (S ++ [p.1]) p.2 iitems₁)]
            let mk2 : Level α × List (Level α) → Level α := fun p => [lookupCell (evalItems db (S ++ [p.1]) p.2 iitems₂)]
            have hrel : ∀ p : Level α × List (Level α),
                PpJsonStackRel S.length colName allowKey (S ++ [mk1 p]) (S ++ [mk2 p]) := by
              intro p
              refine ⟨by simp, by simp, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
              · by_cases hlt : l < S.length
                · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
                · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
              · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at h1 h2
                subst h1; subst h2
                refine ⟨_, _, rfl, rfl, ?_, ?_⟩
                · intro c hc
                  have hlookup : ∀ (xs : List (Expr × String)) (a b : Expr),
                      lookupCell (evalItems db (S ++ [p.1]) p.2 (xs ++ (a, colName) :: suf)) c =
                      lookupCell (evalItems db (S ++ [p.1]) p.2 (xs ++ (b, colName) :: suf)) c := by
                    intro xs a b
                    induction xs with
                    | nil =>
                      simp only [List.nil_append, evalItems, lookupCell, List.find?_cons,
                        beq_eq_false_iff_ne.mpr hc.symm]
                    | cons x xs ih =>
                      rcases x with ⟨ex, nx⟩
                      simp only [List.cons_append, evalItems, lookupCell, List.find?_cons]
                      cases (nx == c) with
                      | true => rfl
                      | false => exact ih
                  exact hlookup pre _ _
                · intro extFn k hext hallow
                  have hpre_ne : ∀ x ∈ pre, x.2 ≠ colName := by
                    have haux : ∀ (xs : List (Expr × String)),
                        ((xs ++ (.fn buildFn args, colName) :: suf).map Prod.snd).Nodup →
                        ∀ x ∈ xs, x.2 ≠ colName := by
                      intro xs hnd' x hx heq
                      induction xs with
                      | nil => cases hx
                      | cons y ys ihy =>
                        simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd'
                        rcases List.mem_cons.mp hx with rfl | hys
                        · exact hnd'.1 (List.mem_map.mpr
                            ⟨(.fn buildFn args, colName), List.mem_append_right _ List.mem_cons_self, heq.symm⟩)
                        · exact ihy hnd'.2 hys
                    exact haux pre hnd
                  have hlk : ∀ (e : Expr),
                      lookupCell (evalItems db (S ++ [p.1]) p.2 (pre ++ (e, colName) :: suf)) colName =
                      evalExpr db (S ++ [p.1]) p.2 e := by
                    intro e
                    have hgo : ∀ (xs : List (Expr × String)), (∀ x ∈ xs, x.2 ≠ colName) →
                        lookupCell (evalItems db (S ++ [p.1]) p.2 (xs ++ (e, colName) :: suf)) colName =
                        evalExpr db (S ++ [p.1]) p.2 e := by
                      intro xs hxs
                      induction xs with
                      | nil => simp [evalItems, lookupCell]
                      | cons x rest ih =>
                        rcases x with ⟨ex, nx⟩
                        have hne : nx ≠ colName := hxs (ex, nx) (List.mem_cons_self ..)
                        simp only [List.cons_append, evalItems, lookupCell, List.find?_cons,
                          beq_eq_false_iff_ne.mpr hne]
                        exact ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
                    exact hgo pre hpre_ne
                  rw [hlk _, hlk _]
                  simp only [evalExpr]
                  rw [pp_parseJsonPairs_eval db (S ++ [p.1]) p.2 args pairs hparse,
                    pp_flattenJsonPairs_eval db (S ++ [p.1]) p.2 pruned]
                  let valPairs := pairs.map fun q => (q.1, evalExpr db (S ++ [p.1]) p.2 q.2)
                  let valPruned := pruned.map fun q => (q.1, evalExpr db (S ++ [p.1]) p.2 q.2)
                  have hndV : (valPairs.map Prod.fst).Nodup := by
                    simpa [valPairs, List.map_map, Function.comp_def] using hndP
                  have hsubV : ∀ x ∈ valPruned, x ∈ valPairs := by
                    intro x hx
                    simp only [valPruned, List.mem_map, pruned, List.mem_filter] at hx
                    obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hx
                    exact List.mem_map.mpr ⟨q, hq, rfl⟩
                  have hndP' : (valPruned.map Prod.fst).Nodup := by
                    have hfil : valPruned = valPairs.filter (fun x => allowKey x.1) := by
                      simp [valPruned, valPairs, pruned, List.filter_map, Function.comp_def]
                    rw [hfil]
                    have hmap : (valPairs.filter (fun x => allowKey x.1)).map Prod.fst =
                        (valPairs.map Prod.fst).filter allowKey := by
                      induction valPairs with
                      | nil => rfl
                      | cons a as ih =>
                        simp only [List.filter_cons, List.map_cons]
                        split <;> simp [ih]
                    rw [hmap]
                    exact hndV.filter allowKey
                  have hkeepV : ∀ v, (k, v) ∈ valPairs → (k, v) ∈ valPruned := by
                    intro v hv
                    simp only [valPairs, List.mem_map] at hv
                    obtain ⟨q, hq, hqeq⟩ := hv
                    have hqk : q.1 = k := congrArg Prod.fst hqeq
                    refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, hqk ▸ hallow⟩, hqeq⟩
                  exact hjson.extract_prune buildFn extFn hbuild hext valPairs valPruned k
                    hndV hsubV hndP' hkeepV
            have hfilt_eq : ∀ p : Level α × List (Level α),
                holdsAll db (S ++ [mk2 p]) filter = holdsAll db (S ++ [mk1 p]) filter := by
              intro p
              rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
              exact congrArg (·.all isTrue)
                (pp_evalValues_jsonPrune db S.length colName allowKey (hrel p) .nil filter hFilter)
            have hitems_eq : ∀ (hd : Level α × List (Level α)) (g : List (Level α × List (Level α))),
                evalItems db (S ++ [mk2 hd]) (g.map mk2) items =
                evalItems db (S ++ [mk1 hd]) (g.map mk1) items := by
              intro hd g
              have hfg : Forall2 (fun l1 l2 => PpJsonStackRel S.length colName allowKey
                  ((S ++ [mk1 hd]).dropLast ++ [l1]) ((S ++ [mk2 hd]).dropLast ++ [l2]))
                  (g.map mk1) (g.map mk2) := by
                rw [pp_dropLast_append_singleton, pp_dropLast_append_singleton]
                induction g with
                | nil => exact .nil
                | cons p ps ih => exact .cons (hrel p) ih
              exact pp_evalItems_jsonPrune db S.length colName allowKey (hrel hd) hfg items hItems
            let kept_p := groups_in.filter fun p => holdsAll db (S ++ [mk1 p]) filter
            have hkept1 : (evalFroms db S [.item (.derived (.mk false iitems₁ ifroms ifilt igrp [] 0 none))] [[]]).filter
                (fun lv => holdsAll db (S ++ [lv]) filter) = kept_p.map mk1 := by
              rw [hfroms_eq iitems₁, List.filter_map]; rfl
            have hkept2 : (evalFroms db S [.item (.derived (.mk false iitems₂ ifroms ifilt igrp [] 0 none))] [[]]).filter
                (fun lv => holdsAll db (S ++ [lv]) filter) = kept_p.map mk2 := by
              rw [hfroms_eq iitems₂, List.filter_map]
              congr 1; apply List.filter_congr; intro p _; exact hfilt_eq p
            cases grp with
            | none =>
              simp only [evalSelect]
              have hout_eq :
                  (((evalFroms db S [.item (.derived (.mk false iitems₂ ifroms ifilt igrp [] 0 none))] [[]]).filter
                      fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])).map
                    (fun p => evalItems db (S ++ [p.1]) p.2 items) =
                  (((evalFroms db S [.item (.derived (.mk false iitems₁ ifroms ifilt igrp [] 0 none))] [[]]).filter
                      fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])).map
                    (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
                rw [hkept2, hkept1]
                simp only [List.map_map, Function.comp_def]
                apply List.map_congr_left; intro p _
                exact hitems_eq p [p]
              congr 1; congr 1
              cases d with
              | false => exact hout_eq
              | true => exact congrArg (uniqueBy id) hout_eq
            | some ks =>
              cases ks with
              | nil =>
                simp only [evalSelect]
                have hout_eq :
                    evalItems db (S ++ [((evalFroms db S [.item (.derived (.mk false iitems₂ ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter).headD []])
                      ((evalFroms db S [.item (.derived (.mk false iitems₂ ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter) items =
                    evalItems db (S ++ [((evalFroms db S [.item (.derived (.mk false iitems₁ ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter).headD []])
                      ((evalFroms db S [.item (.derived (.mk false iitems₁ ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter) items := by
                  rw [hkept2, hkept1]
                  cases kept_p with
                  | nil => rfl
                  | cons p ps =>
                    simp only [List.map_cons, List.headD_cons]
                    exact hitems_eq p (p :: ps)
                exact congrArg (fun x => window off lim (orderRows ord (if d = true then uniqueBy id [x] else [x]))) hout_eq
              | cons k ks' =>
                simp only [evalSelect]
                have hkeys_eq : ∀ p : Level α × List (Level α),
                    evalKeys db (S ++ [mk2 p]) (k :: ks') = evalKeys db (S ++ [mk1 p]) (k :: ks') := by
                  intro p
                  rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                  exact pp_evalValues_jsonPrune db S.length colName allowKey (hrel p) .nil (k :: ks') hGrp
                have hgb1 : groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) (kept_p.map mk1) =
                    (groupBy (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) kept_p).map (List.map mk1) :=
                  groupBy_map _ mk1 kept_p
                have hgb2 : groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) (kept_p.map mk2) =
                    (groupBy (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) kept_p).map (List.map mk2) := by
                  rw [groupBy_map]
                  congr 1; exact groupBy_congr_fun _ _ kept_p fun p _ => hkeys_eq p
                have hne := groupBy_nonempty (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) kept_p
                have hout_eq :
                    ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                      ((evalFroms db S [.item (.derived (.mk false iitems₂ ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter)).map fun g => (g.headD [], g)).map
                      (fun p => evalItems db (S ++ [p.1]) p.2 items) =
                    ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                      ((evalFroms db S [.item (.derived (.mk false iitems₁ ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter)).map fun g => (g.headD [], g)).map
                      (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
                  rw [hkept2, hkept1, hgb2, hgb1]
                  simp only [List.map_map, Function.comp_def]
                  apply List.map_congr_left; intro g hg
                  have hgne := hne g hg
                  cases g with
                  | nil => exact absurd rfl hgne
                  | cons hd tl =>
                    simp only [List.map_cons, List.headD_cons]
                    exact hitems_eq hd (hd :: tl)
                congr 1; congr 1
                cases d with
                | false => exact hout_eq
                | true => exact congrArg (uniqueBy id) hout_eq
          · rw [if_neg hcond]
        · rfl
      · rfl
    · rfl
  · rfl

private theorem pp_pruneOneJsonItem_snd (lvl : Nat) (items : List (Expr × String))
    (filter : List Expr) (grp : Option (List Expr)) (it : Expr × String) :
    (ppPruneOneJsonItem lvl items filter grp it).2 = it.2 := by
  unfold ppPruneOneJsonItem
  split
  · split
    · split
      · split
        · dsimp only; split <;> rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem pruneNestedFieldsOnSelect_sound (hjson : JsonExtractLaws α)
    (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (pruneNestedFieldsOnSelect S.length q) = evalSelect db S q := by
  unfold pruneNestedFieldsOnSelect
  split
  · rename_i d items iitems ifroms ifilt igrp filter grp ord off lim
    split
    · rename_i hnd
      simp only [decide_eq_true_eq] at hnd
      have haux : ∀ (pre suf : List (Expr × String)),
          ((pre ++ suf).map Prod.snd).Nodup →
          evalSelect db S (.mk d items
            [.item (.derived (.mk false (pre ++ suf.map (ppPruneOneJsonItem S.length items filter grp))
              ifroms ifilt igrp [] 0 none))] filter grp ord off lim) =
          evalSelect db S (.mk d items
            [.item (.derived (.mk false (pre ++ suf) ifroms ifilt igrp [] 0 none))]
            filter grp ord off lim) := by
        intro pre suf
        induction suf generalizing pre with
        | nil => intro _; simp
        | cons it rest ih =>
          intro hnd'
          simp only [List.map_cons]
          have hnd_next : (((pre ++ [ppPruneOneJsonItem S.length items filter grp it]) ++ rest).map Prod.snd).Nodup := by
            have hnames : ((pre ++ [ppPruneOneJsonItem S.length items filter grp it]) ++ rest).map Prod.snd =
                (pre ++ it :: rest).map Prod.snd := by
              simp [List.map_append, pp_pruneOneJsonItem_snd]
            rw [hnames]; exact hnd'
          have h1 := ih (pre ++ [ppPruneOneJsonItem S.length items filter grp it]) hnd_next
          simp only [List.append_assoc, List.cons_append, List.nil_append] at h1
          have h2 := pp_pruneOneJsonItem_sound_step hjson db S d items ifroms ifilt igrp
            filter grp ord off lim pre rest it hnd'
          exact h1.trans h2
      simpa using haux [] iitems hnd
    · rfl
  · rfl

/-- **Soundness of `pruneNestedFields` (`proj.nested-field-prune`) under `JsonExtractLaws`.** -/
theorem pruneNestedFields_sound (hjson : JsonExtractLaws α) (db : Tables α) (q : Query) :
    evalQuery db (pruneNestedFields q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (pruneNestedFieldsOnSelect_sound hjson db) [] q

end PruneNestedSound

end CypherLean.Sql
