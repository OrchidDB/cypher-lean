import CypherLean.Optimize.OptionalElim
import CypherLean.Optimize.RecTrailReduce
import CypherLean.Optimize.HistoryElide
import CypherLean.Proof.Output

/-!
# Concrete, Executable, Formally Verified Optimization Passes

Turns the three semantic optimization theorems into executable, certified passes
used by `Pipeline.lean` and `EndToEnd.lean`:

1. **Pass 1 — Graph IR Disjoint-Type Match History Elision (`elideDisjointHistory`)**:
   Built on `HistoryElide.lean`. Walks a `GraphIR.Plan` / `GraphIR.Node`, checks
   pairwise disjointness of relationship types along any history-bearing expansion
   chain via `disjointRelTypesBool`, verifies the history binding is never read
   downstream, and strips `history := some h` to `history := none`.
   - `elideDisjointHistory_sound`: exact `CypherLean.run` preservation on every graph.
   - `elideDisjointHistory_resultNames`: declared `RETURN` column names are preserved.

2. **Pass 2 — SQL Unused `LEFT JOIN` Elimination (`optionalElimSql`, `optionalElimForMapping`)**:
   Built on `OptionalElim.lean` (`evalSelect_drop_unused_leftJoin`,
   `cardAtMostOne_of_uniqueKeys`, `filter_length_le_one_of_uniqueKey`). Drops trailing
   unused single-table and two-table `LEFT JOIN`s whenever the `ON` clause binds unique
   keys from `uniqueKeys` and `items`, `filter`, and `groupBy` are scoped to the prefix.
   - `optionalElimSql_sound`: exact `evalQuery` preservation under `HasUniqueKeys`.
   - `optionalElimForMapping_sound`: `ValidDb`-only specialization using mapping PKs
     with zero extra database hypotheses.
   - `optionalElimChecked`: `ResultContract`-preserving wrapper via `checkOutput_sound`.

3. **Pass 3 — SQL Non-Chainable Recursive Trail Reduction (`recTrailReduceSql`)**:
   Built on `RecTrailReduce.lean` (`evalRecTrail_nonchainable_one`,
   `evalRecTrail_nonchainable_ge2`, `recTrailStep_nonchainable_ge2`). Reduces
   non-chainable `Item.recTrail` / `Item.magicRecTrail` nodes to non-recursive SQL:
   - `minDepth ≥ 2` (or empty `srcKey`) → empty derived table;
   - `minDepth = 1` → plain 1-hop `LATERAL` join;
   - `minDepth = 0` → non-recursive `LATERAL` `UNION ALL` of depth 0 and depth 1.
   - `recTrailReduceSql_sound`: exact `evalQuery` preservation under `HasNonChainable`
     (and unconditionally when `nc = []`, e.g., mismatched arity or empty `srcKey`).
   - `recTrailReduceChecked`: `ResultContract`-preserving wrapper via `checkOutput_sound`.
-/

set_option linter.unusedSectionVars false

private theorem optBind_some {β γ : Type} {x : Option β} {f : β → Option γ} {y : γ} :
    x.bind f = some y ↔ ∃ a, x = some a ∧ f a = some y := by
  cases x <;> simp

private theorem optMap_some {β γ : Type} {x : Option β} {f : β → γ} {y : γ} :
    x.map f = some y ↔ ∃ a, x = some a ∧ f a = y := by
  cases x <;> simp

/-! ============================================================================
    Pass 1: Executable Graph IR Disjoint-Type Match History Elision
    ============================================================================ -/

namespace CypherLean.Optimize

open CypherLean GraphIR

/-- Decidable syntactic check for disjoint relationship-type expressions. -/
def disjointRelTypesBool (l₁ l₂ : LabelExpr) : Bool :=
  match l₁, l₂ with
  | .anyOf ts₁, _ => ts₁.all fun t => !labelMatch l₂ t
  | _, .anyOf ts₂ => ts₂.all fun t => !labelMatch l₁ t
  | .allOf (t :: ts₁), _ => ts₁.any (· != t) || !labelMatch l₂ t
  | _, .allOf (t :: ts₂) => ts₂.any (· != t) || !labelMatch l₁ t
  | .not e₁, e₂ => e₁ == e₂
  | e₁, .not e₂ => e₁ == e₂
  | _, _ => false

theorem disjointRelTypesBool_sound {l₁ l₂ : LabelExpr}
    (h : disjointRelTypesBool l₁ l₂ = true) : DisjointRelTypes l₁ l₂ := by
  intro t ht1
  cases l₁ with
  | anyOf ts₁ =>
    simp only [disjointRelTypesBool, List.all_eq_true, Bool.not_eq_true'] at h
    simp only [labelMatch] at ht1
    exact h t (List.elem_iff.mp ht1)
  | any =>
    cases l₂ with
    | anyOf ts₂ =>
      simp only [disjointRelTypesBool, List.all_eq_true, Bool.not_eq_true'] at h
      simp only [labelMatch]
      cases hm : ts₂.contains t with
      | false => rfl
      | true =>
        have hfalse := h t (List.elem_iff.mp hm)
        rw [ht1] at hfalse
        cases hfalse
    | allOf ts₂ =>
      cases ts₂ with
      | nil => simp [disjointRelTypesBool] at h
      | cons t₂ rest₂ =>
        simp only [disjointRelTypesBool, labelMatch, Bool.not_true, Bool.or_false,
          List.any_eq_true, bne_iff_ne] at h
        obtain ⟨y, hy, hne⟩ := h
        simp only [labelMatch, List.all_cons, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases ht : t₂ = t
        · right
          subst ht
          rw [List.all_eq_false]
          exact ⟨y, hy, by simp [hne]⟩
        · left; exact ht
    | not e₂ =>
      simp only [disjointRelTypesBool, beq_iff_eq] at h
      subst h
      simp [labelMatch]
    | any => simp [disjointRelTypesBool] at h
  | allOf ts₁ =>
    cases ts₁ with
    | nil =>
      cases l₂ with
      | anyOf ts₂ =>
        simp only [disjointRelTypesBool, List.all_eq_true, Bool.not_eq_true'] at h
        simp only [labelMatch]
        cases hm : ts₂.contains t with
        | false => rfl
        | true =>
          have hfalse := h t (List.elem_iff.mp hm)
          rw [ht1] at hfalse
          cases hfalse
      | allOf ts₂ =>
        cases ts₂ with
        | nil => simp [disjointRelTypesBool] at h
        | cons t₂ rest₂ =>
          simp only [disjointRelTypesBool, labelMatch, List.all_nil, Bool.not_true,
            Bool.or_false, List.any_eq_true, bne_iff_ne] at h
          obtain ⟨y, hy, hne⟩ := h
          simp only [labelMatch, List.all_cons, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases ht : t₂ = t
          · right; subst ht; rw [List.all_eq_false]; exact ⟨y, hy, by simp [hne]⟩
          · left; exact ht
      | not e₂ =>
        simp only [disjointRelTypesBool, beq_iff_eq] at h
        subst h
        simp [labelMatch]
      | any => simp [disjointRelTypesBool] at h
    | cons t₁ rest₁ =>
      cases l₂ with
      | anyOf ts₂ =>
        simp only [disjointRelTypesBool, List.all_eq_true, Bool.not_eq_true'] at h
        simp only [labelMatch]
        cases hm : ts₂.contains t with
        | false => rfl
        | true =>
          have hfalse := h t (List.elem_iff.mp hm)
          rw [ht1] at hfalse
          cases hfalse
      | any | allOf _ | not _ =>
        simp only [disjointRelTypesBool, Bool.or_eq_true, List.any_eq_true, bne_iff_ne,
          Bool.not_eq_true'] at h
        simp only [labelMatch, List.all_cons, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht1
        obtain ⟨rfl, hrest⟩ := ht1
        rcases h with ⟨y, hy, hne⟩ | hfalse
        · exact absurd (hrest y hy) hne
        · exact hfalse
  | not e₁ =>
    cases l₂ with
    | anyOf ts₂ =>
      simp only [disjointRelTypesBool, List.all_eq_true, Bool.not_eq_true'] at h
      simp only [labelMatch]
      cases hm : ts₂.contains t with
      | false => rfl
      | true =>
        have hfalse := h t (List.elem_iff.mp hm)
        rw [ht1] at hfalse
        cases hfalse
    | allOf ts₂ =>
      cases ts₂ with
      | nil =>
        simp only [disjointRelTypesBool, beq_iff_eq] at h
        subst h
        simp [labelMatch] at ht1
      | cons t₂ rest₂ =>
        simp only [disjointRelTypesBool, Bool.or_eq_true, List.any_eq_true, bne_iff_ne,
          Bool.not_eq_true'] at h
        simp only [labelMatch, List.all_cons]
        by_cases ht : t₂ = t
        · subst ht
          rcases h with ⟨y, hy, hne⟩ | hfalse
          · rw [beq_self_eq_true, Bool.true_and, List.all_eq_false]
            exact ⟨y, hy, by simp [hne]⟩
          · rw [ht1] at hfalse; cases hfalse
        · have hbf : (t₂ == t) = false := beq_false_of_ne ht
          rw [hbf, Bool.false_and]
    | any =>
      simp only [disjointRelTypesBool, beq_iff_eq] at h
      subst h
      simp [labelMatch] at ht1
    | not e₂ =>
      simp only [disjointRelTypesBool, beq_iff_eq] at h
      subst h
      simp only [labelMatch, Bool.not_eq_true'] at ht1
      simp [labelMatch, ht1]

/-! ### Syntactic non-reference check for `GraphIR.Expr` -/

mutual
def exprNoRef (h : String) : GraphIR.Expr → Bool
  | .lit _ => true
  | .binding b => b != h
  | .property b _ _ => b != h
  | .binary _ a b => exprNoRef h a && exprNoRef h b
  | .stringPredicate _ a b => exprNoRef h a && exprNoRef h b
  | .not a | .isNull a | .isNotNull a => exprNoRef h a
  | .call _ args => exprsNoRef h args
  | .list items => exprsNoRef h items
  | .caseWhen arms d => armsNoRef h arms && optExprNoRef h d

def exprsNoRef (h : String) : List GraphIR.Expr → Bool
  | [] => true
  | e :: es => exprNoRef h e && exprsNoRef h es

def optExprNoRef (h : String) : Option GraphIR.Expr → Bool
  | none => true
  | some e => exprNoRef h e

def armsNoRef (h : String) : List (GraphIR.Expr × GraphIR.Expr) → Bool
  | [] => true
  | (c, v) :: rest => exprNoRef h c && exprNoRef h v && armsNoRef h rest
end

section GraphElide
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem denote_agreeExcept {h : String} :
    ∀ (e : GraphIR.Expr), exprNoRef h e = true →
      ∀ {f : Den α}, denote e = some f →
      ∀ {r₁ r₂ : BRow α}, AgreeExcept h r₁ r₂ → f r₁ = f r₂
  | .lit _, _, _, hd, _, _, _ => by
    simp only [denote, Option.some.injEq] at hd; subst hd; rfl
  | .binding b, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef, bne_iff_ne] at hnr
    simp only [denote, Option.some.injEq] at hd; subst hd
    exact hag b hnr
  | .property b name pol, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef, bne_iff_ne] at hnr
    cases pol with
    | nullOnMissing =>
      simp only [denote, Option.some.injEq] at hd; subst hd
      exact congrArg (fun v => readProp v name) (hag b hnr)
    | dropUnproductive | unbound | error | providerDefined => simp [denote] at hd
  | .binary op a b, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef, Bool.and_eq_true] at hnr
    simp only [denote, Bind.bind, optBind_some] at hd
    obtain ⟨fa, hfa, gb, hgb, hres⟩ := hd
    have ha := denote_agreeExcept a hnr.1 hfa hag
    have hb := denote_agreeExcept b hnr.2 hgb hag
    cases h1 : cmpOfBinary op <;> cases h2 : arithOfBinary op <;> cases op <;>
      simp [h1, h2] at hres <;> subst hres <;> simp [ha, hb]
  | .stringPredicate op a b, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef, Bool.and_eq_true] at hnr
    simp only [denote, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨fa, hfa, gb, hgb, rfl⟩ := hd
    dsimp only
    rw [denote_agreeExcept a hnr.1 hfa hag, denote_agreeExcept b hnr.2 hgb hag]
  | .not a, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef] at hnr
    simp only [denote, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨fa, hfa, rfl⟩ := hd
    dsimp only
    rw [denote_agreeExcept a hnr hfa hag]
  | .isNull a, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef] at hnr
    simp only [denote, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨fa, hfa, rfl⟩ := hd
    dsimp only
    rw [denote_agreeExcept a hnr hfa hag]
  | .isNotNull a, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef] at hnr
    simp only [denote, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨fa, hfa, rfl⟩ := hd
    dsimp only
    rw [denote_agreeExcept a hnr hfa hag]
  | .call name args, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef] at hnr
    simp only [denote, Bind.bind, optBind_some] at hd
    obtain ⟨fs, hfs, hres⟩ := hd
    have hall := denoteAll_agreeExcept args hnr hfs hag
    split at hres
    · simp only [Option.pure_def, Option.some.injEq] at hres; subst hres
      simp only [List.map_cons, List.cons.injEq] at hall
      dsimp only; rw [hall.1, hall.2.1]
    · simp only [Option.pure_def, Option.some.injEq] at hres; subst hres
      simp only [List.map_cons, List.cons.injEq] at hall
      exact hall.1
    · simp only [Option.pure_def, Option.some.injEq] at hres; subst hres
      simp only [List.map_cons, List.cons.injEq] at hall
      dsimp only; rw [hall.1]
    · simp only [Option.pure_def, Option.some.injEq] at hres; subst hres
      simp only [List.map_cons, List.cons.injEq] at hall
      dsimp only; rw [hall.1]
    · simp only [Option.pure_def, Option.some.injEq] at hres; subst hres
      simp only [List.map_cons, List.cons.injEq] at hall
      dsimp only; rw [hall.1, hall.2.1]
    · simp only [Option.pure_def, Option.some.injEq] at hres; subst hres
      have hcells := congrArg (List.map cellOf) hall
      simp only [List.map_map] at hcells
      dsimp only
      exact congrArg (fun v => ofCell (Scalar.evalFn _ v)) hcells
    · split at hres
      · simp only [Option.pure_def, Option.some.injEq] at hres; subst hres
        simp only [List.map_cons, List.cons.injEq] at hall
        dsimp only; rw [hall.1]
      · cases hres
  | .list items, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef] at hnr
    simp only [denote, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨fs, hfs, rfl⟩ := hd
    have hall := denoteAll_agreeExcept items hnr hfs hag
    have hcells : (fs.map fun f => cellOf (f r₁)) = (fs.map fun f => cellOf (f r₂)) := by
      simpa [List.map_map] using congrArg (List.map cellOf) hall
    dsimp only; rw [hcells]
  | .caseWhen arms d, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprNoRef, Bool.and_eq_true] at hnr
    simp only [denote, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨fs, hfs, g, hg, rfl⟩ := hd
    have harms := denoteArms_agreeExcept arms hnr.1 hfs hag
    have hd' := denoteOpt_agreeExcept d hnr.2 hg hag
    have hcells : (fs.map fun p => (cellOf (p.1 r₁), cellOf (p.2 r₁))) =
        (fs.map fun p => (cellOf (p.1 r₂), cellOf (p.2 r₂))) := by
      simpa [List.map_map] using congrArg (List.map fun p => (cellOf p.1, cellOf p.2)) harms
    dsimp only; rw [hcells, hd']

private theorem denoteAll_agreeExcept {h : String} :
    ∀ (es : List GraphIR.Expr), exprsNoRef h es = true →
      ∀ {fs : List (Den α)}, denoteAll es = some fs →
      ∀ {r₁ r₂ : BRow α}, AgreeExcept h r₁ r₂ →
      fs.map (fun f => f r₁) = fs.map (fun f => f r₂)
  | [], _, _, hd, _, _, _ => by
    simp only [denoteAll, Option.some.injEq] at hd; subst hd; rfl
  | e :: es, hnr, _, hd, r₁, r₂, hag => by
    simp only [exprsNoRef, Bool.and_eq_true] at hnr
    simp only [denoteAll, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨f, hf, fs', hfs', rfl⟩ := hd
    simp only [List.map_cons, denote_agreeExcept e hnr.1 hf hag,
      denoteAll_agreeExcept es hnr.2 hfs' hag]

private theorem denoteOpt_agreeExcept {h : String} :
    ∀ (oe : Option GraphIR.Expr), optExprNoRef h oe = true →
      ∀ {f : Den α}, denoteOpt oe = some f →
      ∀ {r₁ r₂ : BRow α}, AgreeExcept h r₁ r₂ → f r₁ = f r₂
  | none, _, _, hd, _, _, _ => by
    simp only [denoteOpt, Option.some.injEq] at hd; subst hd; rfl
  | some e, hnr, _, hd, r₁, r₂, hag => denote_agreeExcept e hnr hd hag

private theorem denoteArms_agreeExcept {h : String} :
    ∀ (arms : List (GraphIR.Expr × GraphIR.Expr)), armsNoRef h arms = true →
      ∀ {fs : List (Den α × Den α)}, denoteArms arms = some fs →
      ∀ {r₁ r₂ : BRow α}, AgreeExcept h r₁ r₂ →
      fs.map (fun p => (p.1 r₁, p.2 r₁)) = fs.map (fun p => (p.1 r₂, p.2 r₂))
  | [], _, _, hd, _, _, _ => by
    simp only [denoteArms, Option.some.injEq] at hd; subst hd; rfl
  | (c, v) :: rest, hnr, _, hd, r₁, r₂, hag => by
    simp only [armsNoRef, Bool.and_eq_true] at hnr
    simp only [denoteArms, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨fc, hfc, fv, hfv, fs', hfs', rfl⟩ := hd
    simp only [List.map_cons, denote_agreeExcept c hnr.1.1 hfc hag,
      denote_agreeExcept v hnr.1.2 hfv hag, denoteArms_agreeExcept rest hnr.2 hfs' hag]
end

end GraphElide

/-! ### Executable history-elision analysis and transformation -/

/-- Collect all history variable names appearing in `graphExpand` nodes. -/
def collectHistories : GraphIR.Node → List String
  | .graphReturn _ _ input => collectHistories input
  | .graphNodeScan _ _ _ | .graphOneRow | .graphCorrelate _ => []
  | .graphExpand s input =>
    match s.history with
    | some h => h :: collectHistories input
    | none => collectHistories input
  | .graphFilter _ input | .graphProject _ _ _ input | .graphDistinct _ _ _ input
  | .graphSort _ input | .graphSlice _ _ _ input | .graphAggregate _ _ _ input
  | .graphCollect _ _ _ _ input | .graphUnwind _ _ _ input | .graphQuantifier _ _ _ _ _ input =>
    collectHistories input
  | .graphApply _ _ _ _ l r | .graphUnion _ _ l r =>
    collectHistories l ++ collectHistories r
  | .tableScan .. | .streamDedup .. | .streamTemporalJoin .. | .streamIntervalJoin ..
  | .streamJoin .. | .streamWindowAgg .. | .streamTopN .. | .streamMatchRecognize .. => []

/-- Strip `history := some h` → `history := none` on eligible single-hop expansions. -/
def stripHistoryNode (h : String) : GraphIR.Node → GraphIR.Node
  | .graphExpand s input =>
    let s' :=
      if s.history == some h && singleHop s && (expandSupported s || expandBothSupported s) then
        { s with history := none }
      else s
    .graphExpand s' (stripHistoryNode h input)
  | .graphFilter c input => .graphFilter c (stripHistoryNode h input)
  | .graphProject mode items ep input => .graphProject mode items ep (stripHistoryNode h input)
  | .graphApply kind corr outs om l r =>
    .graphApply kind corr outs om (stripHistoryNode h l) (stripHistoryNode h r)
  | .graphDistinct keys mode bulk input => .graphDistinct keys mode bulk (stripHistoryNode h input)
  | .graphSort keys input => .graphSort keys (stripHistoryNode h input)
  | .graphSlice off fetch tail input => .graphSlice off fetch tail (stripHistoryNode h input)
  | .graphAggregate grp aggs fields input => .graphAggregate grp aggs fields (stripHistoryNode h input)
  | .graphCollect val dist ord alias input => .graphCollect val dist ord alias (stripHistoryNode h input)
  | .graphUnwind e b outer input => .graphUnwind e b outer (stripHistoryNode h input)
  | .graphQuantifier kind item e pred out input =>
    .graphQuantifier kind item e pred out (stripHistoryNode h input)
  | n => n

/-- Analyze whether history variable `h` can be safely elided across `n`, returning
an upper bound `some seen` on the relationship-type expressions that may appear in
`historyOf r (some h)` for rows emitted by `n`. -/
def analyzeElideHistory (h : String) : GraphIR.Node → Option (List LabelExpr)
  | .graphOneRow => some []
  | .graphNodeScan _ b _ => if b != h then some [] else none
  | .graphCorrelate _ => some []
  | .graphExpand s input => do
    let seen ← analyzeElideHistory h input
    if s.history == some h then
      if singleHop s && (expandSupported s || expandBothSupported s) &&
         s.source != h && s.target != h &&
         seen.all (fun l => disjointRelTypesBool l s.relTypes) then
        some (s.relTypes :: seen)
      else none
    else
      if s.source != h && s.target != h && s.relBinding != some h then
        some seen
      else none
  | .graphFilter c input => do
    let seen ← analyzeElideHistory h input
    if exprNoRef h c then some seen else none
  | .graphProject _ items _ input => do
    let _ ← analyzeElideHistory h input
    if items.all (fun it => exprNoRef h it.expr && it.alias != h) then some [] else none
  | .graphApply _ corr outs _ l r => do
    let seenL ← analyzeElideHistory h l
    let _ ← analyzeElideHistory h r
    if !corr.contains h && !outs.contains h then some seenL else none
  | .graphDistinct keys _ _ input => do
    let seen ← analyzeElideHistory h input
    if !keys.contains h then some seen else none
  | .graphSort keys input => do
    let seen ← analyzeElideHistory h input
    if keys.all (fun k => exprNoRef h k.expr) then some seen else none
  | .graphSlice _ _ _ input => analyzeElideHistory h input
  | .graphCollect val _ _ alias input => do
    let _ ← analyzeElideHistory h input
    if exprNoRef h val && alias != h then some [] else none
  | .graphUnwind e b _ input => do
    let seen ← analyzeElideHistory h input
    if exprNoRef h e && b != h then some seen else none
  | .graphAggregate .. | .graphQuantifier .. | .graphReturn .. | .graphUnion ..
  | .tableScan .. | .streamDedup .. | .streamTemporalJoin .. | .streamIntervalJoin ..
  | .streamJoin .. | .streamWindowAgg .. | .streamTopN .. | .streamMatchRecognize .. => none

/-- Attempt to elide a single history variable `h` from a `RETURN` input subtree. -/
def elideOneHistory (fields : List String) (h : String) (input : GraphIR.Node) : GraphIR.Node :=
  if !fields.contains h && (analyzeElideHistory h input).isSome then
    stripHistoryNode h input
  else
    input

/-- Iteratively elide all eligible disjoint-type history variables in a query root. -/
def elideDisjointHistoryQuery : GraphIR.Node → GraphIR.Node
  | .graphReturn fields .rowSet input =>
    let hs := uniqueBy id (collectHistories input)
    .graphReturn fields .rowSet (hs.foldl (fun acc h => elideOneHistory fields h acc) input)
  | .graphUnion all .byPosition l r =>
    .graphUnion all .byPosition (elideDisjointHistoryQuery l) (elideDisjointHistoryQuery r)
  | n => n

/-- **Pass 1:** Executable Graph IR Disjoint-Type Match History Elision. -/
def elideDisjointHistory (plan : GraphIR.Plan) : GraphIR.Plan :=
  { plan with root := elideDisjointHistoryQuery plan.root }

theorem elideDisjointHistoryQuery_resultNames :
    ∀ n : GraphIR.Node, (elideDisjointHistoryQuery n).resultNames = n.resultNames
  | .graphReturn _ .rowSet _ => rfl
  | .graphReturn _ .traverserStream _ => rfl
  | .graphReturn _ .rdfGraph _ => rfl
  | .graphReturn _ .boolean _ => rfl
  | .graphUnion _ .byPosition l _ => elideDisjointHistoryQuery_resultNames l
  | .graphUnion _ .byVariableName _ _ => rfl
  | .graphNodeScan .. | .graphOneRow | .graphCorrelate .. | .graphExpand ..
  | .graphFilter .. | .graphProject .. | .graphApply .. | .graphDistinct ..
  | .graphSort .. | .graphSlice .. | .graphAggregate .. | .graphCollect ..
  | .graphUnwind .. | .graphQuantifier ..
  | .tableScan .. | .streamDedup .. | .streamTemporalJoin .. | .streamIntervalJoin ..
  | .streamJoin .. | .streamWindowAgg .. | .streamTopN .. | .streamMatchRecognize .. => rfl

/-- `elideDisjointHistory` preserves the declared `RETURN` column names. -/
theorem elideDisjointHistory_resultNames (plan : GraphIR.Plan) :
    (elideDisjointHistory plan).root.resultNames = plan.root.resultNames :=
  elideDisjointHistoryQuery_resultNames plan.root

/-! ### Soundness proof for Pass 1 -/

section ElideSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Every edge stored in `historyOf r (some h)` matches at least one `LabelExpr` in `seen`. -/
private def HistCovered (h : String) (seen : List LabelExpr) (r : BRow α) : Prop :=
  ∀ e ∈ historyOf r (some h), ∃ l ∈ seen, labelMatch l e.type = true

private theorem histCovered_null {h : String} {seen : List LabelExpr} {r : BRow α}
    (hnull : r h = .null) : HistCovered h seen r := by
  intro e he
  simp [historyOf, hnull] at he

private theorem histCovered_setB_ne {h b : String} {v : GVal α} {seen : List LabelExpr}
    {r : BRow α} (hne : b ≠ h) (hc : HistCovered h seen r) :
    HistCovered h seen (setB r b v) := by
  intro e he
  have hba : h ≠ b := Ne.symm hne
  simp only [historyOf, setB, if_neg hba] at he
  exact hc e he

private theorem Forall2.any_eq {R : β → γ → Prop} {p : β → Bool} {q : γ → Bool}
    (hpq : ∀ x y, R x y → p x = q y) :
    ∀ {xs : List β} {ys : List γ}, Forall2 R xs ys → xs.any p = ys.any q
  | _, _, .nil => rfl
  | _, _, .cons hxy htail => by
    simp only [List.any_cons, hpq _ _ hxy, Forall2.any_eq hpq htail]

private theorem Forall2.uniqueBy_eq {R : β → γ → Prop} {f₁ : β → κ} {f₂ : γ → κ} [DecidableEq κ]
    (hf : ∀ a b, R a b → f₁ a = f₂ b) :
    ∀ {xs : List β} {ys : List γ}, Forall2 R xs ys → Forall2 R (uniqueBy f₁ xs) (uniqueBy f₂ ys)
  | _, _, .nil => .nil
  | _, _, .cons (x := x₀) (y := y₀) hxy htail => by
    simp only [uniqueBy]
    have hany : (List.any _ fun y => decide (f₁ y = f₁ x₀)) =
        (List.any _ fun y => decide (f₂ y = f₂ y₀)) :=
      Forall2.any_eq (fun a b hab => by rw [hf a b hab, hf x₀ y₀ hxy]) htail
    rw [hany]
    split
    · exact Forall2.uniqueBy_eq hf htail
    · exact .cons hxy (Forall2.uniqueBy_eq hf htail)

private theorem Forall2.drop_eq {R : β → γ → Prop} :
    ∀ (n : Nat) {xs : List β} {ys : List γ}, Forall2 R xs ys → Forall2 R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ htail => Forall2.drop_eq n htail

private theorem Forall2.take_eq {R : β → γ → Prop} :
    ∀ (n : Nat) {xs : List β} {ys : List γ}, Forall2 R xs ys → Forall2 R (xs.take n) (ys.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons hxy htail => .cons hxy (Forall2.take_eq n htail)

private theorem Forall2.flatMap_eq {R : β → γ → Prop} {S : δ → ε → Prop}
    {f : β → List δ} {g : γ → List ε}
    (hfg : ∀ x y, R x y → Forall2 S (f x) (g y)) :
    ∀ {xs : List β} {ys : List γ}, Forall2 R xs ys → Forall2 S (xs.flatMap f) (ys.flatMap g)
  | _, _, .nil => .nil
  | _, _, .cons hxy htail => Forall2.append (hfg _ _ hxy) (Forall2.flatMap_eq hfg htail)

private theorem Forall2.flatten_eq {R : β → γ → Prop} :
    ∀ {xs : List (List β)} {ys : List (List γ)},
      Forall2 (Forall2 R) xs ys → Forall2 R xs.flatten ys.flatten
  | _, _, .nil => .nil
  | _, _, .cons h1 htail => Forall2.append h1 (Forall2.flatten_eq htail)

private theorem expandBoth_elideHistory (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history = some h) (hsrc : s.source ≠ h) (htgt : s.target ≠ h)
    {r₁ r₂ : BRow α} (hag : AgreeExcept h r₁ r₂)
    (hdisj : ∀ e' ∈ historyOf r₁ (some h), labelMatch s.relTypes e'.type = false) :
    Forall2 (AgreeExcept h)
      (expandBoth G s r₁)
      (expandBoth G { s with history := none } r₂) := by
  unfold expandBoth
  exact Forall2.append
    (expandRow_elideHistory G { s with dir := .out } h hhist hsrc htgt hag hdisj)
    (expandRow_elideHistory (dropLoops G) { s with dir := .inbound } h hhist hsrc htgt hag hdisj)

private theorem expandBoth_history_inv (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history = some h) (htgt : s.target ≠ h)
    (P : String → Prop) (hP : ∀ t, labelMatch s.relTypes t = true → P t)
    {r : BRow α} (hr : ∀ e' ∈ historyOf r (some h), P e'.type) :
    ∀ r' ∈ expandBoth G s r, ∀ e' ∈ historyOf r' (some h), P e'.type := by
  intro r' hr'
  unfold expandBoth at hr'
  rcases List.mem_append.mp hr' with h1 | h2
  · exact expandRow_history_inv G { s with dir := .out } h hhist htgt P hP hr r' h1
  · exact expandRow_history_inv (dropLoops G) { s with dir := .inbound } h hhist htgt P hP hr r' h2

private theorem historyOf_agreeExcept {h : String} {oh : Option String}
    (hne : oh ≠ some h) {r₁ r₂ : BRow α} (hag : AgreeExcept h r₁ r₂) :
    historyOf r₁ oh = historyOf r₂ oh := by
  cases oh with
  | none => rfl
  | some h' =>
    have hne' : h' ≠ h := fun heq => hne (congrArg some heq)
    simp only [historyOf, hag h' hne']

private theorem expandRow_preserves_agreeExcept (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history ≠ some h) (hsrc : s.source ≠ h) (htgt : s.target ≠ h)
    {r₁ r₂ : BRow α} (hag : AgreeExcept h r₁ r₂) :
    Forall2 (AgreeExcept h) (expandRow G s r₁) (expandRow G s r₂) := by
  unfold expandRow
  rw [hag s.source hsrc, historyOf_agreeExcept hhist hag]
  cases r₂ s.source with
  | node n =>
    simp only
    apply Forall2.flatMap_same
    intro e _
    split
    · let r1a := match s.relBinding with | some b => setB r₁ b (.edge e) | none => r₁
      let r1b := match s.relBinding with | some b => setB r₂ b (.edge e) | none => r₂
      have hag1 : AgreeExcept h r1a r1b := by
        dsimp only [r1a, r1b]
        cases s.relBinding with
        | none => exact hag
        | some b => exact hag.setB_ne
      let r2a := match s.history with | some hh => setB r1a hh (.path (historyOf r₂ s.history ++ [e])) | none => r1a
      let r2b := match s.history with | some hh => setB r1b hh (.path (historyOf r₂ s.history ++ [e])) | none => r1b
      have hag2 : AgreeExcept h r2a r2b := by
        dsimp only [r2a, r2b]
        cases s.history with
        | none => exact hag1
        | some hh => exact hag1.setB_ne
      split
      · rw [hag s.target htgt]
        cases r₂ s.target with
        | node t =>
          dsimp only
          split
          · exact .cons hag2 .nil
          · exact .nil
        | _ => exact .nil
      · exact Forall2.of_map (fun _ _ => hag2.setB_ne)
    · exact .nil
  | _ => exact .nil

private theorem expandRow_preserves_histCovered (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history ≠ some h) (htgt : s.target ≠ h) (hrel : s.relBinding ≠ some h)
    {seen : List LabelExpr} {r : BRow α} (hc : HistCovered h seen r) :
    ∀ r' ∈ expandRow G s r, HistCovered h seen r' := by
  intro r' hr'
  unfold expandRow at hr'
  cases hs : r s.source with
  | node n =>
    rw [hs] at hr'
    simp only [List.mem_flatMap] at hr'
    obtain ⟨e, _, he⟩ := hr'
    split at he
    · let r1 := match s.relBinding with | some b => setB r b (.edge e) | none => r
      have hc1 : HistCovered h seen r1 := by
        dsimp only [r1]
        cases hrb : s.relBinding with
        | none => exact hc
        | some b => exact histCovered_setB_ne (fun heq => hrel (heq ▸ hrb)) hc
      let r2 := match s.history with | some hh => setB r1 hh (.path (historyOf r s.history ++ [e])) | none => r1
      have hc2 : HistCovered h seen r2 := by
        dsimp only [r2]
        cases hhh : s.history with
        | none => exact hc1
        | some hh => exact histCovered_setB_ne (fun heq => hhist (heq ▸ hhh)) hc1
      split at he
      · cases ht : r s.target with
        | node t =>
          rw [ht] at he; dsimp only at he
          split at he
          · simp only [List.mem_singleton] at he; subst he; exact hc2
          · simp at he
        | _ => rw [ht] at he; simp at he
      · simp only [List.mem_map] at he
        obtain ⟨t, _, rfl⟩ := he
        exact histCovered_setB_ne htgt hc2
    · simp at he
  | _ => rw [hs] at hr'; simp at hr'

private theorem expandVar_preserves_agreeExcept (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history ≠ some h) (hsrc : s.source ≠ h)
    {r₁ r₂ : BRow α} (hag : AgreeExcept h r₁ r₂) :
    Forall2 (AgreeExcept h) (expandVar G s r₁) (expandVar G s r₂) := by
  unfold expandVar expandUnbounded
  have hso : r₁ s.source = r₂ s.source := hag s.source hsrc
  have hho : historyOf r₁ s.history = historyOf r₂ s.history := historyOf_agreeExcept hhist hag
  cases hs1 : r₁ s.source with
  | node n =>
    have hs2 : r₂ s.source = .node n := hso.symm.trans hs1
    rw [hs2]
    cases s.length.max with
    | some mx =>
      rw [hho]
      apply Forall2.flatMap_same
      intro k _
      apply Forall2.of_map
      intro w _
      apply AgreeExcept.setB_ne
      cases s.history with
      | none => exact hag
      | some hh => exact hag.setB_ne
    | none =>
      simp only [hs1, hs2, hho]
      apply Forall2.flatMap_same
      intro k _
      apply Forall2.of_map
      intro w _
      apply AgreeExcept.setB_ne
      cases s.history with
      | none => exact hag
      | some hh => exact hag.setB_ne
  | null | edge _ | scalar _ | path _ | gpath _ _ | list _ | map _ =>
    rw [← hso, hs1]; exact .nil

private theorem expandVar_preserves_histCovered (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history ≠ some h) (htgt : s.target ≠ h)
    {seen : List LabelExpr} {r : BRow α} (hc : HistCovered h seen r) :
    ∀ r' ∈ expandVar G s r, HistCovered h seen r' := by
  intro r' hr'
  unfold expandVar expandUnbounded at hr'
  cases hs1 : r s.source with
  | node n =>
    rw [hs1] at hr'
    cases hmx : s.length.max with
    | some mx =>
      rw [hmx] at hr'
      simp only [List.mem_flatMap, List.mem_map] at hr'
      obtain ⟨k, _, w, _, rfl⟩ := hr'
      apply histCovered_setB_ne htgt
      cases hhh : s.history with
      | none => exact hc
      | some hh => exact histCovered_setB_ne (fun heq => hhist (heq ▸ hhh)) hc
    | none =>
      rw [hmx] at hr'
      simp only [hs1, List.mem_flatMap, List.mem_map] at hr'
      obtain ⟨k, _, w, _, rfl⟩ := hr'
      apply histCovered_setB_ne htgt
      cases hhh : s.history with
      | none => exact hc
      | some hh => exact histCovered_setB_ne (fun heq => hhist (heq ▸ hhh)) hc
  | null | edge _ | scalar _ | path _ | gpath _ _ | list _ | map _ =>
    rw [hs1] at hr'; cases hr'

private theorem expandBothVar_preserves_agreeExcept (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history ≠ some h) (hsrc : s.source ≠ h)
    {r₁ r₂ : BRow α} (hag : AgreeExcept h r₁ r₂) :
    Forall2 (AgreeExcept h) (expandBothVar G s r₁) (expandBothVar G s r₂) := by
  unfold expandBothVar
  have hso : r₁ s.source = r₂ s.source := hag s.source hsrc
  have hho : historyOf r₁ s.history = historyOf r₂ s.history := historyOf_agreeExcept hhist hag
  cases hs1 : r₁ s.source with
  | node n =>
    have hs2 : r₂ s.source = .node n := hso.symm.trans hs1
    rw [hs2]
    cases s.length.max with
    | some mx =>
      rw [hho]
      apply Forall2.flatMap_same
      intro k _
      apply Forall2.of_map
      intro w _
      apply AgreeExcept.setB_ne
      cases s.history with
      | none => exact hag
      | some hh => exact hag.setB_ne
    | none => exact .nil
  | null | edge _ | scalar _ | path _ | gpath _ _ | list _ | map _ =>
    rw [← hso, hs1]; exact .nil

private theorem expandBothVar_preserves_histCovered (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history ≠ some h) (htgt : s.target ≠ h)
    {seen : List LabelExpr} {r : BRow α} (hc : HistCovered h seen r) :
    ∀ r' ∈ expandBothVar G s r, HistCovered h seen r' := by
  intro r' hr'
  unfold expandBothVar at hr'
  cases hs1 : r s.source with
  | node n =>
    rw [hs1] at hr'
    cases hmx : s.length.max with
    | some mx =>
      rw [hmx] at hr'
      simp only [List.mem_flatMap, List.mem_map] at hr'
      obtain ⟨k, _, w, _, rfl⟩ := hr'
      apply histCovered_setB_ne htgt
      cases hhh : s.history with
      | none => exact hc
      | some hh => exact histCovered_setB_ne (fun heq => hhist (heq ▸ hhh)) hc
    | none => rw [hmx] at hr'; cases hr'
  | null | edge _ | scalar _ | path _ | gpath _ _ | list _ | map _ =>
    rw [hs1] at hr'; cases hr'

/-- Main relation between `eval G n r₁` and `eval G (stripHistoryNode h n) r₂`. -/
private def EvalRel (h : String) (seen : List LabelExpr)
    (o₁ o₂ : Option (List (BRow α))) : Prop :=
  match o₁, o₂ with
  | some xs, some ys => Forall2 (AgreeExcept h) xs ys ∧ ∀ x ∈ xs, HistCovered h seen x
  | none, none => True
  | _, _ => False

private theorem eval_stripHistoryNode (G : PGraph α) (h : String) :
    ∀ (n : GraphIR.Node) {seen : List LabelExpr},
      analyzeElideHistory h n = some seen →
      ∀ {r₁ r₂ : BRow α}, AgreeExcept h r₁ r₂ → HistCovered h [] r₁ →
        EvalRel h seen (eval G n r₁) (eval G (stripHistoryNode h n) r₂)
  | .graphOneRow, seen, ha, _, _, _, _ => by
    simp only [analyzeElideHistory, Option.some.injEq] at ha; subst ha
    refine ⟨.cons (AgreeExcept.refl h emptyRow) .nil, ?_⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact histCovered_null rfl
  | .graphNodeScan g b ls, seen, ha, _, _, _, _ => by
    simp only [analyzeElideHistory] at ha
    split at ha
    · rename_i hne
      simp only [Option.some.injEq] at ha; subst ha
      simp only [bne_iff_ne] at hne
      simp only [stripHistoryNode, eval, EvalRel]
      refine ⟨Forall2.of_map (fun _ _ => AgreeExcept.refl h _), ?_⟩
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨n, _, rfl⟩ := hx
      exact histCovered_setB_ne hne (histCovered_null rfl)
    · cases ha
  | .graphCorrelate bs, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Option.some.injEq] at ha; subst ha
    refine ⟨.cons hag .nil, ?_⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hc
  | .graphExpand s input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seen0, hseen0, hbody⟩ := ha
    have ih := eval_stripHistoryNode G h input hseen0 hag hc
    simp only [stripHistoryNode, eval]
    by_cases hhh : s.history = some h
    · have hbeq : (s.history == some h) = true := by simp [hhh]
      simp only [hbeq, ↓reduceIte] at hbody
      split at hbody
      · rename_i hcond
        simp only [Option.some.injEq] at hbody; subst hbody
        simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hcond
        obtain ⟨⟨⟨⟨hsh, hsup⟩, hsrc⟩, htgt⟩, hdisj⟩ := hcond
        have hif : (s.history == some h && singleHop s && (expandSupported s || expandBothSupported s)) = true := by
          simp [hhh, hsh, hsup]
        rw [if_pos hif]
        -- Note that modifying `history` does not change `expandSupported`, `singleHop`, `expandBothSupported`
        have hes : expandSupported { s with history := none } = expandSupported s := rfl
        have hsh' : singleHop { s with history := none } = singleHop s := rfl
        have heb : expandBothSupported { s with history := none } = expandBothSupported s := rfl
        rw [hes, hsh', heb]
        cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
        · simp only [EvalRel, h1, h2] at ih
          by_cases he : expandSupported s = true
          · simp [he, EvalRel]
          · have hef : expandSupported s = false := Bool.eq_false_iff.mpr he
            have heb' : expandBothSupported s = true := by simp [hef] at hsup; exact hsup
            simp [hef, heb', EvalRel]
        · simp [EvalRel, h1, h2] at ih
        · simp [EvalRel, h1, h2] at ih
        · rename_i xs ys
          simp only [EvalRel, h1, h2] at ih
          obtain ⟨hxy, hcov⟩ := ih
          have hdisjOf : ∀ x ∈ xs, ∀ e' ∈ historyOf x (some h), labelMatch s.relTypes e'.type = false := by
            intro x hx e' he'
            obtain ⟨l, hl, hmatch⟩ := hcov x hx e' he'
            exact disjointRelTypesBool_sound (hdisj l hl) e'.type hmatch
          have hcovOf : ∀ (x : BRow α), HistCovered h seen0 x →
              ∀ e' ∈ historyOf x (some h), ∃ l ∈ s.relTypes :: seen0, labelMatch l e'.type = true := by
            intro x hx e' he'
            obtain ⟨l, hl, hm⟩ := hx e' he'
            exact ⟨l, List.mem_cons_of_mem _ hl, hm⟩
          by_cases he : expandSupported s = true
          · simp only [he, hsh, ↓reduceIte, Option.map_some, EvalRel]
            refine ⟨?_, ?_⟩
            · have aux : ∀ {as bs : List (BRow α)}, Forall2 (AgreeExcept h) as bs →
                  (∀ x ∈ as, ∀ e' ∈ historyOf x (some h), labelMatch s.relTypes e'.type = false) →
                  Forall2 (AgreeExcept h) (as.flatMap (expandRow G s))
                    (bs.flatMap (expandRow G { s with history := none })) := by
                intro as bs hab hda
                induction hab with
                | nil => exact .nil
                | cons h0 _ ih' =>
                  exact Forall2.append
                    (expandRow_elideHistory G s h hhh hsrc htgt h0 (hda _ (List.mem_cons_self ..)))
                    (ih' (fun x hx => hda x (List.mem_cons_of_mem _ hx)))
              exact aux hxy hdisjOf
            · intro r' hr'
              obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp hr'
              exact expandRow_history_inv G s h hhh htgt
                (fun t => ∃ l ∈ s.relTypes :: seen0, labelMatch l t = true)
                (fun t ht => ⟨s.relTypes, List.mem_cons_self .., ht⟩)
                (hcovOf x (hcov x hx)) r' hrx
          · have hef : expandSupported s = false := Bool.eq_false_iff.mpr he
            have heb' : expandBothSupported s = true := by simp [hef] at hsup; exact hsup
            simp only [hef, heb', Bool.false_eq_true, ↓reduceIte, Option.map_some, EvalRel]
            refine ⟨?_, ?_⟩
            · have aux : ∀ {as bs : List (BRow α)}, Forall2 (AgreeExcept h) as bs →
                  (∀ x ∈ as, ∀ e' ∈ historyOf x (some h), labelMatch s.relTypes e'.type = false) →
                  Forall2 (AgreeExcept h) (as.flatMap (expandBoth G s))
                    (bs.flatMap (expandBoth G { s with history := none })) := by
                intro as bs hab hda
                induction hab with
                | nil => exact .nil
                | cons h0 _ ih' =>
                  exact Forall2.append
                    (expandBoth_elideHistory G s h hhh hsrc htgt h0 (hda _ (List.mem_cons_self ..)))
                    (ih' (fun x hx => hda x (List.mem_cons_of_mem _ hx)))
              exact aux hxy hdisjOf
            · intro r' hr'
              obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp hr'
              exact expandBoth_history_inv G s h hhh htgt
                (fun t => ∃ l ∈ s.relTypes :: seen0, labelMatch l t = true)
                (fun t ht => ⟨s.relTypes, List.mem_cons_self .., ht⟩)
                (hcovOf x (hcov x hx)) r' hrx
      · cases hbody
    · have hbeq : (s.history == some h) = false := beq_false_of_ne hhh
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hbody ⊢
      split at hbody
      · rename_i hcond
        simp only [Option.some.injEq] at hbody; subst hbody
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        obtain ⟨⟨hsrc, htgt⟩, hrel⟩ := hcond
        cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
        · simp only [EvalRel, h1, h2] at ih
          split <;> (try split) <;> (try split) <;> simp [Option.map, EvalRel]
        · simp [EvalRel, h1, h2] at ih
        · simp [EvalRel, h1, h2] at ih
        · rename_i xs ys
          simp only [EvalRel, h1, h2] at ih
          obtain ⟨hxy, hcov⟩ := ih
          by_cases he : expandSupported s = true
          · simp only [he, ↓reduceIte, Option.map_some, EvalRel]
            by_cases hsh : singleHop s = true
            · simp only [hsh, ↓reduceIte]
              refine ⟨Forall2.flatMap_eq (fun a b hab => expandRow_preserves_agreeExcept G s h hhh hsrc htgt hab) hxy, ?_⟩
              intro r' hr'
              obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp hr'
              exact expandRow_preserves_histCovered G s h hhh htgt hrel (hcov x hx) r' hrx
            · simp only [hsh, ↓reduceIte]
              refine ⟨Forall2.flatMap_eq (fun a b hab => expandVar_preserves_agreeExcept G s h hhh hsrc hab) hxy, ?_⟩
              intro r' hr'
              obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp hr'
              exact expandVar_preserves_histCovered G s h hhh htgt (hcov x hx) r' hrx
          · simp only [he, ↓reduceIte]
            by_cases heb : expandBothSupported s = true
            · simp only [heb, ↓reduceIte, Option.map_some, EvalRel]
              refine ⟨Forall2.flatMap_eq (fun a b hab =>
                Forall2.append
                  (expandRow_preserves_agreeExcept G { s with dir := .out } h hhh hsrc htgt hab)
                  (expandRow_preserves_agreeExcept (dropLoops G) { s with dir := .inbound } h hhh hsrc htgt hab)) hxy, ?_⟩
              intro r' hr'
              obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp hr'
              unfold expandBoth at hrx
              rcases List.mem_append.mp hrx with hrx1 | hrx2
              · exact expandRow_preserves_histCovered G { s with dir := .out } h hhh htgt hrel (hcov x hx) r' hrx1
              · exact expandRow_preserves_histCovered (dropLoops G) { s with dir := .inbound } h hhh htgt hrel (hcov x hx) r' hrx2
            · simp only [heb, ↓reduceIte]
              by_cases hebv : expandBothVarSupported s = true
              · simp only [hebv, ↓reduceIte, Option.map_some, EvalRel]
                refine ⟨Forall2.flatMap_eq (fun a b hab => expandBothVar_preserves_agreeExcept G s h hhh hsrc hab) hxy, ?_⟩
                intro r' hr'
                obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp hr'
                exact expandBothVar_preserves_histCovered G s h hhh htgt (hcov x hx) r' hrx
              · simp [hebv, EvalRel]
      · cases hbody
  | .graphFilter c input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seen0, hseen0, hbody⟩ := ha
    split at hbody
    · rename_i hnr
      simp only [Option.some.injEq] at hbody; subst hbody
      have ih := eval_stripHistoryNode G h input hseen0 hag hc
      simp only [stripHistoryNode, eval]
      cases hdc : denote (α := α) c with
      | none => simp [EvalRel]
      | some f =>
        simp only [Bind.bind, Option.bind_some]
        cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
        · simp [EvalRel]
        · simp [EvalRel, h1, h2] at ih
        · simp [EvalRel, h1, h2] at ih
        · rename_i xs ys
          simp only [EvalRel, h1, h2] at ih
          obtain ⟨hxy, hcov⟩ := ih
          simp only [Bind.bind, Option.bind_some, Option.pure_def, EvalRel]
          refine ⟨Forall2.filter (R := AgreeExcept h)
            (p := fun x => truthG (f x) == some true)
            (q := fun x => truthG (f x) == some true)
            (fun a b hab => by dsimp only; rw [denote_agreeExcept c hnr hdc hab]) hxy, ?_⟩
          intro x hx
          exact hcov x (List.mem_filter.mp hx).1
    · cases hbody
  | .graphProject mode items ep input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seen0, hseen0, hbody⟩ := ha
    split at hbody
    · rename_i hall
      simp only [Option.some.injEq] at hbody; subst hbody
      have ih := eval_stripHistoryNode G h input hseen0 hag hc
      simp only [stripHistoryNode, eval]
      split
      · cases hfs : items.mapM fun it => (denote (α := α) it.expr).map (it.alias, ·) with
        | none => simp [EvalRel]
        | some fs =>
          simp only [Bind.bind, Option.bind_some]
          have hfs_prop : ∀ p ∈ fs, p.1 ≠ h ∧ ∀ a b : BRow α, AgreeExcept h a b → p.2 a = p.2 b := by
            have aux : ∀ (its : List ProjectionItem) (gs : List (String × Den α)),
                its.all (fun it => exprNoRef h it.expr && it.alias != h) = true →
                its.mapM (fun it => (denote it.expr).map (it.alias, ·)) = some gs →
                ∀ p ∈ gs, p.1 ≠ h ∧ ∀ a b : BRow α, AgreeExcept h a b → p.2 a = p.2 b := by
              intro its
              induction its with
              | nil => intro gs _ hm p hp; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm; cases hp
              | cons it rest ih' =>
                intro gs ha' hm p hp
                simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at ha'
                simp only [List.mapM_cons, Bind.bind, optBind_some, optMap_some, Option.pure_def, Option.some.injEq] at hm
                obtain ⟨q, ⟨f, hf, rfl⟩, gs', hgs', rfl⟩ := hm
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨ha'.1.2, fun a b hab => denote_agreeExcept it.expr ha'.1.1 hf hab⟩
                · exact ih' gs' ha'.2 hgs' p hp'
            exact aux items fs hall hfs
          cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
          · simp [EvalRel]
          · simp [EvalRel, h1, h2] at ih
          · simp [EvalRel, h1, h2] at ih
          · rename_i xs ys
            simp only [EvalRel, h1, h2] at ih
            obtain ⟨hxy, _⟩ := ih
            simp only [Bind.bind, Option.bind_some, Option.pure_def, EvalRel]
            have hproj_eq : ∀ a b : BRow α, AgreeExcept h a b → projectRow fs a = projectRow fs b := by
              intro a b hab; funext col
              unfold projectRow
              cases hfind : fs.find? (·.1 == col) with
              | none => rfl
              | some p => exact (hfs_prop p (List.mem_of_find?_eq_some hfind)).2 a b hab
            have hproj_null : ∀ a : BRow α, projectRow fs a h = .null := by
              intro a
              unfold projectRow
              cases hfind : fs.find? (·.1 == h) with
              | none => rfl
              | some p =>
                have hmem := List.mem_of_find?_eq_some hfind
                have hpred := List.find?_some hfind
                simp only [beq_iff_eq] at hpred
                exact absurd hpred (hfs_prop p hmem).1
            refine ⟨?_, ?_⟩
            · have aux : ∀ {as bs : List (BRow α)}, Forall2 (AgreeExcept h) as bs →
                  Forall2 (AgreeExcept h) (as.map (projectRow fs)) (bs.map (projectRow fs)) := by
                intro as bs hab
                induction hab with
                | nil => exact .nil
                | cons h0 _ ih' => exact .cons (by rw [hproj_eq _ _ h0]; exact AgreeExcept.refl h _) ih'
              exact aux hxy
            · intro x hx
              obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
              exact histCovered_null (hproj_null a)
      · simp [EvalRel]
    · cases hbody
  | .graphApply kind corr outs om l r, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seenL, hseenL, seenR, hseenR, hbody⟩ := ha
    split at hbody
    · rename_i hcond
      simp only [Option.some.injEq] at hbody; subst hbody
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨hncorr, hnout⟩ := hcond
      have hncorr' : h ∉ corr := fun hm => by rw [List.contains_iff_mem.mpr hm] at hncorr; cases hncorr
      have hnout' : h ∉ outs := fun hm => by rw [List.contains_iff_mem.mpr hm] at hnout; cases hnout
      have ihL := eval_stripHistoryNode G h l hseenL hag hc
      simp only [stripHistoryNode, eval]
      split
      · cases h1 : eval G l r₁ <;> cases h2 : eval G (stripHistoryNode h l) r₂
        · simp [EvalRel]
        · simp [EvalRel, h1, h2] at ihL
        · simp [EvalRel, h1, h2] at ihL
        · rename_i ls₁ ls₂
          simp only [EvalRel, h1, h2] at ihL
          obtain ⟨hls, hcovL⟩ := ihL
          simp only [Bind.bind, Option.bind_some]
          -- Show mapM on ls₁ and ls₂ produces related Option (List (List (BRow α)))
          have hstep : ∀ (a b : BRow α), AgreeExcept h a b → HistCovered h seenL a →
              match (do let rs ← eval G r (restrict a corr); applyRows kind a outs rs),
                    (do let rs ← eval G (stripHistoryNode h r) (restrict b corr); applyRows kind b outs rs) with
              | some pa, some pb => Forall2 (AgreeExcept h) pa pb ∧ ∀ x ∈ pa, HistCovered h seenL x
              | none, none => True
              | _, _ => False := by
            intro a b hab hca
            have hrest_eq : restrict a corr = restrict b corr := by
              funext x
              unfold restrict
              split
              · rename_i hx
                have hne : x ≠ h := fun heq => hncorr' (heq ▸ hx)
                exact hab x hne
              · rfl
            have hrest_null : restrict a corr h = .null := by simp [restrict, hncorr']
            have ihR := eval_stripHistoryNode G h r hseenR
              (by rw [hrest_eq]; exact AgreeExcept.refl h _) (histCovered_null hrest_null)
            cases hr1 : eval G r (restrict a corr) <;>
              cases hr2 : eval G (stripHistoryNode h r) (restrict b corr)
            · simp
            · simp [EvalRel, hr1, hr2] at ihR
            · simp [EvalRel, hr1, hr2] at ihR
            · rename_i rs₁ rs₂
              simp only [EvalRel, hr1, hr2] at ihR
              obtain ⟨hrs, _⟩ := ihR
              simp only [Bind.bind, Option.bind_some]
              have hmerge_ag : ∀ x y, AgreeExcept h x y → AgreeExcept h (merge a x outs) (merge b y outs) := by
                intro x y hxy k hk
                unfold merge; split
                · exact hxy k hk
                · exact hab k hk
              have hmerge_cov : ∀ x, HistCovered h seenL (merge a x outs) := by
                intro x e he
                simp only [historyOf, merge, hnout', ↓reduceIte] at he
                exact hca e he
              have hmerge_map : ∀ {xs ys : List (BRow α)}, Forall2 (AgreeExcept h) xs ys →
                  Forall2 (AgreeExcept h) (xs.map (merge a · outs)) (ys.map (merge b · outs)) := by
                intro xs ys hxy
                induction hxy with
                | nil => exact .nil
                | cons h0 _ ih' => exact .cons (hmerge_ag _ _ h0) ih'
              cases kind with
              | inner =>
                simp only [Bind.bind, Option.bind, applyRows]
                exact ⟨hmerge_map hrs, fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hmerge_cov y⟩
              | optional =>
                simp only [Bind.bind, Option.bind, applyRows]
                have hemp : rs₁.isEmpty = rs₂.isEmpty := by cases hrs <;> rfl
                rw [hemp]
                split
                · exact ⟨.cons (hmerge_ag emptyRow emptyRow (AgreeExcept.refl h _)) .nil,
                    fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hmerge_cov _⟩
                · exact ⟨hmerge_map hrs, fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hmerge_cov y⟩
              | semi =>
                simp only [Bind.bind, Option.bind, applyRows]
                have hemp : rs₁.isEmpty = rs₂.isEmpty := by cases hrs <;> rfl
                rw [hemp]
                split
                · exact ⟨.nil, fun _ hx => by cases hx⟩
                · exact ⟨.cons hab .nil, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hca⟩
              | anti =>
                simp only [Bind.bind, Option.bind, applyRows]
                have hemp : rs₁.isEmpty = rs₂.isEmpty := by cases hrs <;> rfl
                rw [hemp]
                split
                · exact ⟨.cons hab .nil, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hca⟩
                · exact ⟨.nil, fun _ hx => by cases hx⟩
              | scalar =>
                simp only [Bind.bind, Option.bind, applyRows]
                cases hrs with
                | nil => simp
                | cons h0 htail =>
                  cases htail with
                  | nil =>
                    exact ⟨.cons (hmerge_ag _ _ h0) .nil,
                      fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hmerge_cov _⟩
                  | cons _ _ => simp
          let fL : BRow α → Option (List (BRow α)) :=
            fun l => do let rs ← eval G r (restrict l corr); applyRows kind l outs rs
          let fR : BRow α → Option (List (BRow α)) :=
            fun l => do let rs ← eval G (stripHistoryNode h r) (restrict l corr); applyRows kind l outs rs
          have hmapM : ∀ {as bs : List (BRow α)}, Forall2 (AgreeExcept h) as bs →
              (∀ a ∈ as, HistCovered h seenL a) →
              match as.mapM fL, bs.mapM fR with
              | some pa, some pb => Forall2 (Forall2 (AgreeExcept h)) pa pb ∧ ∀ xs ∈ pa, ∀ x ∈ xs, HistCovered h seenL x
              | none, none => True
              | _, _ => False := by
            intro as bs hab hca
            induction hab with
            | nil => exact ⟨.nil, fun _ hx => by cases hx⟩
            | @cons a₀ b₀ as' bs' h0 htail ih' =>
              simp only [List.mapM_cons]
              have hs0 := hstep a₀ b₀ h0 (hca a₀ (List.mem_cons_self ..))
              have hst := ih' (fun a ha => hca a (List.mem_cons_of_mem _ ha))
              cases hp1 : fL a₀ <;> cases hp2 : fR b₀
              · simp [Bind.bind, Option.bind]
              · simp only [fL, fR] at hp1 hp2; rw [hp1, hp2] at hs0; exact absurd hs0 id
              · simp only [fL, fR] at hp1 hp2; rw [hp1, hp2] at hs0; exact absurd hs0 id
              · simp only [fL, fR] at hp1 hp2; rw [hp1, hp2] at hs0
                simp only [Bind.bind, Option.bind]
                cases hq1 : as'.mapM fL <;> cases hq2 : bs'.mapM fR
                · simp
                · rw [hq1, hq2] at hst; exact absurd hst id
                · rw [hq1, hq2] at hst; exact absurd hst id
                · rw [hq1, hq2] at hst
                  simp only [Option.pure_def]
                  refine ⟨.cons hs0.1 hst.1, ?_⟩
                  intro xs hxs x hx
                  rcases List.mem_cons.mp hxs with rfl | hxs'
                  · exact hs0.2 x hx
                  · exact hst.2 xs hxs' x hx
          have hm := hmapM hls hcovL
          change EvalRel h seenL (ls₁.mapM fL >>= fun parts => pure parts.flatten)
            (ls₂.mapM fR >>= fun parts => pure parts.flatten)
          cases hpa : ls₁.mapM fL <;> cases hpb : ls₂.mapM fR
          · simp [Bind.bind, Option.bind, EvalRel]
          · rw [hpa, hpb] at hm; exact absurd hm id
          · rw [hpa, hpb] at hm; exact absurd hm id
          · rw [hpa, hpb] at hm
            simp only [Bind.bind, Option.bind, Option.pure_def, EvalRel]
            refine ⟨Forall2.flatten_eq hm.1, ?_⟩
            intro x hx
            obtain ⟨xs, hxs, hxxs⟩ := List.mem_flatten.mp hx
            exact hm.2 xs hxs x hxxs
      · simp [EvalRel]
    · cases hbody
  | .graphDistinct keys mode bulk input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seen0, hseen0, hbody⟩ := ha
    split at hbody
    · rename_i hnk
      simp only [Option.some.injEq] at hbody; subst hbody
      simp only [Bool.not_eq_true'] at hnk
      have hnk' : h ∉ keys := fun hm => by rw [List.contains_iff_mem.mpr hm] at hnk; cases hnk
      have ih := eval_stripHistoryNode G h input hseen0 hag hc
      simp only [stripHistoryNode, eval]
      split
      · cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
        · simp [EvalRel]
        · simp [EvalRel, h1, h2] at ih
        · simp [EvalRel, h1, h2] at ih
        · rename_i xs ys
          simp only [EvalRel, h1, h2] at ih
          obtain ⟨hxy, hcov⟩ := ih
          simp only [Option.map_some, EvalRel]
          have hkeys : ∀ a b : BRow α, AgreeExcept h a b → keys.map a = keys.map b := by
            intro a b hab
            exact List.map_congr_left fun k hk => hab k (fun heq => hnk' (heq ▸ hk))
          refine ⟨Forall2.uniqueBy_eq hkeys hxy, ?_⟩
          intro x hx
          exact hcov x (by
            have hsub : ∀ {l : List (BRow α)} {y : BRow α}, y ∈ uniqueBy (fun r => keys.map r) l → y ∈ l := by
              intro l
              induction l with
              | nil => intro y hy; cases hy
              | cons a t iht =>
                intro y hy; simp only [uniqueBy] at hy
                split at hy
                · exact List.mem_cons_of_mem _ (iht hy)
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (iht hy')
            exact hsub hx)
      · simp [EvalRel]
    · cases hbody
  | .graphSort keys input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seen0, hseen0, hbody⟩ := ha
    split at hbody
    · rename_i hall
      simp only [Option.some.injEq] at hbody; subst hbody
      have ih := eval_stripHistoryNode G h input hseen0 hag hc
      simp only [stripHistoryNode, eval]
      cases hks : denoteSortKeys (α := α) keys with
      | none => simp [EvalRel]
      | some ks =>
        simp only [Bind.bind, Option.bind_some]
        have hks_ag : ∀ a b : BRow α, AgreeExcept h a b →
            ks.map (fun k => cellOf (k.1 a)) = ks.map (fun k => cellOf (k.1 b)) := by
          have aux : ∀ (sks : List SortKey) (dks : List (Den α × SortDir × NullsOrder)),
              sks.all (fun k => exprNoRef h k.expr) = true →
              denoteSortKeys sks = some dks →
              ∀ a b : BRow α, AgreeExcept h a b →
                dks.map (fun k => cellOf (k.1 a)) = dks.map (fun k => cellOf (k.1 b)) := by
            intro sks
            induction sks with
            | nil => intro dks _ hd _ _ _; simp only [denoteSortKeys, Option.some.injEq] at hd; subst hd; rfl
            | cons sk rest ih' =>
              intro dks ha' hd a b hab
              simp only [List.all_cons, Bool.and_eq_true] at ha'
              simp only [denoteSortKeys, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hd
              obtain ⟨f, hf, rest', hrest', rfl⟩ := hd
              simp only [List.map_cons, denote_agreeExcept sk.expr ha'.1 hf hab, ih' rest' ha'.2 hrest' a b hab]
          exact aux keys ks hall hks
        cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
        · simp [EvalRel]
        · simp [EvalRel, h1, h2] at ih
        · simp [EvalRel, h1, h2] at ih
        · rename_i xs ys
          simp only [EvalRel, h1, h2] at ih
          obtain ⟨hxy, hcov⟩ := ih
          simp only [Bind.bind, Option.bind_some, Option.pure_def, EvalRel]
          refine ⟨Forall2.sortBy_eq (fun a₁ a₂ b₁ b₂ ha' hb' => by
            rw [hks_ag a₁ a₂ ha', hks_ag b₁ b₂ hb']) hxy, ?_⟩
          intro x hx
          exact hcov x (mem_sortBy.mp hx)
    · cases hbody
  | .graphSlice off fetch tail input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory] at ha
    have ih := eval_stripHistoryNode G h input ha hag hc
    simp only [stripHistoryNode, eval]
    split
    · cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
      · simp [EvalRel]
      · simp [EvalRel, h1, h2] at ih
      · simp [EvalRel, h1, h2] at ih
      · rename_i xs ys
        simp only [EvalRel, h1, h2] at ih
        obtain ⟨hxy, hcov⟩ := ih
        simp only [Option.map_some, EvalRel]
        cases fetch with
        | none =>
          exact ⟨Forall2.drop_eq off hxy, fun x hx => hcov x (List.mem_of_mem_drop hx)⟩
        | some n =>
          exact ⟨Forall2.take_eq n (Forall2.drop_eq off hxy),
            fun x hx => hcov x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩
    · simp [EvalRel]
  | .graphCollect val dist ord alias input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seen0, hseen0, hbody⟩ := ha
    split at hbody
    · rename_i hcond
      simp only [Option.some.injEq] at hbody; subst hbody
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      obtain ⟨hnr, halias⟩ := hcond
      have ih := eval_stripHistoryNode G h input hseen0 hag hc
      simp only [stripHistoryNode, eval]
      split
      · cases hdv : denote (α := α) val with
        | none => simp [EvalRel]
        | some f =>
          simp only [Bind.bind, Option.bind_some]
          cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
          · simp [EvalRel]
          · simp [EvalRel, h1, h2] at ih
          · simp [EvalRel, h1, h2] at ih
          · rename_i xs ys
            simp only [EvalRel, h1, h2] at ih
            obtain ⟨hxy, _⟩ := ih
            simp only [Bind.bind, Option.bind, Option.pure_def, EvalRel]
            have hcells : xs.map (cellOf ∘ f) = ys.map (cellOf ∘ f) :=
              Forall2.map_eq (fun a b hab => congrArg cellOf (denote_agreeExcept val hnr hdv hab)) hxy
            rw [hcells]
            refine ⟨.cons hag.setB_ne .nil, ?_⟩
            intro x hx; simp only [List.mem_singleton] at hx; subst hx
            exact histCovered_setB_ne halias hc
      · simp [EvalRel]
    · cases hbody
  | .graphUnwind e b outer input, seen, ha, r₁, r₂, hag, hc => by
    simp only [analyzeElideHistory, Bind.bind, optBind_some] at ha
    obtain ⟨seen0, hseen0, hbody⟩ := ha
    split at hbody
    · rename_i hcond
      simp only [Option.some.injEq] at hbody; subst hbody
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      obtain ⟨hnr, hne⟩ := hcond
      have ih := eval_stripHistoryNode G h input hseen0 hag hc
      simp only [stripHistoryNode]
      cases e with
      | list xs =>
        simp only [eval]
        cases hfs : denoteAll (α := α) xs with
        | none => simp [EvalRel]
        | some fs =>
          simp only [Bind.bind, Option.bind_some]
          cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
          · simp [EvalRel]
          · simp [EvalRel, h1, h2] at ih
          · simp [EvalRel, h1, h2] at ih
          · rename_i rs₁ rs₂
            simp only [EvalRel, h1, h2] at ih
            obtain ⟨hxy, hcov⟩ := ih
            simp only [Bind.bind, Option.bind_some, Option.pure_def, EvalRel]
            refine ⟨Forall2.flatMap_eq (fun a a' hab => by
              split
              · exact .cons hab.setB_ne .nil
              · have hall := denoteAll_agreeExcept xs hnr hfs hab
                have aux : ∀ {gs : List (Den α)}, gs.map (· a) = gs.map (· a') →
                    Forall2 (AgreeExcept h) (gs.map fun f => setB a b (f a))
                      (gs.map fun f => setB a' b (f a')) := by
                  intro gs hgs'
                  induction gs with
                  | nil => exact .nil
                  | cons g rest ih' =>
                    simp only [List.map_cons, List.cons.injEq] at hgs' ⊢
                    rw [hgs'.1]; exact .cons hab.setB_ne (ih' hgs'.2)
                exact aux hall) hxy, ?_⟩
            intro x hx
            obtain ⟨a, ha', hxa⟩ := List.mem_flatMap.mp hx
            split at hxa
            · simp only [List.mem_singleton] at hxa; subst hxa
              exact histCovered_setB_ne hne (hcov a ha')
            · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hxa
              exact histCovered_setB_ne hne (hcov a ha')
      | lit _ | binding _ | property _ _ _ | binary _ _ _ | stringPredicate _ _ _
      | not _ | isNull _ | isNotNull _ | call _ _ | caseWhen _ _ =>
        cases outer with
        | true => simp [eval, EvalRel]
        | false =>
          simp only [eval]
          cases hdf : denote (α := α) _ with
          | none => simp [EvalRel]
          | some f =>
            simp only [Bind.bind, Option.bind_some]
            cases h1 : eval G input r₁ <;> cases h2 : eval G (stripHistoryNode h input) r₂
            · simp [EvalRel]
            · simp [EvalRel, h1, h2] at ih
            · simp [EvalRel, h1, h2] at ih
            · rename_i rs₁ rs₂
              simp only [EvalRel, h1, h2] at ih
              obtain ⟨hxy, hcov⟩ := ih
              simp only [Bind.bind, Option.bind_some, Option.pure_def, EvalRel]
              refine ⟨Forall2.flatMap_eq (fun a b' hab => by
                rw [denote_agreeExcept _ hnr hdf hab]
                exact Forall2.of_map (fun _ _ => hab.setB_ne)) hxy, ?_⟩
              intro x hx
              obtain ⟨a, ha', hxa⟩ := List.mem_flatMap.mp hx
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp hxa
              exact histCovered_setB_ne hne (hcov a ha')
    · cases hbody
  | .graphAggregate .., _, ha, _, _, _, _ | .graphQuantifier .., _, ha, _, _, _, _ => by
    cases ha
  | .graphReturn _ _ _, _, ha, _, _, _, _ | .graphUnion _ _ _ _, _, ha, _, _, _, _
  | .tableScan .., _, ha, _, _, _, _ | .streamDedup .., _, ha, _, _, _, _
  | .streamTemporalJoin .., _, ha, _, _, _, _ | .streamIntervalJoin .., _, ha, _, _, _, _
  | .streamJoin .., _, ha, _, _, _, _ | .streamWindowAgg .., _, ha, _, _, _, _
  | .streamTopN .., _, ha, _, _, _, _ | .streamMatchRecognize .., _, ha, _, _, _, _ => by
    simp [analyzeElideHistory] at ha

private theorem runReturn_elideOneHistory (G : PGraph α) (fields : List String) (h : String)
    (input : GraphIR.Node) :
    runReturn G (.graphReturn fields .rowSet (elideOneHistory fields h input)) =
    runReturn G (.graphReturn fields .rowSet input) := by
  unfold elideOneHistory
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hcond
    obtain ⟨hnf, seen, hseen⟩ := hcond
    have hnf' : h ∉ fields := fun hm => by rw [List.contains_iff_mem.mpr hm] at hnf; cases hnf
    have hrel := eval_stripHistoryNode G h input hseen (AgreeExcept.refl h emptyRow) (histCovered_null rfl)
    simp only [runReturn]
    cases h1 : eval G input emptyRow <;> cases h2 : eval G (stripHistoryNode h input) emptyRow
    · rfl
    · simp [EvalRel, h1, h2] at hrel
    · simp [EvalRel, h1, h2] at hrel
    · rename_i xs ys
      simp only [EvalRel, h1, h2] at hrel
      simp only [Option.map, Option.some.injEq, Prod.mk.injEq, true_and]
      exact (Forall2.map_eq (fun a b hab =>
        List.map_congr_left fun f hf =>
          congrArg (f, ·) (hab f (fun heq => hnf' (heq ▸ hf)))) hrel.1).symm
  · rfl

private theorem runQuery_elideDisjointHistoryQuery (G : PGraph α) :
    ∀ n : GraphIR.Node, runQuery G (elideDisjointHistoryQuery n) = runQuery G n
  | .graphReturn fields .rowSet input => by
    simp only [elideDisjointHistoryQuery, runQuery]
    have hfold : ∀ (hs : List String) (acc : GraphIR.Node),
        runReturn G (.graphReturn fields .rowSet (hs.foldl (fun a h => elideOneHistory fields h a) acc)) =
        runReturn G (.graphReturn fields .rowSet acc) := by
      intro hs
      induction hs with
      | nil => intro _; rfl
      | cons h rest ih =>
        intro acc
        rw [List.foldl_cons, ih, runReturn_elideOneHistory]
    exact hfold _ input
  | .graphReturn fields .traverserStream input => rfl
  | .graphReturn fields .rdfGraph input => rfl
  | .graphReturn fields .boolean input => rfl
  | .graphUnion all .byPosition l r => by
    simp only [elideDisjointHistoryQuery, runQuery,
      runQuery_elideDisjointHistoryQuery G l, runQuery_elideDisjointHistoryQuery G r]
  | .graphUnion all .byVariableName l r => rfl
  | .graphNodeScan .. | .graphOneRow | .graphCorrelate .. | .graphExpand ..
  | .graphFilter .. | .graphProject .. | .graphApply .. | .graphDistinct ..
  | .graphSort .. | .graphSlice .. | .graphAggregate .. | .graphCollect ..
  | .graphUnwind .. | .graphQuantifier ..
  | .tableScan .. | .streamDedup .. | .streamTemporalJoin .. | .streamIntervalJoin ..
  | .streamJoin .. | .streamWindowAgg .. | .streamTopN .. | .streamMatchRecognize .. => rfl

/-- **`elideDisjointHistory_sound`**: eliding disjoint-type match histories preserves
exact `CypherLean.run` semantics (rows, multiplicities, and order) on every property graph. -/
theorem elideDisjointHistory_sound (G : PGraph α) (plan : GraphIR.Plan) :
    CypherLean.run G (elideDisjointHistory plan) = CypherLean.run G plan := by
  simp only [CypherLean.run, elideDisjointHistory, runQuery_elideDisjointHistoryQuery]

end ElideSound

end CypherLean.Optimize

/-! ============================================================================
    Pass 2: Executable SQL Unused `LEFT JOIN` Elimination
    ============================================================================ -/

namespace CypherLean.Sql

open CypherLean

/-- Schema-level uniqueness assumptions on database tables: each `(t, cs)` in
`uniqueKeys` satisfies `UniqueKeyOn (db t) cs`. -/
def HasUniqueKeys {α : Type} (db : Tables α) (uniqueKeys : List (String × List String)) : Prop :=
  ∀ t cs, (t, cs) ∈ uniqueKeys → UniqueKeyOn (db t) cs

/-- Uniqueness constraints implied unconditionally by `ValidDb m db`:
node table primary keys (`m.nodes`) and edge table ID keys (`m.edges`). -/
def mappingUniqueKeys (m : Mapping) : List (String × List String) :=
  (m.nodes.map fun nm => (nm.table, nm.key)) ++ (m.edges.map fun em => (em.table, em.id))

private theorem uniqueKeyOn_of_pairwise {α : Type} {rows : List (Row α)} {cols : List String}
    (hp : rows.Pairwise fun r s => cols.map r ≠ cols.map s) :
    UniqueKeyOn rows cols := by
  unfold UniqueKeyOn rowKey
  rw [List.Nodup, List.pairwise_map]
  exact hp

/-- `ValidDb m db` implies `HasUniqueKeys db (mappingUniqueKeys m)` with zero extra assumptions. -/
theorem hasUniqueKeys_of_validDb {α : Type} {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) : HasUniqueKeys db (mappingUniqueKeys m) := by
  intro t cs hmem
  simp only [mappingUniqueKeys, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨nm, hnm, heq⟩ | ⟨em, hem, heq⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact uniqueKeyOn_of_pairwise (hv.1 nm hnm).2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact uniqueKeyOn_of_pairwise (hv.2 em hem).2.1

/-- Flatten top-level `AND` conjunctions into a list of conjuncts. -/
def flattenAnd : Expr → List Expr
  | .and a b => flattenAnd a ++ flattenAnd b
  | e => [e]

private def scopedEqArg (lvl pos w : Nat) (col : String) : Expr → Expr → Option Expr
  | .col l p c, e =>
    if l == lvl && p == pos && c == col && e.scoped lvl w lvl then some e else none
  | _, _ => none

/-- Find an expression in the retained prefix that is equated to the requested column. -/
def findScopedEq (lvl pos w : Nat) (col : String) (cs : List Expr) : Option Expr :=
  cs.findSome? fun
    | .cmp .eq a b => scopedEqArg lvl pos w col a b <|> scopedEqArg lvl pos w col b a
    | _ => none

/-- Find a column `ec` at `(lvl, srcPos)` equated to `.col lvl tgtPos col` in `cs`. -/
def findColEq (lvl srcPos tgtPos : Nat) (col : String) (cs : List Expr) : Option String :=
  cs.findSome? fun
    | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) =>
      if l1 == lvl && p1 == srcPos && l2 == lvl && p2 == tgtPos && c2 == col then some c1
      else if l2 == lvl && p2 == srcPos && l1 == lvl && p1 == tgtPos && c1 == col then some c2
      else none
    | _ => none

/-- Check whether `on` enforces `AtMostOneMatch` for `LEFT JOIN is ON on` appended at
position `w` of level `lvl`, given `uniqueKeys`:
- Single-table `LEFT JOIN [.table tbl] ON on`: some `(tbl, keyCols) ∈ uniqueKeys` has
  every `c ∈ keyCols` equated to a `pre`-scoped expression.
- Two-table `LEFT JOIN [.table edgeTbl, .table tgtTbl] ON on`: some `(edgeTbl, srcCols) ∈ uniqueKeys`
  has every `sc ∈ srcCols` equated to a `pre`-scoped expression, and some `(tgtTbl, tgtKey) ∈ uniqueKeys`
  has every `tc ∈ tgtKey` equated to a column of `edgeTbl` (position `w`). -/
def leftJoinAtMostOneCheck (uniqueKeys : List (String × List String)) (lvl w : Nat)
    (is : List Item) (on : Expr) : Bool :=
  let cs := flattenAnd on
  match is with
  | [.table tbl] =>
    uniqueKeys.any fun (t, keyCols) =>
      t == tbl && (keyCols.mapM (findScopedEq lvl w w · cs)).isSome
  | [.table edgeTbl, .table tgtTbl] =>
    uniqueKeys.any fun (et, srcCols) =>
      et == edgeTbl && (srcCols.mapM (findScopedEq lvl w w · cs)).isSome &&
      uniqueKeys.any fun (tt, tgtKey) =>
        tt == tgtTbl && (tgtKey.mapM (findColEq lvl w (w + 1) · cs)).isSome
  | _ => false

/-- Split a non-empty list into `(init, last)`. -/
def splitLast? : List From → Option (List From × From)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
    match splitLast? (y :: rest) with
    | some (pre, last) => some (x :: pre, last)
    | none => none

private theorem splitLast?_spec : ∀ {fs pre : List From} {last : From},
    splitLast? fs = some (pre, last) → fs = pre ++ [last]
  | [], _, _, h => by simp [splitLast?] at h
  | [x], pre, last, h => by
    simp only [splitLast?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | x :: y :: rest, pre, last, h => by
    simp only [splitLast?] at h
    cases hs : splitLast? (y :: rest) with
    | none => simp [hs] at h
    | some p =>
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.cons_append, List.cons.injEq, true_and]
      exact splitLast?_spec hs

/-- Check whether an optional `GROUP BY` list is scoped to `(lvl, w)`. -/
def optGroupScoped (lvl w : Nat) : Option (List Expr) → Bool
  | none => true
  | some ks => exprsScoped lvl w lvl ks

/-- Drop one trailing unused `LEFT JOIN` from a `Select` at scope level `lvl`. -/
def optionalElimStep (uniqueKeys : List (String × List String)) (lvl : Nat) : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    match splitLast? froms with
    | some (pre, .leftJoin is on) =>
      let w := width pre
      if exprsScoped lvl w lvl filter &&
         exprsScoped lvl w lvl (items.map Prod.fst) &&
         optGroupScoped lvl w grp &&
         leftJoinAtMostOneCheck uniqueKeys lvl w is on then
        some (.mk d items pre filter grp ord off lim)
      else none
    | _ => none
  | .unionAll .. => none

/-- Iteratively drop all trailing unused `LEFT JOIN`s from a `Select`. -/
def optionalElimLoop (uniqueKeys : List (String × List String)) (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match optionalElimStep uniqueKeys lvl q with
    | some q' => optionalElimLoop uniqueKeys lvl n q'
    | none => q

def optionalElimOnSelect (uniqueKeys : List (String × List String)) (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => optionalElimLoop uniqueKeys lvl froms.length q
  | q => q

/-- **Pass 2:** Executable SQL unused `LEFT JOIN` elimination parameterized by `uniqueKeys`. -/
def optionalElimSql (uniqueKeys : List (String × List String)) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (optionalElimOnSelect uniqueKeys) 0

/-- **Pass 2 (`ValidDb`-only specialization):** Unused `LEFT JOIN` elimination using
node primary keys and edge IDs from `m` with zero extra hypotheses beyond `ValidDb m db`. -/
def optionalElimForMapping (m : Mapping) (q : Query) : Query :=
  optionalElimSql (mappingUniqueKeys m) q

private theorem optionalElimStep_outputNames (uniqueKeys : List (String × List String)) (lvl : Nat) :
    ∀ {q q' : Select}, optionalElimStep uniqueKeys lvl q = some q' → q'.outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [optionalElimStep] at h
    cases hs : splitLast? froms with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨pre, last⟩
      cases last with
      | item _ => simp [hs] at h
      | leftJoin is on =>
        simp only [hs] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
  | .unionAll .., _, h => by simp [optionalElimStep] at h

private theorem optionalElimLoop_outputNames (uniqueKeys : List (String × List String)) (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (optionalElimLoop uniqueKeys lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold optionalElimLoop
    cases h : optionalElimStep uniqueKeys lvl q with
    | none => rfl
    | some q' =>
      rw [optionalElimLoop_outputNames uniqueKeys lvl n q', optionalElimStep_outputNames uniqueKeys lvl h]

theorem optionalElimSql_outputNames (uniqueKeys : List (String × List String)) (q : Query) :
    (optionalElimSql uniqueKeys q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact optionalElimLoop_outputNames uniqueKeys lvl froms.length _
    | unionAll _ _ _ => rfl) 0 q

theorem optionalElimForMapping_outputNames (m : Mapping) (q : Query) :
    (optionalElimForMapping m q).outputNames = q.outputNames :=
  optionalElimSql_outputNames (mappingUniqueKeys m) q

/-! ### Soundness proof for Pass 2 -/

section OptionalElimSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem isTrue_andCell_eq' (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [andCell, isTrue, truthOf, boolCell]
  cases ha : a.bind Scalar.truth <;> cases hb : b.bind Scalar.truth
  · rfl
  · rename_i bb; cases bb <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba; cases ba <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba bb; cases ba <;> cases bb <;> simp [and3, Scalar.truth_ofBool]

private theorem flattenAnd_sound (db : Tables α) (T : Stack α) :
    ∀ (e : Expr), isTrue (evalExpr db T [] e) = true →
      ∀ c ∈ flattenAnd e, isTrue (evalExpr db T [] c) = true
  | .and a b, h, c, hc => by
    simp only [evalExpr, isTrue_andCell_eq', Bool.and_eq_true] at h
    simp only [flattenAnd, List.mem_append] at hc
    rcases hc with ha | hb
    · exact flattenAnd_sound db T a h.1 c ha
    · exact flattenAnd_sound db T b h.2 c hb
  | .col .., h, c, hc | .lit _, h, c, hc | .cmp .., h, c, hc | .arith .., h, c, hc
  | .or .., h, c, hc | .not _, h, c, hc | .isNull _, h, c, hc | .isNotNull _, h, c, hc
  | .caseWhen .., h, c, hc | .size _, h, c, hc | .abs _, h, c, hc | .strPred .., h, c, hc
  | .fn .., h, c, hc | .countStar, h, c, hc | .agg .., h, c, hc | .exists _, h, c, hc
  | .sub _, h, c, hc | .array _, h, c, hc => by
    simp only [flattenAnd, List.mem_singleton] at hc; subst hc; exact h

private theorem filter_length_le_of_imp' {β : Type} {p q : β → Bool} :
    ∀ {xs : List β}, (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: rest, h => by
    simp only [List.filter_cons]
    have hrest := filter_length_le_of_imp' (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · have hq : q x = true := h x (List.mem_cons_self ..) hp
      simp only [hp, hq, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ hrest
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : q x = true
      · simp only [hq, ↓reduceIte, List.length_cons]; omega
      · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]; exact hrest

private theorem findScopedEq_sound {db : Tables α} {S : Stack α} {lv ext : Level α}
    {pos w : Nat} {col : String} {cs : List Expr} {e : Expr} {r : Row α}
    (hfind : findScopedEq S.length pos w col cs = some e)
    (hw : w ≤ lv.length)
    (hpos : (lv ++ ext)[pos]? = some r)
    (hcs : ∀ c ∈ cs, isTrue (evalExpr db (S ++ [lv ++ ext]) [] c) = true) :
    r col = evalExpr db (S ++ [lv]) [] e := by
  obtain ⟨c, hc_mem, hc_eq⟩ := findSome?_some hfind
  have htrue := hcs c hc_mem
  have hgetS : (S ++ [lv ++ ext])[S.length]? = some (lv ++ ext) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  have haux : ∀ (l p : Nat) (c' : String) (other : Expr),
      isTrue (cmpCell .eq (evalExpr db (S ++ [lv ++ ext]) [] (.col l p c'))
        (evalExpr db (S ++ [lv ++ ext]) [] other)) = true →
      (l == S.length && p == pos && c' == col && other.scoped S.length w S.length) = true →
      r col = evalExpr db (S ++ [lv]) [] other := by
    intro l p c' other ht hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hsc⟩ := hcond
    simp only [evalExpr, lookupCol, hgetS, hpos] at ht
    obtain ⟨v, hv1, hv2⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht
    rw [hv1, ← hv2, evalExpr_grow db S lv ext w hw other hsc]
  have harg : ∀ a b, scopedEqArg S.length pos w col a b = some e →
      isTrue (cmpCell .eq (evalExpr db (S ++ [lv ++ ext]) [] a)
        (evalExpr db (S ++ [lv ++ ext]) [] b)) = true →
      r col = evalExpr db (S ++ [lv]) [] e := by
    intro a b ha ht
    cases a <;> simp only [scopedEqArg] at ha <;> try contradiction
    split at ha
    · rename_i hcond
      simp only [Option.some.injEq] at ha
      subst e
      exact haux _ _ _ b ht hcond
    · cases ha
  cases c with
  | cmp op a b =>
    cases op with
    | eq =>
      change (scopedEqArg S.length pos w col a b <|>
        scopedEqArg S.length pos w col b a) = some e at hc_eq
      rw [evalExpr] at htrue
      cases h : scopedEqArg S.length pos w col a b with
      | none =>
        rw [cmpCell_eq_comm] at htrue
        rw [h] at hc_eq
        exact harg b a hc_eq htrue
      | some x =>
        rw [h] at hc_eq
        change some x = some e at hc_eq
        cases hc_eq
        exact harg a b h htrue
    | ne | lt | le | gt | ge => cases hc_eq
  | _ => cases hc_eq

private theorem findScopedEq_mapM_sound {db : Tables α} {S : Stack α} {lv ext : Level α}
    {pos w : Nat} {cs : List Expr} {r : Row α}
    (hw : w ≤ lv.length)
    (hpos : (lv ++ ext)[pos]? = some r)
    (hcs : ∀ c ∈ cs, isTrue (evalExpr db (S ++ [lv ++ ext]) [] c) = true) :
    ∀ {cols : List String} {es : List Expr},
      cols.mapM (findScopedEq S.length pos w · cs) = some es →
      rowKey cols r = es.map (evalExpr db (S ++ [lv]) [])
  | [], _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm; rfl
  | c :: rest, _, hm => by
    simp only [List.mapM_cons, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨e, he, es', hes', rfl⟩ := hm
    simp only [rowKey, List.map_cons, List.cons.injEq]
    exact ⟨findScopedEq_sound he hw hpos hcs, findScopedEq_mapM_sound hw hpos hcs hes'⟩

private theorem findColEq_sound {db : Tables α} {S : Stack α} {lv' : Level α}
    {srcPos tgtPos : Nat} {col ec : String} {cs : List Expr} {er tr : Row α}
    (hfind : findColEq S.length srcPos tgtPos col cs = some ec)
    (hsrc : lv'[srcPos]? = some er)
    (htgt : lv'[tgtPos]? = some tr)
    (hcs : ∀ c ∈ cs, isTrue (evalExpr db (S ++ [lv']) [] c) = true) :
    tr col = er ec := by
  obtain ⟨c, hc_mem, hc_eq⟩ := findSome?_some hfind
  have htrue := hcs c hc_mem
  have hgetS : (S ++ [lv'])[S.length]? = some lv' := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  cases c with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | col l1 p1 c1 =>
        cases b with
        | col l2 p2 c2 =>
          dsimp only at hc_eq
          split at hc_eq
          · rename_i hcond
            simp only [Option.some.injEq] at hc_eq; subst hc_eq
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
            simp only [evalExpr, lookupCol, hgetS, hsrc, htgt] at htrue
            obtain ⟨v, hv1, hv2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
            rw [hv1, hv2]
          · split at hc_eq
            · rename_i hcond
              simp only [Option.some.injEq] at hc_eq; subst hc_eq
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
              simp only [evalExpr, lookupCol, hgetS, hsrc, htgt] at htrue
              obtain ⟨v, hv1, hv2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
              rw [hv1, hv2]
            · cases hc_eq
        | _ => cases hc_eq
      | _ => cases hc_eq
    | ne | lt | le | gt | ge => cases hc_eq
  | _ => cases hc_eq

private theorem findColEq_mapM_sound {db : Tables α} {S : Stack α} {lv' : Level α}
    {srcPos tgtPos : Nat} {cs : List Expr} {er tr : Row α}
    (hsrc : lv'[srcPos]? = some er)
    (htgt : lv'[tgtPos]? = some tr)
    (hcs : ∀ c ∈ cs, isTrue (evalExpr db (S ++ [lv']) [] c) = true) :
    ∀ {tgtCols edgeCols : List String},
      tgtCols.mapM (findColEq S.length srcPos tgtPos · cs) = some edgeCols →
      rowKey tgtCols tr = rowKey edgeCols er
  | [], _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm; rfl
  | c :: rest, _, hm => by
    simp only [List.mapM_cons, Bind.bind, optBind_some, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨ec, hec, ecs', hecs', rfl⟩ := hm
    simp only [rowKey, List.map_cons, List.cons.injEq]
    exact ⟨findColEq_sound hec hsrc htgt hcs, findColEq_mapM_sound hsrc htgt hcs hecs'⟩

private theorem filter_map_eq {β γ : Type} (f : β → γ) (p : γ → Bool) (xs : List β) :
    (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => by_cases h : p (f x) <;> simp [List.filter_cons, h, ih]

private theorem atMostOneMatch_of_check {db : Tables α}
    {uniqueKeys : List (String × List String)} (huk : HasUniqueKeys db uniqueKeys)
    (S : Stack α) (pre : List From) (is : List Item) (on : Expr)
    (hchk : leftJoinAtMostOneCheck uniqueKeys S.length (width pre) is on = true) :
    AtMostOneMatch db S is on pre := by
  intro lv hlv
  have hlv_len : lv.length = width pre := by
    simpa using evalFroms_width_eq db S pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
  unfold leftJoinAtMostOneCheck at hchk
  cases is with
  | nil => simp at hchk
  | cons it1 rest1 =>
    cases it1 with
    | table tbl1 =>
      cases rest1 with
      | nil =>
        -- Single-table LEFT JOIN [.table tbl1] ON on
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hchk
        obtain ⟨⟨t, keyCols⟩, hmem, rfl, es, hes⟩ := hchk
        have huniq : UniqueKeyOn (db t) keyCols := huk t keyCols hmem
        simp only [crossItems, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          filter_map_eq, List.length_map]
        let k := es.map (evalExpr db (S ++ [lv]) [])
        have hle1 : ((db t).filter (fun r => isTrue (evalExpr db (S ++ [lv ++ [r]]) [] on))).length ≤
            ((db t).filter (fun r => decide (rowKey keyCols r = k))).length := by
          apply filter_length_le_of_imp'
          intro r _ hon
          have hcs := flattenAnd_sound db (S ++ [lv ++ [r]]) on hon
          have hpos : (lv ++ [r])[width pre]? = some r := by
            rw [List.getElem?_append_right (by omega), show width pre - lv.length = 0 by omega]; simp
          have hkey := findScopedEq_mapM_sound (Nat.le_of_eq hlv_len.symm) hpos hcs hes
          simp [k, hkey]
        exact Nat.le_trans hle1 (filter_length_le_one_of_uniqueKey huniq k)
      | cons it2 rest2 =>
        cases it2 with
        | table tbl2 =>
          cases rest2 with
          | nil =>
            -- Two-table LEFT JOIN [.table tbl1, .table tbl2] ON on
            simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hchk
            obtain ⟨⟨et, srcCols⟩, het_mem, ⟨rfl, es, hes⟩, ⟨tt, tgtKey⟩, htt_mem, rfl, edgeTgtCols, hetc⟩ := hchk
            have hedge : UniqueKeyOn (db et) srcCols := huk et srcCols het_mem
            have htgt : UniqueKeyOn (db tt) tgtKey := huk tt tgtKey htt_mem
            let sk := es.map (evalExpr db (S ++ [lv]) [])
            have hcross : crossItems db S [.table et, .table tt] [lv] =
                (db et).flatMap (fun e => (db tt).map fun t => lv ++ [e, t]) := by
              simp only [crossItems, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.flatMap_map, List.append_assoc, List.cons_append, List.nil_append]
            rw [hcross, List.filter_flatMap]
            have hstep : ∀ (ers : List (Row α)),
                (ers.flatMap fun e => ((db tt).map fun t => lv ++ [e, t]).filter
                  (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))).length ≤
                ((ers.filter fun e => decide (rowKey srcCols e = sk)).flatMap fun e =>
                  ((db tt).filter fun t => decide (rowKey tgtKey t = rowKey edgeTgtCols e)).map
                    fun t => (e, t)).length := by
              intro ers
              induction ers with
              | nil => simp
              | cons e rest ih =>
                rw [List.flatMap_cons, List.length_append, List.filter_cons, filter_map_eq, List.length_map]
                by_cases hsk : rowKey srcCols e = sk
                · simp only [hsk, decide_true, ↓reduceIte, List.flatMap_cons, List.length_append, List.length_map]
                  have hle_t : ((db tt).filter (fun t => isTrue (evalExpr db (S ++ [lv ++ [e, t]]) [] on))).length ≤
                      ((db tt).filter (fun t => decide (rowKey tgtKey t = rowKey edgeTgtCols e))).length := by
                    apply filter_length_le_of_imp'
                    intro t _ hon
                    have hcs := flattenAnd_sound db (S ++ [lv ++ [e, t]]) on hon
                    have hposE : (lv ++ [e, t])[width pre]? = some e := by
                      rw [List.getElem?_append_right (by omega), show width pre - lv.length = 0 by omega]; simp
                    have hposT : (lv ++ [e, t])[width pre + 1]? = some t := by
                      rw [List.getElem?_append_right (by omega), show width pre + 1 - lv.length = 1 by omega]; simp
                    have hkt := findColEq_mapM_sound hposE hposT hcs hetc
                    simp [hkt]
                  exact Nat.add_le_add hle_t ih
                · simp only [decide_eq_false hsk, Bool.false_eq_true, ↓reduceIte]
                  have hzero : ((db tt).filter (fun t => isTrue (evalExpr db (S ++ [lv ++ [e, t]]) [] on))).length = 0 := by
                    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                    intro t _
                    cases hon : isTrue (evalExpr db (S ++ [lv ++ [e, t]]) [] on) with
                    | false => simp
                    | true =>
                      exfalso
                      have hcs := flattenAnd_sound db (S ++ [lv ++ [e, t]]) on hon
                      have hposE : (lv ++ [e, t])[width pre]? = some e := by
                        rw [List.getElem?_append_right (by omega), show width pre - lv.length = 0 by omega]; simp
                      have heq := findScopedEq_mapM_sound (Nat.le_of_eq hlv_len.symm) hposE hcs hes
                      exact hsk heq
                  rw [hzero, Nat.zero_add]
                  exact ih
            exact Nat.le_trans (hstep (db et))
              (cardAtMostOne_of_uniqueKeys (db et) (db tt) srcCols edgeTgtCols tgtKey hedge htgt sk)
          | cons _ _ => simp at hchk
        | _ => simp at hchk
    | _ => simp at hchk

private theorem optionalElimStep_sound {db : Tables α}
    {uniqueKeys : List (String × List String)} (huk : HasUniqueKeys db uniqueKeys)
    (S : Stack α) :
    ∀ {q q' : Select}, optionalElimStep uniqueKeys S.length q = some q' →
      evalSelect db S q' = evalSelect db S q
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [optionalElimStep] at h
    cases hs : splitLast? froms with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨pre, last⟩
      cases last with
      | item _ => simp [hs] at h
      | leftJoin is on =>
        simp only [hs] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨⟨hfilt, hitems⟩, hgrp⟩, hchk⟩ := hcond
          have hfroms := splitLast?_spec hs
          subst hfroms
          have hcard := atMostOneMatch_of_check huk S pre is on hchk
          cases grp with
          | none =>
            exact (evalSelect_drop_unused_leftJoin db S d items pre is on filter none ord off lim
              hcard hfilt hitems trivial).symm
          | some ks =>
            exact (evalSelect_drop_unused_leftJoin db S d items pre is on filter (some ks) ord off lim
              hcard hfilt hitems (by simpa [optGroupScoped] using hgrp)).symm
        · cases h
  | .unionAll .., _, h => by simp [optionalElimStep] at h

private theorem optionalElimLoop_sound {db : Tables α}
    {uniqueKeys : List (String × List String)} (huk : HasUniqueKeys db uniqueKeys)
    (S : Stack α) :
    ∀ (n : Nat) (q : Select), evalSelect db S (optionalElimLoop uniqueKeys S.length n q) = evalSelect db S q
  | 0, _ => rfl
  | n + 1, q => by
    unfold optionalElimLoop
    cases h : optionalElimStep uniqueKeys S.length q with
    | none => rfl
    | some q' =>
      rw [optionalElimLoop_sound huk S n q', optionalElimStep_sound huk S h]

/-- **`optionalElimSql_sound`**: dropping unused unique-key `LEFT JOIN`s preserves
exact `evalQuery db` semantics (rows, multiplicities, and order). -/
theorem optionalElimSql_sound {db : Tables α}
    {uniqueKeys : List (String × List String)} (huk : HasUniqueKeys db uniqueKeys)
    (q : Query) :
    evalQuery db (optionalElimSql uniqueKeys q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => by
      cases q with
      | mk _ _ froms _ _ _ _ _ => exact optionalElimLoop_sound huk S froms.length _
      | unionAll _ _ _ => rfl) [] q

/-- **`optionalElimForMapping_sound`**: `ValidDb`-only specialization preserving
exact `evalQuery db` semantics with zero extra database assumptions. -/
theorem optionalElimForMapping_sound {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (q : Query) :
    evalQuery db (optionalElimForMapping m q) = evalQuery db q :=
  optionalElimSql_sound (hasUniqueKeys_of_validDb hv) q

end OptionalElimSound

/-! ### Checked wrapper matching `Pipeline.lean` -/

def checkedQuery (m : Mapping) (original candidate : Query) : Query :=
  match checkOutput m candidate with
  | .ok () => candidate
  | .error _ => original

theorem checkedQuery_preserves {m : Mapping} {q candidate : Query} (f : Query → β)
    (h : f candidate = f q) : f (checkedQuery m q candidate) = f q := by
  unfold checkedQuery
  split
  · exact h
  · rfl

theorem ResultContract_checkedQuery {m : Mapping} {q candidate : Query}
    (h : ResultContract m q) : ResultContract m (checkedQuery m q candidate) := by
  unfold checkedQuery
  split
  · exact checkOutput_sound _ (by assumption)
  · exact h

/-- Checked `ValidDb`-only unused `LEFT JOIN` elimination preserving `ResultContract m`. -/
def optionalElimChecked (m : Mapping) (q : Query) : Query :=
  checkedQuery m q (optionalElimForMapping m q)

theorem optionalElimChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (q : Query) :
    evalQuery db (optionalElimChecked m q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (optionalElimForMapping_sound hv q)

theorem optionalElimChecked_outputNames (m : Mapping) (q : Query) :
    (optionalElimChecked m q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (optionalElimForMapping_outputNames m q)

theorem ResultContract_optionalElimChecked {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (optionalElimChecked m q) :=
  ResultContract_checkedQuery h

/-- Checked unused `LEFT JOIN` elimination with explicit `uniqueKeys` preserving `ResultContract m`. -/
def optionalElimSqlChecked (m : Mapping) (uniqueKeys : List (String × List String)) (q : Query) : Query :=
  checkedQuery m q (optionalElimSql uniqueKeys q)

theorem optionalElimSqlChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (uniqueKeys : List (String × List String))
    (huk : HasUniqueKeys db uniqueKeys) (q : Query) :
    evalQuery db (optionalElimSqlChecked m uniqueKeys q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (optionalElimSql_sound huk q)

theorem optionalElimSqlChecked_outputNames (m : Mapping)
    (uniqueKeys : List (String × List String)) (q : Query) :
    (optionalElimSqlChecked m uniqueKeys q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (optionalElimSql_outputNames uniqueKeys q)

theorem ResultContract_optionalElimSqlChecked {m : Mapping}
    {uniqueKeys : List (String × List String)} {q : Query} (h : ResultContract m q) :
    ResultContract m (optionalElimSqlChecked m uniqueKeys q) :=
  ResultContract_checkedQuery h

/-! ============================================================================
    Pass 3: Executable SQL Non-Chainable Recursive Trail Reduction
    ============================================================================ -/

/-- A recursive trail named by `(edgeTable, near, far, targetTable, targetKey)`. -/
abbrev ChainSpec := String × List String × List String × String × List String

/-- Database-level non-chainability assumption for a list of
`(edgeTable, near, far, targetTable, targetKey)` tuples: no target row reached by
an edge starts another edge (`Optimize.Chainless`). -/
def HasNonChainable {α : Type} [DecidableEq α] (db : Tables α)
    (nc : List ChainSpec) : Prop :=
  ∀ et near far tt tk, (et, near, far, tt, tk) ∈ nc →
    Optimize.Chainless (db et) (db tt) near far tk

theorem hasNonChainable_nil {α : Type} [DecidableEq α] (db : Tables α) :
    HasNonChainable db [] := fun _ _ _ _ _ h => by cases h

/-- Syntactic or schema-declared non-chainability check:
either `near` and `tk` have different arities (always non-chainable on every database),
or `(et, near, far, tt, tk)` is listed in `nc`. -/
def isNonChainableCheck (nc : List ChainSpec)
    (et : String) (near far : List String) (tt : String) (tk : List String) : Bool :=
  near.length != tk.length || nc.contains (et, near, far, tt, tk)

/-- Non-recursive empty derived table matching `recTrail`'s `"t." ++ c` schema. -/
def emptyRecTrailItem (tt : String) (tc : List String) (lvl : Nat) : Item :=
  .derived (.mk false (tc.map fun c => (.col lvl 0 c, "t." ++ c))
    [.item (.table tt)] [.lit (.bool false)] none [] 0 none)

/-- Non-recursive empty derived table matching `magicRecTrail`'s `"__mk*"` + `"t." ++ c` schema. -/
def emptyMagicRecTrailItem (tt : String) (tk tc : List String) (lvl : Nat) : Item :=
  let mkItems := (List.range tk.length).map fun i => (Expr.lit .null, "__mk" ++ toString i)
  let tItems := tc.map fun c => (Expr.col lvl 0 c, "t." ++ c)
  .derived (.mk false (mkItems ++ tItems) [.item (.table tt)] [.lit (.bool false)] none [] 0 none)

/-- Pairwise equality predicates `a_i = b_i`. -/
def mkEqPreds : List Expr → List Expr → List Expr
  | a :: as, b :: bs => .cmp .eq a b :: mkEqPreds as bs
  | _, _ => []

/-- Non-recursive 1-hop `Select` equivalent to `recTrailStep ... 1` at inner level `lvl + 1`. -/
def oneHopTrailSelect (et : String) (near far : List String)
    (tt : String) (tk tc : List String) (sk : List Expr) (lvl : Nat) : Select :=
  let innerLvl := lvl + 1
  let edgeCols := near.map (Expr.col innerLvl 0)
  let farCols := far.map (Expr.col innerLvl 0)
  let tgtKeyCols := tk.map (Expr.col innerLvl 1)
  .mk false (tc.map fun c => (.col innerLvl 1 c, "t." ++ c))
    [.item (.table et), .item (.table tt)]
    (mkEqPreds sk edgeCols ++ mkEqPreds farCols tgtKeyCols)
    none [] 0 none

/-- Non-recursive 0-hop `Select` projecting `srcCols` when every `srcKey` column is non-NULL. -/
def zeroHopTrailSelect (sk : List Expr) (sc : List (String × Expr)) : Select :=
  .mk false (sc.map fun p => (p.2, p.1)) [] (sk.map Expr.isNotNull) none [] 0 none

/-- Item-level non-chainable reduction for empty-result recursive trails (`minDepth ≥ 2` or
empty `srcKey`). Preserves `evalItem` identically without needing outer column checks. -/
def reduceEmptyRecTrailItem (nc : List ChainSpec)
    (lvl : Nat) : Item → Item
  | it@(.recTrail et near far _ tt tk tc minD sk _ _ _) =>
    if sk.isEmpty || (decide (2 ≤ minD) && isNonChainableCheck nc et near far tt tk) then
      emptyRecTrailItem tt tc lvl
    else it
  | it@(.magicRecTrail _ et near far _ tt tk tc minD _) =>
    if decide (2 ≤ minD) && isNonChainableCheck nc et near far tt tk then
      emptyMagicRecTrailItem tt tk tc lvl
    else it
  | it => it

/-- Predicate checking that every column reference to `(lvl, pos)` only reads columns in `allowed`. -/
abbrev onlyColsPred (lvl pos : Nat) (allowed : List String) (l p : Nat) (c : String) : Bool :=
  !(l == lvl && p == pos) || allowed.contains c

/-- Check whether `e` only references query levels strictly below `bound` (outside `LATERAL`). -/
abbrev exprsBelowLevel (bound : Nat) (es : List Expr) : Bool :=
  exprsAllCols none (fun l _ _ => l < bound) 0 es

abbrev namedExprsFlatBelowLevel (bound : Nat) (sc : List (String × Expr)) : Bool :=
  sc.all fun p => p.2.flatAll .reject (fun l _ _ => l < bound)

/-- Find and reduce one non-chainable `minDepth = 0` or `minDepth = 1` `.recTrail`
FROM item inside a `Select` at scope level `lvl`. -/
def findRecTrailReduce (nc : List ChainSpec) (lvl : Nat)
    (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr)) :
    List From → List From → Option (List From)
  | _, [] => none
  | pre, .item (.recTrail et near far eid tt tk tc minD sk sc prior kf) :: post =>
    let pos := width pre
    let allowed := tc.map ("t." ++ ·)
    let outerOk :=
      itemsAllCols (some lvl) (onlyColsPred lvl pos allowed) (lvl + 1) items &&
      exprsAllCols (some lvl) (onlyColsPred lvl pos allowed) (lvl + 1) filter &&
      optExprsAllCols (some lvl) (onlyColsPred lvl pos allowed) (lvl + 1) grp &&
      fromsAllCols (some lvl) (onlyColsPred lvl pos allowed) lvl post
    let baseOk :=
      isNonChainableCheck nc et near far tt tk &&
      prior.isEmpty && kf.isEmpty && !sk.isEmpty &&
      sk.length == near.length && far.length == tk.length &&
      decide tc.Nodup && exprsBelowLevel (lvl + 1) sk && outerOk
    if baseOk && minD == 1 then
      some (pre ++ [.item (.lateral (oneHopTrailSelect et near far tt tk tc sk lvl))] ++ post)
    else if baseOk && minD == 0 &&
        sc.map Prod.fst == allowed && namedExprsFlatBelowLevel (lvl + 1) sc then
      let q0 := zeroHopTrailSelect sk sc
      let q1 := oneHopTrailSelect et near far tt tk tc sk lvl
      some (pre ++ [.item (.lateral (.unionAll allowed q0 q1))] ++ post)
    else
      findRecTrailReduce nc lvl items filter grp
        (pre ++ [.item (.recTrail et near far eid tt tk tc minD sk sc prior kf)]) post
  | pre, f :: post => findRecTrailReduce nc lvl items filter grp (pre ++ [f]) post

def recTrailReduceStep (nc : List ChainSpec) (lvl : Nat) :
    Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    match findRecTrailReduce nc lvl items filter grp [] froms with
    | some froms' => some (.mk d items froms' filter grp ord off lim)
    | none => none
  | .unionAll .. => none

def recTrailReduceLoop (nc : List ChainSpec) (lvl : Nat) :
    Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match recTrailReduceStep nc lvl q with
    | some q' => recTrailReduceLoop nc lvl n q'
    | none => q

def recTrailReduceOnSelect (nc : List ChainSpec) (lvl : Nat) :
    Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => recTrailReduceLoop nc lvl froms.length q
  | q => q

/-- **Pass 3:** Executable SQL non-chainable recursive trail reduction.
Reduces eligible `recTrail` and `magicRecTrail` items bottom-up across the entire query. -/
def recTrailReduceSql (nc : List ChainSpec) (q : Query) : Query :=
  q.transformBottomUp (reduceEmptyRecTrailItem nc) (recTrailReduceOnSelect nc) 0

private theorem recTrailReduceStep_outputNames
    (nc : List ChainSpec) (lvl : Nat) :
    ∀ {q q' : Select}, recTrailReduceStep nc lvl q = some q' → q'.outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [recTrailReduceStep] at h
    cases hf : findRecTrailReduce nc lvl items filter grp [] froms with
    | none => simp [hf] at h
    | some froms' => simp only [hf, Option.some.injEq] at h; subst h; rfl
  | .unionAll .., _, h => by simp [recTrailReduceStep] at h

private theorem recTrailReduceLoop_outputNames
    (nc : List ChainSpec) (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (recTrailReduceLoop nc lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold recTrailReduceLoop
    cases h : recTrailReduceStep nc lvl q with
    | none => rfl
    | some q' =>
      rw [recTrailReduceLoop_outputNames nc lvl n q', recTrailReduceStep_outputNames nc lvl h]

theorem recTrailReduceSql_outputNames
    (nc : List ChainSpec) (q : Query) :
    (recTrailReduceSql nc q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact recTrailReduceLoop_outputNames nc lvl froms.length _
    | unionAll _ _ _ => rfl) 0 q

/-! ### Soundness proof for Pass 3 -/

section RecTrailReduceSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem nonChainable_of_check {db : Tables α}
    {nc : List ChainSpec}
    (hnc : HasNonChainable db nc) {et tt : String} {near far tk : List String}
    (hchk : isNonChainableCheck nc et near far tt tk = true) :
    Optimize.Chainless (db et) (db tt) near far tk := by
  simp only [isNonChainableCheck, Bool.or_eq_true, bne_iff_ne] at hchk
  rcases hchk with hlen | hmem
  · intro _ _ tr _ _ er _
    have hne : (tk.map tr).length ≠ (near.map er).length := by simp; exact Ne.symm hlen
    unfold keyEq
    rw [beq_false_of_ne hne, Bool.false_and]
  · exact hnc et near far tt tk (List.elem_iff.mp hmem)

private theorem evalRecTrailKeyFiltered_nonchainable_ge2
    (edges targets : List (Row α)) (near far eid tk : List String)
    (minD : Nat) (sk : List (Option α)) (sc : OutRow α)
    (prior : List (List (Option α))) (kvs : List (Nat × Option α))
    (hdisj : Optimize.Chainless edges targets near far tk)
    (hmin : 2 ≤ minD) :
    evalRecTrailKeyFiltered edges targets near far eid tk minD sk sc prior kvs = [] := by
  unfold evalRecTrailKeyFiltered
  split
  · exact Optimize.evalRecTrail_nonchainable_ge2 edges targets near far eid tk minD sk sc prior hdisj hmin
  · dsimp only
    split
    · rfl
    · apply Optimize.evalRecTrail_nonchainable_ge2 _ _ near far eid tk minD sk sc prior _ hmin
      intro er her tr htr hk er' her'
      exact hdisj er (List.mem_filter.mp her).1 tr (List.mem_filter.mp htr).1 hk er'
        (List.mem_filter.mp her').1

private theorem evalRecTrailKeyFiltered_empty_sk
    (edges targets : List (Row α)) (near far eid tk : List String)
    (minD : Nat) (sc : OutRow α) (prior : List (List (Option α)))
    (kvs : List (Nat × Option α)) :
    evalRecTrailKeyFiltered edges targets near far eid tk minD [] sc prior kvs = [] := by
  unfold evalRecTrailKeyFiltered
  split
  · simp [evalRecTrail]
  · dsimp only
    split
    · rfl
    · simp [evalRecTrail]

private theorem evalItem_emptyDerived (db : Tables α) (S : Stack α) (cur : Level α)
    (items : List (Expr × String)) (tt : String) :
    evalItem db S cur (.derived (.mk false items [.item (.table tt)] [.lit (.bool false)] none [] 0 none)) = [] := by
  simp only [evalItem, evalSelect, holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool,
    Bool.false_and]
  have hnil : (evalFroms db S [.item (.table tt)] [[]]).filter (fun _ => false) = [] := by
    rw [List.filter_eq_nil_iff]; intro _ _; simp
  simp [hnil, orderRows_nil, window]

private theorem reduceEmptyRecTrailItem_sound {db : Tables α}
    {nc : List ChainSpec}
    (hnc : HasNonChainable db nc) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (reduceEmptyRecTrailItem nc S.length it) = evalItem db S cur it
  | .recTrail et near far eid tt tk tc minD sk sc prior kf => by
    simp only [reduceEmptyRecTrailItem]
    split
    · rename_i hcond
      rw [emptyRecTrailItem, evalItem_emptyDerived]
      simp only [evalItem]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcond
      rcases hcond with rfl | ⟨hmin, hchk⟩
      · simp only [evalValues]
        exact (evalRecTrailKeyFiltered_empty_sk _ _ _ _ _ _ _ _ _ _).symm
      · exact (evalRecTrailKeyFiltered_nonchainable_ge2 _ _ _ _ _ _ _ _ _ _ _
          (nonChainable_of_check hnc hchk) hmin).symm
    · rfl
  | .magicRecTrail seed et near far eid tt tk tc minD kf => by
    simp only [reduceEmptyRecTrailItem]
    split
    · rename_i hcond
      rw [emptyMagicRecTrailItem, evalItem_emptyDerived]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hmin, hchk⟩ := hcond
      simp only [evalItem]
      symm
      rw [List.flatMap_eq_nil_iff]
      intro sk _
      rw [evalRecTrailKeyFiltered_nonchainable_ge2 _ _ _ _ _ _ _ _ _ _ _
        (nonChainable_of_check hnc hchk) hmin]
      rfl
    · rfl
  | .table _ | .derived _ | .lateral _ | .unnest _ | .reach .. | .minDepthReach .. | .windowAgg .. => rfl

/-! #### Column-restricted row agreement framing for replacing one FROM item -/

/-- Two stacks agree everywhere except at `(lvl, pos)`, where rows agree on all columns in `allowed`. -/
def StackAgreeAt (lvl pos : Nat) (allowed : List String) (d : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = d ∧ S₂.length = d ∧ lvl ≤ d ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  (∀ lv₁, S₁[lvl]? = some lv₁ →
    ∃ lv₂, S₂[lvl]? = some lv₂ ∧ lv₁.length = lv₂.length ∧
      (∀ p, p ≠ pos → lv₁[p]? = lv₂[p]?) ∧
      (∀ r₁, lv₁[pos]? = some r₁ → ∃ r₂, lv₂[pos]? = some r₂ ∧ ∀ c ∈ allowed, r₁ c = r₂ c))

theorem stackAgreeAt_spec (db : Tables α) (lvl pos : Nat) (allowed : List String) :
    MapColsSpec db (some lvl) (onlyColsPred lvl pos allowed) Expr.col (StackAgreeAt lvl pos allowed) :=
  MapColsSpec.of_col
    (fun d S₁ S₂ lv ⟨hl1, hl2, hle, hne, hlvl⟩ hns => by
      have hdne : d ≠ lvl := fun heq => by subst heq; simp at hns
      have hgt : lvl < d := by omega
      dsimp only [nextDepth]
      refine ⟨by simp [hl1], by simp [hl2], by omega, ?_, ?_⟩
      · intro l hl
        by_cases hlt : l < d
        · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact hne l hl
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl1, hl2]
      · intro lv₁ h1
        rw [List.getElem?_append_left (by omega)] at h1
        obtain ⟨lv₂, h2, hrest⟩ := hlvl lv₁ h1
        exact ⟨lv₂, by rw [List.getElem?_append_left (by omega)]; exact h2, hrest⟩)
    (fun d S₁ S₂ ⟨hl1, hl2, _, hne, _⟩ hst => by
      have hd : d = lvl := ((by simpa using hst : lvl = d)).symm
      apply List.ext_getElem?
      intro l
      by_cases hlt : l < d
      · exact hne l (by omega)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
    (fun d S₁ S₂ l p c ⟨_, _, _, hne, hlvl⟩ hp => by
      unfold lookupCol
      by_cases hl : l = lvl
      · subst hl
        cases h1 : S₁[l]? with
        | none =>
          have h2 : S₂[l]? = none := by
            cases h2' : S₂[l]? with
            | none => rfl
            | some _ =>
              have hle1 : S₁.length ≤ l := List.getElem?_eq_none_iff.mp h1
              have hlt2 : l < S₂.length := List.getElem?_eq_some_iff.mp h2' |>.1
              omega
          rw [h2]
        | some lv₁ =>
          obtain ⟨lv₂, h2, hlen, hpne, hpos⟩ := hlvl lv₁ h1
          simp only [h1, h2]
          by_cases hpp : p = pos
          · subst hpp
            simp only [onlyColsPred, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at hp
            cases hr1 : lv₁[p]? with
            | none =>
              have hr2 : lv₂[p]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp hr1; omega)
              simp [hr1, hr2]
            | some r₁ =>
              obtain ⟨r₂, hr2, hrc⟩ := hpos r₁ hr1
              simp only [hr1, hr2]
              exact (hrc c (List.elem_iff.mp hp)).symm
          · simp [hpne p hpp]
      · rw [hne l hl])

/-- Two levels at position `pos` have the same length, agree at all `p ≠ pos`, and agree on `allowed` at `pos`. -/
def LevelAgreeAt (pos : Nat) (allowed : List String) (lv₁ lv₂ : Level α) : Prop :=
  lv₁.length = lv₂.length ∧
  (∀ p, p ≠ pos → lv₁[p]? = lv₂[p]?) ∧
  (∀ r₁, lv₁[pos]? = some r₁ → ∃ r₂, lv₂[pos]? = some r₂ ∧ ∀ c ∈ allowed, r₁ c = r₂ c)

private theorem levelAgreeAt_append {pos : Nat} {allowed : List String}
    {lv₁ lv₂ : Level α} (h : LevelAgreeAt pos allowed lv₁ lv₂) (ext : Level α) :
    LevelAgreeAt pos allowed (lv₁ ++ ext) (lv₂ ++ ext) := by
  obtain ⟨hlen, hpne, hpos⟩ := h
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro p hp
    by_cases hlt : p < lv₁.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]
      exact hpne p hp
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
  · intro r₁ hr₁
    by_cases hlt : pos < lv₁.length
    · rw [List.getElem?_append_left hlt] at hr₁
      obtain ⟨r₂, hr₂, hc⟩ := hpos r₁ hr₁
      exact ⟨r₂, by rw [List.getElem?_append_left (by omega)]; exact hr₂, hc⟩
    · rw [List.getElem?_append_right (by omega)] at hr₁
      exact ⟨r₁, by rw [List.getElem?_append_right (by omega), ← hlen]; exact hr₁, fun _ _ => rfl⟩

theorem stackAgreeAt_snoc {pos : Nat} {allowed : List String}
    (S : Stack α) {lv₁ lv₂ : Level α} (h : LevelAgreeAt pos allowed lv₁ lv₂) :
    StackAgreeAt S.length pos allowed (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]) := by
  refine ⟨by simp, by simp, Nat.le_succ _, ?_, ?_⟩
  · intro l hl
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · intro lv₁' h1
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at h1
    subst h1
    exact ⟨lv₂, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, h⟩

private theorem stackAgreeAt_self (S : Stack α) (pos : Nat) (allowed : List String) :
    StackAgreeAt S.length pos allowed S.length S S :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun _ h => by
    rw [List.getElem?_eq_none (Nat.le_refl _)] at h; cases h⟩

private theorem crossItems_agreeAt (db : Tables α) (S : Stack α) (pos : Nat) (allowed : List String) :
    ∀ (is : List Item) (lv₁ lv₂ : Level α),
      LevelAgreeAt pos allowed lv₁ lv₂ →
      itemListAllCols (some S.length) (onlyColsPred S.length pos allowed) S.length is = true →
      Forall2 (LevelAgreeAt pos allowed) (crossItems db S is [lv₁]) (crossItems db S is [lv₂])
  | [], lv₁, lv₂, hlv, _ => .cons hlv .nil
  | it :: rest, lv₁, lv₂, hlv, hok => by
    simp only [itemListAllCols, Bool.and_eq_true] at hok
    simp only [crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hit : evalItem db S lv₂ it = evalItem db S lv₁ it := by
      simpa only [it.mapCols_id (some S.length) S.length] using
        evalItem_mapCols (stackAgreeAt_spec db S.length pos allowed)
          (stackAgreeAt_self S pos allowed) (stackAgreeAt_snoc S hlv) it hok.1
    rw [hit, crossItems_flatMap db S rest, crossItems_flatMap db S rest]
    rw [List.flatMap_map, List.flatMap_map]
    exact Forall2.flatMap_same fun row _ =>
      crossItems_agreeAt db S pos allowed rest (lv₁ ++ [row]) (lv₂ ++ [row])
        (levelAgreeAt_append hlv [row]) hok.2

private theorem forall2_flatMap_eq {R : β → γ → Prop} {S : δ → ε → Prop}
    {f : β → List δ} {g : γ → List ε}
    (hfg : ∀ x y, R x y → Forall2 S (f x) (g y)) :
    ∀ {xs : List β} {ys : List γ}, Forall2 R xs ys → Forall2 S (xs.flatMap f) (ys.flatMap g)
  | _, _, .nil => .nil
  | _, _, .cons hxy htail => Forall2.append (hfg _ _ hxy) (forall2_flatMap_eq hfg htail)

private theorem evalFroms_agreeAt (db : Tables α) (S : Stack α) (pos : Nat) (allowed : List String) :
    ∀ (fs : List From) {acc₁ acc₂ : List (Level α)},
      Forall2 (LevelAgreeAt pos allowed) acc₁ acc₂ →
      fromsAllCols (some S.length) (onlyColsPred S.length pos allowed) S.length fs = true →
      Forall2 (LevelAgreeAt pos allowed) (evalFroms db S fs acc₁) (evalFroms db S fs acc₂)
  | [], _, _, hacc, _ => hacc
  | .item it :: rest, _, _, hacc, hok => by
    simp only [fromsAllCols, Bool.and_eq_true] at hok
    simp only [evalFroms]
    apply evalFroms_agreeAt db S pos allowed rest _ hok.2
    exact forall2_flatMap_eq (fun lv₁ lv₂ hlv => by
      have hit : evalItem db S lv₂ it = evalItem db S lv₁ it := by
        simpa only [it.mapCols_id (some S.length) S.length] using
          evalItem_mapCols (stackAgreeAt_spec db S.length pos allowed)
            (stackAgreeAt_self S pos allowed) (stackAgreeAt_snoc S hlv) it hok.1
      rw [hit]
      exact Forall2.of_map (fun row _ => levelAgreeAt_append hlv [row])) hacc
  | .leftJoin is on :: rest, _, _, hacc, hok => by
    simp only [fromsAllCols, Bool.and_eq_true] at hok
    simp only [evalFroms]
    apply evalFroms_agreeAt db S pos allowed rest _ hok.2
    exact forall2_flatMap_eq (fun lv₁ lv₂ hlv => by
      have hcross := crossItems_agreeAt db S pos allowed is lv₁ lv₂ hlv hok.1.1
      have hms := hcross.filter (p := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
        (q := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) (fun a b hab => by
        have heq : evalExpr db (S ++ [b]) [] on = evalExpr db (S ++ [a]) [] on := by
          simpa only [on.mapCols_id (some S.length) (S.length + 1)] using
            evalExpr_mapCols (stackAgreeAt_spec db S.length pos allowed)
              (stackAgreeAt_snoc S hab) .nil on hok.1.2
        exact congrArg isTrue heq.symm)
      have hemp : ((crossItems db S is [lv₁]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))).isEmpty =
          ((crossItems db S is [lv₂]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))).isEmpty := by
        have hlen := Forall2.length hms
        cases h1 : (crossItems db S is [lv₁]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) <;>
          cases h2 : (crossItems db S is [lv₂]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) <;>
          simp [h1, h2] at hlen ⊢
      rw [hemp]
      split
      · exact .cons (levelAgreeAt_append hlv (is.map fun _ => nullRow)) .nil
      · exact hms) hacc

private theorem evalSelect_replaceItem_agreeAt (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (pre post : List From) (it₁ it₂ : Item)
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (allowed : List String)
    (hitems : itemsAllCols (some S.length) (onlyColsPred S.length (width pre) allowed) (S.length + 1) items = true)
    (hfilter : exprsAllCols (some S.length) (onlyColsPred S.length (width pre) allowed) (S.length + 1) filter = true)
    (hgrp : optExprsAllCols (some S.length) (onlyColsPred S.length (width pre) allowed) (S.length + 1) grp = true)
    (hpost : fromsAllCols (some S.length) (onlyColsPred S.length (width pre) allowed) S.length post = true)
    (hitem : ∀ lv ∈ evalFroms db S pre [[]],
      Forall2 (fun r₁ r₂ => ∀ c ∈ allowed, r₁ c = r₂ c) (evalItem db S lv it₁) (evalItem db S lv it₂)) :
    evalSelect db S (.mk d items (pre ++ [.item it₂] ++ post) filter grp ord off lim) =
    evalSelect db S (.mk d items (pre ++ [.item it₁] ++ post) filter grp ord off lim) := by
  let pos := width pre
  have hmid : Forall2 (LevelAgreeAt pos allowed)
      (evalFroms db S (pre ++ [.item it₁]) [[]])
      (evalFroms db S (pre ++ [.item it₂]) [[]]) := by
    rw [evalFroms_append, evalFroms_append]
    simp only [evalFroms]
    have aux : ∀ (lvs : List (Level α)), (∀ lv ∈ lvs, lv ∈ evalFroms db S pre [[]]) →
        Forall2 (LevelAgreeAt pos allowed)
          (lvs.flatMap fun lv => (evalItem db S lv it₁).map fun row => lv ++ [row])
          (lvs.flatMap fun lv => (evalItem db S lv it₂).map fun row => lv ++ [row]) := by
      intro lvs hlvs
      induction lvs with
      | nil => exact .nil
      | cons lv rest ih =>
        simp only [List.flatMap_cons]
        have hlv := hlvs lv (List.mem_cons_self ..)
        have hlen : lv.length = pos := by
          simpa using evalFroms_width_eq db S pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
        have hr := hitem lv hlv
        apply Forall2.append _ (ih (fun x hx => hlvs x (List.mem_cons_of_mem _ hx)))
        generalize evalItem db S lv it₁ = rs₁, evalItem db S lv it₂ = rs₂ at hr ⊢
        induction hr with
        | nil => exact .nil
        | @cons r₁ r₂ rs₁' rs₂' hrr _ ihr =>
          refine .cons ?_ ihr
          refine ⟨by simp, ?_, ?_⟩
          · intro p hp
            by_cases hlt : p < lv.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · intro r₁' hr₁'
            rw [List.getElem?_append_right (by omega), show pos - lv.length = 0 by omega,
              List.getElem?_cons_zero, Option.some.injEq] at hr₁'
            subst hr₁'
            exact ⟨r₂, by rw [List.getElem?_append_right (by omega), show pos - lv.length = 0 by omega]; rfl, hrr⟩
    exact aux (evalFroms db S pre [[]]) (fun _ h => h)
  have hfroms : Forall2 (LevelAgreeAt pos allowed)
      (evalFroms db S (pre ++ [.item it₁] ++ post) [[]])
      (evalFroms db S (pre ++ [.item it₂] ++ post) [[]]) := by
    have h1 := evalFroms_append db S (pre ++ [.item it₁]) post [[]]
    have h2 := evalFroms_append db S (pre ++ [.item it₂]) post [[]]
    rw [h1, h2]
    exact evalFroms_agreeAt db S pos allowed post hmid hpost
  have hkept : Forall2 (LevelAgreeAt pos allowed)
      ((evalFroms db S (pre ++ [.item it₁] ++ post) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
      ((evalFroms db S (pre ++ [.item it₂] ++ post) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) :=
    hfroms.filter (fun lv₁ lv₂ hlv => by
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
      have heq : evalValues db (S ++ [lv₂]) [] filter = evalValues db (S ++ [lv₁]) [] filter := by
        simpa only [exprsMapCols_id (some S.length) (S.length + 1) filter] using
          evalValues_mapCols (stackAgreeAt_spec db S.length pos allowed)
            (stackAgreeAt_snoc S hlv) .nil filter hfilter
      rw [heq])
  have hevalItems : ∀ {lv₁ lv₂ : Level α} {g₁ g₂ : List (Level α)},
      LevelAgreeAt pos allowed lv₁ lv₂ →
      Forall2 (LevelAgreeAt pos allowed) g₁ g₂ →
      evalItems db (S ++ [lv₂]) g₂ items = evalItems db (S ++ [lv₁]) g₁ items := by
    intro lv₁ lv₂ g₁ g₂ hlv hg
    have hgrp' : Forall2 (fun l1 l2 =>
        StackAgreeAt S.length pos allowed (S.length + 1) ((S ++ [lv₁]).dropLast ++ [l1]) ((S ++ [lv₂]).dropLast ++ [l2])) g₁ g₂ := by
      induction hg with
      | nil => exact .nil
      | cons h1 _ ih =>
        exact .cons (by simp only [List.dropLast_concat]; exact stackAgreeAt_snoc S h1) ih
    simpa only [itemsMapCols_id (some S.length) (S.length + 1) items] using
      evalItems_mapCols (stackAgreeAt_spec db S.length pos allowed)
        (stackAgreeAt_snoc S hlv) hgrp' items hitems
  have hhead : ∀ {xs ys : List (Level α)}, Forall2 (LevelAgreeAt pos allowed) xs ys →
      LevelAgreeAt pos allowed (xs.headD []) (ys.headD []) := by
    intro xs ys h; cases h with
    | nil => exact ⟨rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
    | cons h0 _ => exact h0
  unfold evalSelect
  apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
  cases grp with
  | none =>
    simp only [List.map_map, Function.comp_def]
    exact (Forall2.map_eq (R := LevelAgreeAt pos allowed)
      (fun lv₁ lv₂ hlv => (hevalItems hlv (.cons hlv .nil)).symm) hkept).symm
  | some ks =>
    cases ks with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      congr 1
      exact hevalItems (hhead hkept) hkept
    | cons k rest =>
      simp only [List.map_map, Function.comp_def]
      have hgroups : Forall2 (Forall2 (LevelAgreeAt pos allowed))
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: rest))
            ((evalFroms db S (pre ++ [.item it₁] ++ post) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter))
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: rest))
            ((evalFroms db S (pre ++ [.item it₂] ++ post) [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)) :=
        hkept.groupBy_eq (fun lv₁ lv₂ hlv => by
          rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
          simpa only [exprsMapCols_id (some S.length) (S.length + 1) (k :: rest)] using
            (evalValues_mapCols (stackAgreeAt_spec db S.length pos allowed)
              (stackAgreeAt_snoc S hlv) .nil (k :: rest) hgrp).symm)
      exact (Forall2.map_eq (R := Forall2 (LevelAgreeAt pos allowed))
        (fun g₁ g₂ hg => (hevalItems (hhead hg) hg).symm) hgroups).symm

/-! #### Equivalence of 1-hop and 0-hop `LATERAL` selects with `evalRecTrail` -/

private theorem evalValues_belowLevel (db : Tables α) (S : Stack α) (ext : Level α)
    (es : List Expr) (h : exprsBelowLevel S.length es = true) :
    evalValues db (S ++ [ext]) [] es = evalValues db S [] es := by
  let R : Nat → Stack α → Stack α → Prop := fun _ T₁ T₂ =>
    T₁.length ≥ S.length ∧ T₂.length ≥ S.length ∧ ∀ l, l < S.length → T₂[l]? = T₁[l]?
  have hpush : ∀ d T₁ T₂ lv, R d T₁ T₂ → R (nextDepth none d) (T₁ ++ [lv]) (T₂ ++ [lv]) := by
    intro d T₁ T₂ lv ⟨h1, h2, hget⟩
    refine ⟨by simp; omega, by simp; omega, fun l hl => ?_⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hget l hl
  have hcol : ∀ d T₁ T₂ l pos c, R d T₁ T₂ → (decide (l < S.length)) = true →
      lookupCol T₂ l pos c = lookupCol T₁ l pos c := by
    intro d T₁ T₂ l pos c ⟨_, _, hget⟩ hl
    simp only [decide_eq_true_eq] at hl
    simp only [lookupCol, hget l hl]
  have hR : R 0 S (S ++ [ext]) :=
    ⟨Nat.le_refl _, by simp, fun l hl => List.getElem?_append_left hl⟩
  exact evalValues_allCols_congr (stop := none) hpush (fun _ _ _ _ hst => by cases hst) hcol hR .nil es h

mutual
private theorem evalExpr_flatBelowLevel (db : Tables α) (S : Stack α) (ext : Level α)
    (g₁ g₂ : List (Level α)) :
    ∀ (e : Expr), e.flatAll .reject (fun l _ _ => l < S.length) = true →
      evalExpr db (S ++ [ext]) g₂ e = evalExpr db S g₁ e
  | .col l pos c, h => by
    simp only [Expr.flatAll, decide_eq_true_eq] at h
    simp only [evalExpr, lookupCol, List.getElem?_append_left h]
  | .lit _, _ => rfl
  | .countStar, h | .agg _ _, h | .exists _, h | .sub _, h => by simp [Expr.flatAll] at h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Expr.flatAll, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_flatBelowLevel db S ext g₁ g₂ a h.1,
      evalExpr_flatBelowLevel db S ext g₁ g₂ b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Expr.flatAll] at h
    simp only [evalExpr, evalExpr_flatBelowLevel db S ext g₁ g₂ a h]
  | .caseWhen arms e, h => by
    simp only [Expr.flatAll, Bool.and_eq_true] at h
    simp only [evalExpr, evalArms_flatBelowLevel db S ext g₁ g₂ arms h.1,
      evalExpr_flatBelowLevel db S ext g₁ g₂ e h.2]
  | .array xs, h | .fn _ xs, h => by
    simp only [Expr.flatAll] at h
    simp only [evalExpr, evalValues_flatBelowLevel db S ext g₁ g₂ xs h]

private theorem evalArms_flatBelowLevel (db : Tables α) (S : Stack α) (ext : Level α)
    (g₁ g₂ : List (Level α)) :
    ∀ (arms : List (Expr × Expr)), armsFlatAll .reject (fun l _ _ => l < S.length) arms = true →
      evalArms db (S ++ [ext]) g₂ arms = evalArms db S g₁ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsFlatAll, Bool.and_eq_true] at h
    simp only [evalArms, evalExpr_flatBelowLevel db S ext g₁ g₂ c h.1.1,
      evalExpr_flatBelowLevel db S ext g₁ g₂ v h.1.2,
      evalArms_flatBelowLevel db S ext g₁ g₂ rest h.2]

private theorem evalValues_flatBelowLevel (db : Tables α) (S : Stack α) (ext : Level α)
    (g₁ g₂ : List (Level α)) :
    ∀ (xs : List Expr), exprsFlatAll .reject (fun l _ _ => l < S.length) xs = true →
      evalValues db (S ++ [ext]) g₂ xs = evalValues db S g₁ xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsFlatAll, Bool.and_eq_true] at h
    simp only [evalValues, evalExpr_flatBelowLevel db S ext g₁ g₂ e h.1,
      evalValues_flatBelowLevel db S ext g₁ g₂ rest h.2]
end

private theorem evalNamedExprs_flatBelowLevel (db : Tables α) (S : Stack α) (ext : Level α)
    (g₁ g₂ : List (Level α))
    (sc : List (String × Expr)) (h : namedExprsFlatBelowLevel S.length sc = true) :
    evalNamedExprs db (S ++ [ext]) g₂ sc = evalNamedExprs db S g₁ sc := by
  induction sc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, e⟩
    simp only [namedExprsFlatBelowLevel, List.all_cons, Bool.and_eq_true] at h
    simp only [evalNamedExprs, evalExpr_flatBelowLevel db S ext g₁ g₂ e h.1, ih h.2]

private theorem holdsAll_mkEqPreds_eq_keyEq (db : Tables α) (T : Stack α) :
    ∀ (as bs : List Expr), as.length = bs.length →
      holdsAll db T (mkEqPreds as bs) = keyEq (evalValues db T [] as) (evalValues db T [] bs)
  | [], [], _ => by simp [mkEqPreds, holdsAll, evalValues, keyEq]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [mkEqPreds, holdsAll, evalExpr, evalValues, holdsAll_mkEqPreds_eq_keyEq db T as bs hlen]
    have hlen' : (evalValues db T [] as).length = (evalValues db T [] bs).length := by
      have hlenV : ∀ xs : List Expr, (evalValues db T [] xs).length = xs.length := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [evalValues, ih]
      rw [hlenV, hlenV, hlen]
    simp only [keyEq, List.length_cons, hlen', beq_self_eq_true, Bool.true_and,
      List.zip_cons_cons, List.all_cons]
    congr 1
    cases evalExpr db T [] a <;> cases evalExpr db T [] b <;>
      simp [cmpCell, cmpVal, isTrue, truthOf, Scalar.truth_ofBool]

private theorem evalValues_cols (db : Tables α) (S : Stack α) (lv : Level α)
    (pos : Nat) (r : Row α) (hpos : lv[pos]? = some r) :
    ∀ (cs : List String), evalValues db (S ++ [lv]) [] (cs.map (Expr.col S.length pos)) = cs.map r
  | [] => rfl
  | c :: rest => by
    have hgetS : (S ++ [lv])[S.length]? = some lv := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    simp only [List.map_cons, evalValues, evalExpr, lookupCol, hgetS, hpos,
      evalValues_cols db S lv pos r hpos rest]

private theorem evalItems_targetCols (db : Tables α) (S : Stack α) (er tr : Row α) :
    ∀ (tc : List String),
      evalItems db (S ++ [[er, tr]]) [[er, tr]] (tc.map fun c => (.col S.length 1 c, "t." ++ c)) =
      tc.map fun c => ("t." ++ c, tr c)
  | [] => rfl
  | c :: rest => by
    have hgetS : (S ++ [[er, tr]])[S.length]? = some [er, tr] := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    simp only [List.map_cons, evalItems, evalExpr, lookupCol, hgetS,
      List.getElem?_cons_succ, List.getElem?_cons_zero, evalItems_targetCols db S er tr rest]

private theorem nodup_map_inj {β γ : Type} {f : β → γ} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List β}, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | x :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hnd.2⟩
    intro hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj y x hyx ▸ hy)

private theorem rowAgreeOn_tagTarget_lookupCell {tc : List String} (hnd : tc.Nodup) (tr : Row α) :
    ∀ col ∈ tc.map ("t." ++ ·),
      (fun c : String => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none) col =
      lookupCell (tc.map fun c => ("t." ++ c, tr c)) col := by
  intro col hcol
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcol
  have hnd' : ((tc.map fun c => ("t." ++ c, tr c)).map Prod.fst).Nodup := by
    have hmap : (tc.map fun c => ("t." ++ c, tr c)).map Prod.fst = tc.map ("t." ++ ·) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact nodup_map_inj (fun a b hab => by
      cases a with | mk sa =>
      cases b with | mk sb =>
      have hdata : ('t' :: '.' :: sa) = ('t' :: '.' :: sb) := congrArg String.data hab
      have hsub : sa = sb := List.cons.inj (List.cons.inj hdata).2 |>.2
      exact congrArg String.mk hsub) hnd
  have hmem : ("t." ++ c, tr c) ∈ tc.map fun c => ("t." ++ c, tr c) :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [lookupCell_nodup_mem hnd' hmem]
  cases c with | mk cs => rfl

private theorem oneHopTrailSelect_agree (db : Tables α) (S : Stack α) (lv : Level α)
    (et : String) (near far eid : List String) (tt : String) (tk tc : List String)
    (sk : List Expr)
    (hsk_len : sk.length = near.length) (hfar_len : far.length = tk.length)
    (hnd : tc.Nodup) (hbelow : exprsBelowLevel (S.length + 1) sk = true) :
    Forall2 (fun r₁ r₂ => ∀ col ∈ tc.map ("t." ++ ·), r₁ col = r₂ col)
      (recTrailStep (db et) (db tt) near far eid tk 1 (evalValues db (S ++ [lv]) [] sk) [])
      (evalItem db S lv (.lateral (oneHopTrailSelect et near far tt tk tc sk S.length))) := by
  simp only [evalItem, oneHopTrailSelect, evalSelect, orderRows_nil, window, List.drop_zero,
    Bool.false_eq_true, ↓reduceIte]
  have hfroms : evalFroms db (S ++ [lv]) [.item (.table et), .item (.table tt)] [[]] =
      (db et).flatMap fun er => (db tt).map fun tr => [er, tr] := by
    simp [evalFroms, evalItem, List.flatMap_map]
  rw [hfroms, List.filter_flatMap, List.map_map, List.map_map, List.map_flatMap]
  simp only [recTrailStep, List.contains_nil, Bool.not_false, Bool.and_true]
  apply Forall2.flatMap_same
  intro er _
  rw [filter_map_eq, List.map_map]
  have hpred : ∀ tr ∈ db tt,
      holdsAll db ((S ++ [lv]) ++ [[er, tr]])
        (mkEqPreds sk (near.map (Expr.col (S.length + 1) 0)) ++
          mkEqPreds (far.map (Expr.col (S.length + 1) 0)) (tk.map (Expr.col (S.length + 1) 1))) =
      (keyEq (evalValues db (S ++ [lv]) [] sk) (near.map er) && keyEq (far.map er) (tk.map tr)) := by
    intro tr _
    rw [holdsAll_append,
      holdsAll_mkEqPreds_eq_keyEq db ((S ++ [lv]) ++ [[er, tr]]) sk _ (by simp [hsk_len]),
      holdsAll_mkEqPreds_eq_keyEq db ((S ++ [lv]) ++ [[er, tr]]) _ _ (by simp [hfar_len])]
    have hlenS : (S ++ [lv]).length = S.length + 1 := by simp
    have h1 : evalValues db ((S ++ [lv]) ++ [[er, tr]]) [] sk = evalValues db (S ++ [lv]) [] sk :=
      evalValues_belowLevel db (S ++ [lv]) [er, tr] sk (by rw [hlenS]; exact hbelow)
    have h2 : evalValues db ((S ++ [lv]) ++ [[er, tr]]) [] (near.map (Expr.col (S.length + 1) 0)) = near.map er := by
      rw [← hlenS]; exact evalValues_cols db (S ++ [lv]) [er, tr] 0 er rfl near
    have h3 : evalValues db ((S ++ [lv]) ++ [[er, tr]]) [] (far.map (Expr.col (S.length + 1) 0)) = far.map er := by
      rw [← hlenS]; exact evalValues_cols db (S ++ [lv]) [er, tr] 0 er rfl far
    have h4 : evalValues db ((S ++ [lv]) ++ [[er, tr]]) [] (tk.map (Expr.col (S.length + 1) 1)) = tk.map tr := by
      rw [← hlenS]; exact evalValues_cols db (S ++ [lv]) [er, tr] 1 tr rfl tk
    rw [h1, h2, h3, h4]
  rw [List.filter_congr hpred]
  by_cases hke : keyEq (evalValues db (S ++ [lv]) [] sk) (near.map er) = true
  · simp only [hke, Bool.true_and, ↓reduceIte]
    apply Forall2.of_map
    intro tr _
    dsimp only [Function.comp_def]
    have hlenS : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlenS, evalItems_targetCols db (S ++ [lv]) er tr tc]
    exact rowAgreeOn_tagTarget_lookupCell hnd tr
  · have hkf : keyEq (evalValues db (S ++ [lv]) [] sk) (near.map er) = false := Bool.eq_false_iff.mpr hke
    simp only [hkf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hnil : (db tt).filter (fun _ => false) = [] := by rw [List.filter_eq_nil_iff]; intro _ _; simp
    rw [hnil]; exact .nil

private theorem keyEq_false_of_any_isNone :
    ∀ {a b : List (Option α)}, a.any Option.isNone = true → keyEq a b = false
  | [], _, h => by simp at h
  | none :: _, [], _ => by simp [keyEq]
  | none :: _, _ :: _, _ => by simp [keyEq]
  | some _ :: rest, [], _ => by simp [keyEq]
  | some _ :: rest, _ :: rest2, h => by
    simp only [List.any_cons, Option.isNone_some, Bool.false_or] at h
    have ih := keyEq_false_of_any_isNone (b := rest2) h
    simp only [keyEq, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons] at ih ⊢
    by_cases hlen : rest.length = rest2.length
    · simp only [hlen, beq_self_eq_true, Bool.true_and] at ih ⊢
      rw [ih, Bool.and_false]
    · simp [beq_false_of_ne hlen]

private theorem recTrailStep_one_eq_nil_of_any_isNone (edges targets : List (Row α))
    (near far eid tk : List String) (sk : List (Option α)) (prior : List (List (Option α)))
    (hnone : sk.any Option.isNone = true) :
    recTrailStep edges targets near far eid tk 1 sk prior = [] := by
  simp only [recTrailStep]
  rw [List.flatMap_eq_nil_iff]
  intro er _
  rw [keyEq_false_of_any_isNone hnone, Bool.false_and]; rfl

private theorem holdsAll_isNotNull_eq (db : Tables α) (T : Stack α) :
    ∀ (sk : List Expr),
      holdsAll db T (sk.map Expr.isNotNull) = !((evalValues db T [] sk).any Option.isNone)
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr, evalValues, List.any_cons,
      isTrue_ofBool, holdsAll_isNotNull_eq db T rest]
    cases evalExpr db T [] e <;> simp

private theorem evalItems_namedExprs (db : Tables α) (T : Stack α) (g : List (Level α)) :
    ∀ (sc : List (String × Expr)),
      evalItems db T g (sc.map fun p => (p.2, p.1)) = evalNamedExprs db T g sc
  | [] => rfl
  | (_, _) :: rest => by simp [evalItems, evalNamedExprs, evalItems_namedExprs db T g rest]

private theorem zip_map_snd_eq_self {β : Type} :
    ∀ (xs : List (String × β)), (xs.map Prod.fst).zip (xs.map Prod.snd) = xs
  | [] => rfl
  | (_, _) :: rest => by simp [zip_map_snd_eq_self rest]

private theorem evalRecTrail_nonchainable_zero (edges targets : List (Row α))
    (near far eid tk : List String) (sk : List (Option α)) (sc : OutRow α)
    (prior : List (List (Option α)))
    (hdisj : Optimize.Chainless edges targets near far tk) :
    evalRecTrail edges targets near far eid tk 0 sk sc prior =
      if sk.any Option.isNone || sk.isEmpty then []
      else [lookupCell sc] ++ recTrailStep edges targets near far eid tk 1 sk prior := by
  unfold evalRecTrail
  by_cases hbad : (sk.any Option.isNone || sk.isEmpty) = true
  · rw [if_pos hbad, if_pos hbad]
  · rw [if_neg hbad, if_neg hbad]
    cases hlen : edges.length with
    | zero =>
      have hempty : edges = [] := List.eq_nil_of_length_eq_zero hlen
      subst hempty
      simp [recTrailStep, List.range']
    | succ n =>
      have hsplit : List.range' 0 (n + 1 + 1 - 0) = [0, 1] ++ List.range' 2 n := by
        simp [List.range']
      rw [hsplit, List.flatMap_append]
      have htail : (List.range' 2 n).flatMap (fun k => match k with
          | 0 => [lookupCell sc]
          | k' + 1 => recTrailStep edges targets near far eid tk (k' + 1) sk prior) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro k hk
        have hk2 : 2 ≤ k := by
          have := List.mem_range'.mp hk
          omega
        cases k with
        | zero => omega
        | succ k' => exact Optimize.recTrailStep_nonchainable_ge2 edges targets near far eid tk hdisj (k' + 1) sk prior (by omega)
      have hcongr := congrArg ([lookupCell sc] ++ recTrailStep edges targets near far eid tk 1 sk prior ++ ·) htail
      simpa [List.flatMap_cons] using hcongr

private theorem findRecTrailReduce_sound {db : Tables α}
    {nc : List ChainSpec}
    (hnc : HasNonChainable db nc) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat) :
    ∀ (rest pre0 froms' : List From),
      findRecTrailReduce nc S.length items filter grp pre0 rest = some froms' →
      evalSelect db S (.mk d items froms' filter grp ord off lim) =
      evalSelect db S (.mk d items (pre0 ++ rest) filter grp ord off lim)
  | [], _, _, h => by simp [findRecTrailReduce] at h
  | .leftJoin is on :: post, pre0, froms', h => by
    simp only [findRecTrailReduce] at h
    have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post (pre0 ++ [.leftJoin is on]) froms' h
    simpa [List.append_assoc] using this
  | .item it :: post, pre0, froms', h => by
    cases it with
    | recTrail et near far eid tt tk tc minD sk sc prior kf =>
      simp only [findRecTrailReduce] at h
      let pos := width pre0
      let allowed := tc.map ("t." ++ ·)
      split at h
      · -- minD = 1
        rename_i hcond
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
          List.isEmpty_iff] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, rfl⟩, rfl⟩, hsk_ne⟩, hsk_len⟩, hfar_len⟩, hnd⟩, hbelow⟩,
          ⟨⟨⟨hitems, hfilt⟩, hgrp⟩, hpost⟩⟩, rfl⟩ := hcond
        have hdisj := nonChainable_of_check hnc hchk
        have hrep := evalSelect_replaceItem_agreeAt db S d items pre0 post
          (.recTrail et near far eid tt tk tc 1 sk sc [] [])
          (.lateral (oneHopTrailSelect et near far tt tk tc sk S.length))
          filter grp ord off lim allowed hitems hfilt hgrp hpost (fun lv _ => by
            simp only [evalItem, evalValueLists, evalKeyFilters, evalRecTrailKeyFiltered,
              List.isEmpty_nil, ↓reduceIte]
            by_cases hnone : (evalValues db (S ++ [lv]) [] sk).any Option.isNone = true
            · have hbad : ((evalValues db (S ++ [lv]) [] sk).any Option.isNone ||
                  (evalValues db (S ++ [lv]) [] sk).isEmpty) = true := by simp [hnone]
              have h1 : evalRecTrail (db et) (db tt) near far eid tk 1
                  (evalValues db (S ++ [lv]) [] sk) (evalNamedExprs db (S ++ [lv]) [] sc) [] = [] := by
                simp [evalRecTrail, hbad]
              have h2 := oneHopTrailSelect_agree db S lv et near far eid tt tk tc sk
                hsk_len hfar_len hnd hbelow
              rw [recTrailStep_one_eq_nil_of_any_isNone _ _ _ _ _ _ _ _ hnone] at h2
              rw [h1]; exact h2
            · have hnf : (evalValues db (S ++ [lv]) [] sk).any Option.isNone = false :=
                Bool.eq_false_iff.mpr hnone
              have hne : (evalValues db (S ++ [lv]) [] sk).isEmpty = false := by
                cases sk with | nil => simp at hsk_ne | cons _ _ => rfl
              have hgood : ((evalValues db (S ++ [lv]) [] sk).any Option.isNone ||
                  (evalValues db (S ++ [lv]) [] sk).isEmpty) = false := by simp [hnf, hne]
              rw [Optimize.evalRecTrail_nonchainable_one (db et) (db tt) near far eid tk _ _ _ hgood hdisj]
              exact oneHopTrailSelect_agree db S lv et near far eid tt tk tc sk
                hsk_len hfar_len hnd hbelow)
        simpa [List.append_assoc] using hrep
      · split at h
        · -- minD = 0
          rename_i _ hcond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
            List.isEmpty_iff] at hcond
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, rfl⟩, rfl⟩, hsk_ne⟩, hsk_len⟩, hfar_len⟩, hnd⟩, hbelow⟩,
            ⟨⟨⟨hitems, hfilt⟩, hgrp⟩, hpost⟩⟩, rfl⟩, hsc_names⟩, hsc_below⟩ := hcond
          have hdisj := nonChainable_of_check hnc hchk
          have hrep := evalSelect_replaceItem_agreeAt db S d items pre0 post
            (.recTrail et near far eid tt tk tc 0 sk sc [] [])
            (.lateral (.unionAll allowed (zeroHopTrailSelect sk sc)
              (oneHopTrailSelect et near far tt tk tc sk S.length)))
            filter grp ord off lim allowed hitems hfilt hgrp hpost (fun lv _ => by
              simp only [evalItem, evalValueLists, evalKeyFilters, evalRecTrailKeyFiltered,
                List.isEmpty_nil, ↓reduceIte]
              rw [evalRecTrail_nonchainable_zero (db et) (db tt) near far eid tk _ _ _ hdisj]
              have hne : (evalValues db (S ++ [lv]) [] sk).isEmpty = false := by
                cases sk with | nil => simp at hsk_ne | cons _ _ => rfl
              have hlenS : (S ++ [lv]).length = S.length + 1 := by simp
              -- Evaluate the UNION ALL lateral
              simp only [evalSelect, List.map_append, List.map_map]
              have hq0 : (evalSelect db (S ++ [lv]) (zeroHopTrailSelect sk sc)).map
                  (lookupCell ∘ fun row => allowed.zip (row.map Prod.snd)) =
                  if (evalValues db (S ++ [lv]) [] sk).any Option.isNone then []
                  else [lookupCell (evalNamedExprs db (S ++ [lv]) [] sc)] := by
                simp only [zeroHopTrailSelect, evalSelect, evalFroms, orderRows_nil, window,
                  List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil]
                rw [holdsAll_isNotNull_eq,
                  evalValues_belowLevel db (S ++ [lv]) [] sk (by rw [hlenS]; exact hbelow)]
                cases (evalValues db (S ++ [lv]) [] sk).any Option.isNone with
                | true => simp
                | false =>
                  simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil, Function.comp_def,
                    evalItems_namedExprs]
                  rw [evalNamedExprs_flatBelowLevel db (S ++ [lv]) [] [] [[]] sc (by rw [hlenS]; exact hsc_below)]
                  have hfst : (evalNamedExprs db (S ++ [lv]) [] sc).map Prod.fst = allowed := by
                    have aux : ∀ (l : List (String × Expr)),
                        (evalNamedExprs db (S ++ [lv]) [] l).map Prod.fst = l.map Prod.fst := by
                      intro l; induction l with | nil => rfl | cons _ _ ih => simp [evalNamedExprs, ih]
                    rw [aux, hsc_names]
                  rw [← hfst, zip_map_snd_eq_self]
                  rfl
              have hq1 : (evalSelect db (S ++ [lv]) (oneHopTrailSelect et near far tt tk tc sk S.length)).map
                  (lookupCell ∘ fun row => allowed.zip (row.map Prod.snd)) =
                  evalItem db S lv (.lateral (oneHopTrailSelect et near far tt tk tc sk S.length)) := by
                simp only [evalItem]
                apply List.map_congr_left
                intro row hrow
                dsimp only [Function.comp_def]
                have hrfst : row.map Prod.fst = allowed := by
                  simp only [oneHopTrailSelect, evalSelect, orderRows_nil, window, List.drop_zero,
                    Bool.false_eq_true, ↓reduceIte, List.map_map, List.mem_map] at hrow
                  obtain ⟨p, _, rfl⟩ := hrow
                  dsimp only [Function.comp_def]
                  rw [evalItems_map_fst]
                  simp [allowed, List.map_map, Function.comp_def]
                rw [← hrfst, zip_map_snd_eq_self]
              rw [hq0, hq1]
              by_cases hnone : (evalValues db (S ++ [lv]) [] sk).any Option.isNone = true
              · simp only [hnone, Bool.true_or, ↓reduceIte, List.nil_append]
                have h2 := oneHopTrailSelect_agree db S lv et near far eid tt tk tc sk
                  hsk_len hfar_len hnd hbelow
                rw [recTrailStep_one_eq_nil_of_any_isNone _ _ _ _ _ _ _ _ hnone] at h2
                exact h2
              · have hnf : (evalValues db (S ++ [lv]) [] sk).any Option.isNone = false :=
                  Bool.eq_false_iff.mpr hnone
                simp only [hnf, hne, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact Forall2.append (.cons (fun _ _ => rfl) .nil)
                  (oneHopTrailSelect_agree db S lv et near far eid tt tk tc sk
                    hsk_len hfar_len hnd hbelow))
          simpa [List.append_assoc] using hrep
        · have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post
            (pre0 ++ [.item (.recTrail et near far eid tt tk tc minD sk sc prior kf)]) froms' h
          simpa [List.append_assoc] using this
    | table t =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post (pre0 ++ [.item (.table t)]) froms' h
      simpa [List.append_assoc] using this
    | derived q =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post (pre0 ++ [.item (.derived q)]) froms' h
      simpa [List.append_assoc] using this
    | lateral q =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post (pre0 ++ [.item (.lateral q)]) froms' h
      simpa [List.append_assoc] using this
    | unnest e =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post (pre0 ++ [.item (.unnest e)]) froms' h
      simpa [List.append_assoc] using this
    | magicRecTrail seed et near far eid tt tk tc minD kf =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post
        (pre0 ++ [.item (.magicRecTrail seed et near far eid tt tk tc minD kf)]) froms' h
      simpa [List.append_assoc] using this
    | reach et near far tt tk sk =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post
        (pre0 ++ [.item (.reach et near far tt tk sk)]) froms' h
      simpa [List.append_assoc] using this
    | minDepthReach et near far tt tk sk =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post
        (pre0 ++ [.item (.minDepthReach et near far tt tk sk)]) froms' h
      simpa [List.append_assoc] using this
    | windowAgg tbl pc wf wa =>
      simp only [findRecTrailReduce] at h
      have := findRecTrailReduce_sound hnc S d items filter grp ord off lim post
        (pre0 ++ [.item (.windowAgg tbl pc wf wa)]) froms' h
      simpa [List.append_assoc] using this

private theorem recTrailReduceStep_sound {db : Tables α}
    {nc : List ChainSpec}
    (hnc : HasNonChainable db nc) (S : Stack α) :
    ∀ {q q' : Select}, recTrailReduceStep nc S.length q = some q' →
      evalSelect db S q' = evalSelect db S q
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [recTrailReduceStep] at h
    cases hf : findRecTrailReduce nc S.length items filter grp [] froms with
    | none => simp [hf] at h
    | some froms' =>
      simp only [hf, Option.some.injEq] at h; subst h
      exact findRecTrailReduce_sound hnc S d items filter grp ord off lim froms [] froms' hf
  | .unionAll .., _, h => by simp [recTrailReduceStep] at h

private theorem recTrailReduceLoop_sound {db : Tables α}
    {nc : List ChainSpec}
    (hnc : HasNonChainable db nc) (S : Stack α) :
    ∀ (n : Nat) (q : Select), evalSelect db S (recTrailReduceLoop nc S.length n q) = evalSelect db S q
  | 0, _ => rfl
  | n + 1, q => by
    unfold recTrailReduceLoop
    cases h : recTrailReduceStep nc S.length q with
    | none => rfl
    | some q' =>
      rw [recTrailReduceLoop_sound hnc S n q', recTrailReduceStep_sound hnc S h]

/-- **`recTrailReduceSql_sound`**: reducing non-chainable `WITH RECURSIVE` trails to
non-recursive SQL preserves exact `evalQuery db` semantics (rows, multiplicities, and order). -/
theorem recTrailReduceSql_sound {db : Tables α}
    {nc : List ChainSpec}
    (hnc : HasNonChainable db nc) (q : Query) :
    evalQuery db (recTrailReduceSql nc q) = evalQuery db q :=
  evalSelect_transformBottomUp (reduceEmptyRecTrailItem_sound hnc)
    (fun S q => by
      cases q with
      | mk _ _ froms _ _ _ _ _ => exact recTrailReduceLoop_sound hnc S froms.length _
      | unionAll _ _ _ => rfl) [] q

/-- Unconditional specialization (`nc = []`): reduces empty-key and mismatched-arity
recursive trails on EVERY database with zero extra hypotheses. -/
theorem recTrailReduceSql_unconditional_sound (db : Tables α) (q : Query) :
    evalQuery db (recTrailReduceSql [] q) = evalQuery db q :=
  recTrailReduceSql_sound (hasNonChainable_nil db) q

end RecTrailReduceSound

/-! ### Checked wrapper matching `Pipeline.lean` -/

/-- Checked non-chainable recursive trail reduction preserving `ResultContract m`. -/
def recTrailReduceChecked (m : Mapping)
    (nc : List ChainSpec) (q : Query) : Query :=
  checkedQuery m q (recTrailReduceSql nc q)

theorem recTrailReduceChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α)
    (nc : List ChainSpec)
    (hnc : HasNonChainable db nc) (q : Query) :
    evalQuery db (recTrailReduceChecked m nc q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (recTrailReduceSql_sound hnc q)

theorem recTrailReduceChecked_outputNames (m : Mapping)
    (nc : List ChainSpec) (q : Query) :
    (recTrailReduceChecked m nc q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (recTrailReduceSql_outputNames nc q)

theorem ResultContract_recTrailReduceChecked {m : Mapping}
    {nc : List ChainSpec} {q : Query}
    (h : ResultContract m q) :
    ResultContract m (recTrailReduceChecked m nc q) :=
  ResultContract_checkedQuery h

end CypherLean.Sql
