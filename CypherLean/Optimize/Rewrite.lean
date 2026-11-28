import CypherLean.Sql
import CypherLean.Proof.Output

/-!
# Certified SQL Optimizer (`RewritesTo` and `optimization_correct`)

Defines an inductive rewrite relation `RewritesTo : Sql.Select → Sql.Select → Prop`
on the positional `Sql.Select` IR, proves `rewritesTo_sound` (every derivation
preserves `evalSelect` row-for-row with identical multiplicities and order),
and implements a derivation-emitting optimizer:

    optimize : Sql.Select → { q' : Sql.Select // RewritesTo q q' }

so `optimization_correct` holds automatically for every query the optimizer
produces.
-/

namespace CypherLean.Sql

open CypherLean

/-- Helper: is `e` a literal `TRUE`? -/
def Expr.isTrueLit : Expr → Bool
  | .lit (.bool true) => true
  | _ => false

/-- Helper: identity projection over column names `names` reading from `(lvl, 0)`. -/
def identityItems (lvl : Nat) (names : List String) : List (Expr × String) :=
  names.map fun n => (.col lvl 0 n, n)

/-- Sound rewrite relation on `Sql.Select`. -/
inductive RewritesTo : Select → Select → Prop where
  | refl (q : Select) : RewritesTo q q
  | trans {a b c : Select} : RewritesTo a b → RewritesTo b c → RewritesTo a c
  /-- Drop a `WHERE TRUE` conjunct. -/
  | dropTrueFilter (d items froms rest grp ord off lim) :
      RewritesTo
        (.mk d items froms (.lit (.bool true) :: rest) grp ord off lim)
        (.mk d items froms rest grp ord off lim)
  /-- Swap two adjacent `WHERE` conjuncts. -/
  | swapFilters (d items froms c₁ c₂ rest grp ord off lim) :
      RewritesTo
        (.mk d items froms (c₁ :: c₂ :: rest) grp ord off lim)
        (.mk d items froms (c₂ :: c₁ :: rest) grp ord off lim)
  /-- Split a conjunctive `WHERE (c₁ AND c₂)` into two conjuncts. -/
  | splitFilter (d items froms c₁ c₂ rest grp ord off lim) :
      RewritesTo
        (.mk d items froms (.and c₁ c₂ :: rest) grp ord off lim)
        (.mk d items froms (c₁ :: c₂ :: rest) grp ord off lim)
  /-- Merge two adjacent `WHERE` conjuncts into `c₁ AND c₂`. -/
  | mergeFilters (d items froms c₁ c₂ rest grp ord off lim) :
      RewritesTo
        (.mk d items froms (c₁ :: c₂ :: rest) grp ord off lim)
        (.mk d items froms (.and c₁ c₂ :: rest) grp ord off lim)
  /-- Rewrite the `WHERE` filter list to any semantically equivalent filter list. -/
  | filterEquiv (d items froms f₁ f₂ grp ord off lim) :
      (∀ {α} [Scalar α] [DecidableEq α] (db : Tables α) (S : Stack α),
        holdsAll db S f₁ = holdsAll db S f₂) →
      RewritesTo
        (.mk d items froms f₁ grp ord off lim)
        (.mk d items froms f₂ grp ord off lim)
  /-- Eliminate a redundant outer identity projection over a derived table
  with distinct output column names (at top level `lvl = 0`). -/
  | dropIdentityDerived (inner : Select) (names : List String) :
      names = inner.outputNames →
      names.Nodup →
      (∀ {α} [Scalar α] [DecidableEq α] (db : Tables α) (S : Stack α) (o : OutRow α),
        o ∈ evalSelect db S inner → o.map Prod.fst = names) →
      RewritesTo
        (.mk false (identityItems 0 names) [.item (.derived inner)] [] none [] 0 none)
        inner
  /-- Congruence for `UNION ALL` left branch. -/
  | unionAllL (names : List String) {a a' : Select} (b : Select) :
      RewritesTo a a' → RewritesTo (.unionAll names a b) (.unionAll names a' b)
  /-- Congruence for `UNION ALL` right branch. -/
  | unionAllR (names : List String) (a : Select) {b b' : Select} :
      RewritesTo b b' → RewritesTo (.unionAll names a b) (.unionAll names a b')

/-! ## Soundness of `RewritesTo` -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem isTrue_andCell_eq (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

private theorem holdsAll_true_cons (db : Tables α) (S : Stack α) (rest : List Expr) :
    holdsAll db S (.lit (.bool true) :: rest) = holdsAll db S rest := by
  simp [holdsAll, evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]

private theorem holdsAll_swap (db : Tables α) (S : Stack α) (c₁ c₂ : Expr) (rest : List Expr) :
    holdsAll db S (c₁ :: c₂ :: rest) = holdsAll db S (c₂ :: c₁ :: rest) := by
  simp only [holdsAll]
  rw [← Bool.and_assoc, Bool.and_comm (isTrue (evalExpr db S [] c₁)), Bool.and_assoc]

private theorem holdsAll_and (db : Tables α) (S : Stack α) (c₁ c₂ : Expr) (rest : List Expr) :
    holdsAll db S (.and c₁ c₂ :: rest) = holdsAll db S (c₁ :: c₂ :: rest) := by
  simp only [holdsAll, evalExpr, isTrue_andCell_eq, Bool.and_assoc]

omit [Scalar α] [DecidableEq α] in
private theorem lookupCell_mem {r : OutRow α} (nd : (r.map Prod.fst).Nodup)
    {c : String × Option α} (hc : c ∈ r) : lookupCell r c.1 = c.2 := by
  induction r with
  | nil => cases hc
  | cons a rest ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hc with rfl | hm
    · simp [lookupCell]
    · have hn : a.1 ≠ c.1 := fun h => hne (h ▸ List.mem_map_of_mem hm)
      simpa [lookupCell, hn] using ih htail hm

private theorem evalItems_identity (db : Tables α) (r : OutRow α) (nd : (r.map Prod.fst).Nodup) :
    evalItems db [[lookupCell r]] [[lookupCell r]] (identityItems 0 (r.map Prod.fst)) = r := by
  have aux (xs : OutRow α) (h : ∀ c ∈ xs, c ∈ r) :
      evalItems db [[lookupCell r]] [[lookupCell r]]
        (List.map (fun n => (Expr.col 0 0 n, n)) (xs.map Prod.fst)) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons, evalItems, evalExpr, lookupCol, List.getElem?_cons_zero]
      rw [ih (fun c hc => h c (by simp [hc]))]
      exact congrArg (· :: xs) (Prod.ext rfl (lookupCell_mem nd (h a (by simp))))
  exact aux r (fun _ => id)

omit [DecidableEq α] in
private theorem orderRows_nil_eq (rows : List (OutRow α)) : orderRows [] rows = rows :=
  sortBy_never rows

/-- **Soundness of top-level SQL rewrites (`rewritesTo_sound`):**
Every derivation `RewritesTo q₁ q₂` preserves `evalQuery` row-for-row. -/
theorem rewritesTo_sound {q₁ q₂ : Select} (h : RewritesTo q₁ q₂)
    (db : Tables α) : evalQuery db q₁ = evalQuery db q₂ := by
  induction h with
  | refl _ => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | dropTrueFilter d items froms rest grp ord off lim =>
    rcases grp with _ | (_ | ⟨_, _⟩) <;>
    · simp only [evalQuery, evalSelect]
      have hf : (fun lv => holdsAll db ([] ++ [lv]) (.lit (.bool true) :: rest)) =
          (fun lv => holdsAll db ([] ++ [lv]) rest) :=
        funext fun lv => holdsAll_true_cons db _ rest
      rw [hf]
  | swapFilters d items froms c₁ c₂ rest grp ord off lim =>
    rcases grp with _ | (_ | ⟨_, _⟩) <;>
    · simp only [evalQuery, evalSelect]
      have hf : (fun lv => holdsAll db ([] ++ [lv]) (c₁ :: c₂ :: rest)) =
          (fun lv => holdsAll db ([] ++ [lv]) (c₂ :: c₁ :: rest)) :=
        funext fun lv => holdsAll_swap db _ c₁ c₂ rest
      rw [hf]
  | splitFilter d items froms c₁ c₂ rest grp ord off lim =>
    rcases grp with _ | (_ | ⟨_, _⟩) <;>
    · simp only [evalQuery, evalSelect]
      have hf : (fun lv => holdsAll db ([] ++ [lv]) (.and c₁ c₂ :: rest)) =
          (fun lv => holdsAll db ([] ++ [lv]) (c₁ :: c₂ :: rest)) :=
        funext fun lv => holdsAll_and db _ c₁ c₂ rest
      rw [hf]
  | mergeFilters d items froms c₁ c₂ rest grp ord off lim =>
    rcases grp with _ | (_ | ⟨_, _⟩) <;>
    · simp only [evalQuery, evalSelect]
      have hf : (fun lv => holdsAll db ([] ++ [lv]) (c₁ :: c₂ :: rest)) =
          (fun lv => holdsAll db ([] ++ [lv]) (.and c₁ c₂ :: rest)) :=
        funext fun lv => (holdsAll_and db _ c₁ c₂ rest).symm
      rw [hf]
  | filterEquiv d items froms f₁ f₂ grp ord off lim heq =>
    rcases grp with _ | (_ | ⟨_, _⟩) <;>
    · simp only [evalQuery, evalSelect]
      have hf : (fun lv => holdsAll db ([] ++ [lv]) f₁) =
          (fun lv => holdsAll db ([] ++ [lv]) f₂) :=
        funext fun lv => heq db ([] ++ [lv])
      rw [hf]
  | dropIdentityDerived inner names _ hnd hrows =>
    simp only [evalQuery, evalSelect, evalFroms, evalItem, holdsAll, window, orderRows_nil_eq,
      Bool.false_eq_true, if_false, List.drop_zero, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.map_map, Function.comp_def,
      List.filter_eq_self.mpr (fun _ _ => rfl)]
    apply Eq.trans _ (List.map_id (evalSelect db [] inner))
    apply List.map_congr_left
    intro o ho
    have hn := hrows db [] o ho
    rw [← hn]
    exact evalItems_identity db o (hn ▸ hnd)
  | unionAllL names b _ ih =>
    simp only [evalQuery, evalSelect] at ih ⊢
    rw [ih]
  | unionAllR names a _ ih =>
    simp only [evalQuery, evalSelect] at ih ⊢
    rw [ih]

end Soundness

/-! ## Derivation-Emitting Optimizer -/

/-- Normalize a single `WHERE` conjunct onto an accumulator:
drops `TRUE` literals and flattens nested `AND`. Structurally recursive. -/
def simplifyFilterHead : Expr → List Expr → List Expr
  | .lit (.bool true), acc => acc
  | .and a b, acc => simplifyFilterHead a (simplifyFilterHead b acc)
  | c, acc => c :: acc

/-- Normalize a `WHERE` filter list: drop `TRUE` literals and flatten `AND`. -/
def simplifyFilters : List Expr → List Expr
  | [] => []
  | c :: rest => simplifyFilterHead c (simplifyFilters rest)

theorem holdsAll_simplifyFilterHead {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ (c : Expr) (acc : List Expr),
      holdsAll db S (simplifyFilterHead c acc) = holdsAll db S (c :: acc)
  | .lit (.bool true), acc => (holdsAll_true_cons db S acc).symm
  | .and a b, acc => by
    simp only [simplifyFilterHead]
    rw [holdsAll_simplifyFilterHead db S a, holdsAll_and]
    simp only [holdsAll]
    rw [holdsAll_simplifyFilterHead db S b]
    rfl
  | .lit (.bool false), _ | .lit (.int _), _ | .lit (.float _), _ | .lit (.string _), _ | .lit .null, _
  | .col _ _ _, _ | .cmp _ _ _, _ | .arith _ _ _, _ | .or _ _, _
  | .not _, _ | .isNull _, _ | .isNotNull _, _ | .caseWhen _ _, _
  | .array _, _ | .size _, _ | .abs _, _ | .strPred _ _ _, _ | .fn _ _, _ | .countStar, _ | .agg _ _, _
  | .exists _, _ | .sub _, _ => rfl

theorem holdsAll_simplifyFilters {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ (fs : List Expr), holdsAll db S (simplifyFilters fs) = holdsAll db S fs
  | [] => rfl
  | c :: rest => by
    simp only [simplifyFilters]
    rw [holdsAll_simplifyFilterHead]
    simp only [holdsAll, holdsAll_simplifyFilters db S rest]

/-- Prove `RewritesTo` for `simplifyFilters` on any `SELECT`. -/
theorem rewritesTo_simplifyFilters (d items froms grp ord off lim) (fs : List Expr) :
    RewritesTo (.mk d items froms fs grp ord off lim)
      (.mk d items froms (simplifyFilters fs) grp ord off lim) :=
  .filterEquiv d items froms fs (simplifyFilters fs) grp ord off lim
    (fun db S => (holdsAll_simplifyFilters db S fs).symm)

/-- Production certified SQL optimizer: returns an optimized `Sql.Select`
together with its `RewritesTo` soundness derivation. -/
def optimize : (q : Select) → { q' : Select // RewritesTo q q' }
  | .mk d items froms filter grp ord off lim =>
    ⟨.mk d items froms (simplifyFilters filter) grp ord off lim,
      rewritesTo_simplifyFilters d items froms grp ord off lim filter⟩
  | .unionAll names a b =>
    let ⟨a', ha⟩ := optimize a
    let ⟨b', hb⟩ := optimize b
    ⟨.unionAll names a' b', .trans (.unionAllL names b ha) (.unionAllR names a' hb)⟩

/-- Plain optimized SQL query. -/
def optimizeSql (q : Select) : Select := (optimize q).1

/-- **Optimization correctness (`optimization_correct`):**
For every SQL query `q` and every database `db`, `optimizeSql q` produces
the exact same rows, multiplicities, and order as `q`. -/
theorem optimization_correct {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    evalQuery db (optimizeSql q) = evalQuery db q :=
  (rewritesTo_sound (optimize q).2 db).symm

/-- `optimizeSql` preserves declared output column names. -/
theorem optimizeSql_outputNames : ∀ (q : Select), (optimizeSql q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

private theorem checkExprs_simplifyFilterHead (m : Mapping) (s : List (List (List (String × OutputType)))) :
    ∀ (c : Expr) (acc : List Expr),
      checkExprs m s true (simplifyFilterHead c acc) = checkExprs m s true (c :: acc)
  | .lit (.bool true), acc => (checkExprs_true_cons m s acc).symm
  | .and a b, acc => by
    simp only [simplifyFilterHead]
    rw [checkExprs_simplifyFilterHead m s a, checkExprs_and_cons]
    change (do
      let ta ← a.outputType m s
      guard (!true || ta.isPredicate)
      checkExprs m s true (simplifyFilterHead b acc)) =
      (do
      let ta ← a.outputType m s
      guard (!true || ta.isPredicate)
      checkExprs m s true (b :: acc))
    rw [checkExprs_simplifyFilterHead m s b]
  | .lit (.bool false), _ | .lit (.int _), _ | .lit (.float _), _ | .lit (.string _), _ | .lit .null, _
  | .col _ _ _, _ | .cmp _ _ _, _ | .arith _ _ _, _ | .or _ _, _
  | .not _, _ | .isNull _, _ | .isNotNull _, _ | .caseWhen _ _, _
  | .array _, _ | .size _, _ | .abs _, _ | .strPred _ _ _, _ | .fn _ _, _ | .countStar, _ | .agg _ _, _
  | .exists _, _ | .sub _, _ => rfl

private theorem checkExprs_simplifyFilters (m : Mapping) (s : List (List (List (String × OutputType)))) :
    ∀ (fs : List Expr), checkExprs m s true (simplifyFilters fs) = checkExprs m s true fs
  | [] => rfl
  | c :: rest => by
    simp only [simplifyFilters]
    rw [checkExprs_simplifyFilterHead]
    change (do
      let tc ← c.outputType m s
      guard (!true || tc.isPredicate)
      checkExprs m s true (simplifyFilters rest)) =
      (do
      let tc ← c.outputType m s
      guard (!true || tc.isPredicate)
      checkExprs m s true rest)
    rw [checkExprs_simplifyFilters m s rest]

/-- `optimizeSql` preserves the static `outputSchema`. -/
theorem optimizeSql_outputSchema (m : Mapping) (S : List (List (List (String × OutputType)))) :
    ∀ (q : Select), (optimizeSql q).outputSchema m S = q.outputSchema m S
  | .mk d items froms fs grp ord off lim =>
    Select.outputSchema_filter_congr m S d items froms (simplifyFilters fs) fs grp ord off lim
      (fun s => checkExprs_simplifyFilters m s fs)
  | .unionAll names a b =>
    Select.outputSchema_unionAll_congr m S names (optimizeSql a) a (optimizeSql b) b
      (optimizeSql_outputSchema m S a) (optimizeSql_outputSchema m S b)

/-- `optimizeSql` preserves `ResultContract`. -/
theorem ResultContract_optimize {m : Mapping} {q : Select} (h : ResultContract m q) :
    ResultContract m (optimizeSql q) := by
  induction h with
  | @select d items froms cond grp ord off lim hsch hnd hval hord =>
    refine .select ?_ hnd hval hord
    rw [show (Select.mk d items froms (simplifyFilters cond) grp ord off lim).outputSchema m [] =
        (Select.mk d items froms cond grp ord off lim).outputSchema m [] from
      Select.outputSchema_filter_congr m [] d items froms (simplifyFilters cond) cond grp ord off lim
        (fun s => checkExprs_simplifyFilters m s cond)]
    exact hsch
  | @unionAll names a b left right ha hb hna hnb hsa hsb hcomp ihA ihB =>
    change ResultContract m (.unionAll names (optimizeSql a) (optimizeSql b))
    refine .unionAll ihA ihB ?_ ?_ ?_ ?_ hcomp
    · rw [optimizeSql_outputNames]; exact hna
    · rw [optimizeSql_outputNames]; exact hnb
    · rw [optimizeSql_outputSchema]; exact hsa
    · rw [optimizeSql_outputSchema]; exact hsb

end CypherLean.Sql
