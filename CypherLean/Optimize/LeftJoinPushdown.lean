import CypherLean.Proof.Frag
import CypherLean.Optimize.DerivedFlatten
import CypherLean.Optimize.OuterToInner

/-!
# Formally Verified Outer-Join-Aware Predicate Pushdown (`pred.pushdown-join`)

Two exact `evalQuery`-preserving predicate pushdown rewrites aware of `LEFT JOIN`:

1. **Preserved-side `WHERE` strengthening into `LEFT JOIN` `ON`** (`strengthenLeftJoinSelect`):
   When a `Select` has `.leftJoin rItems onCond` at FROM offset `ljPos` and `WHERE`
   contains a conjunct `c` that references only preserved-side positions `p < ljPos`
   at the current level (or outer levels) and contains no top-level aggregates,
   strengthen `onCond` to `.and onCond c` (while keeping `c` in `WHERE`).
   Duplicates already present in `splitAnd onCond` and trivial `.lit (.bool true)`
   are skipped so the rewrite is idempotent.

2. **Multi-item `FROM` derived-table predicate pushdown** (`pushdownDerivedFromsSelect`):
   When a `Select` has a top-level `.item (.derived inner)` at any position `pos`
   in `froms` (including the preserved side of a `LEFT JOIN`), where `inner` has no
   `ORDER BY`, `OFFSET 0`, `LIMIT none`, and `groupBy` is either `none` (plain or
   `DISTINCT`) or `some (k :: ks)` (non-empty `GROUP BY`, plain or `DISTINCT`),
   push `WHERE` conjuncts referencing only `(lvl, pos, col)` and outer levels
   (with every referenced projected column pure and, for `GROUP BY`, a grouping key)
   into `inner`'s `WHERE` and remove them from the outer `WHERE`.

Main theorems:
- `leftJoinPushdown_sound`: exact preservation of `evalQuery db` (rows,
  multiplicities, and order) on every database.
- `leftJoinPushdown_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Helpers -/

/-- Returns `true` iff `e` is the trivial boolean literal `TRUE`. -/
def isTrivialTrue : Expr → Bool
  | .lit (.bool true) => true
  | _ => false

mutual
/-- Returns `true` iff `e` contains no top-level aggregate (`countStar` or `agg`).
Subqueries (`exists`, `sub`) have their own aggregation scope and are allowed. -/
def exprNoAgg : Expr → Bool
  | .col _ _ _ | .lit _ | .exists _ | .sub _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprNoAgg a && exprNoAgg b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => exprNoAgg a
  | .caseWhen arms o => armsNoAgg arms && exprNoAgg o
  | .fn _ args | .array args => exprsNoAgg args
  | .countStar | .agg _ _ => false

def exprsNoAgg : List Expr → Bool
  | [] => true
  | e :: es => exprNoAgg e && exprsNoAgg es

def armsNoAgg : List (Expr × Expr) → Bool
  | [] => true
  | (c, t) :: rest => exprNoAgg c && exprNoAgg t && armsNoAgg rest
end

mutual
/-- Returns `true` iff `e` contains at least one column reference at `(lvl, pos, _)`. -/
def exprHasPos (lvl pos : Nat) : Expr → Bool
  | .col l p _ => l == lvl && p == pos
  | .lit _ | .countStar | .exists _ | .sub _ => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprHasPos lvl pos a || exprHasPos lvl pos b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    exprHasPos lvl pos a
  | .caseWhen arms o => armsHasPos lvl pos arms || exprHasPos lvl pos o
  | .fn _ args | .array args => exprsHasPos lvl pos args

def exprsHasPos (lvl pos : Nat) : List Expr → Bool
  | [] => false
  | e :: es => exprHasPos lvl pos e || exprsHasPos lvl pos es

def armsHasPos (lvl pos : Nat) : List (Expr × Expr) → Bool
  | [] => false
  | (c, t) :: rest => exprHasPos lvl pos c || exprHasPos lvl pos t || armsHasPos lvl pos rest
end

/-- Substitute `(lvl, pos, c)` with `lookupItemExpr iitems c` (or `.lit .null` if absent). -/
def substDerivedColAt (lvl pos : Nat) (iitems : List (Expr × String)) :
    Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl && p == pos then
      match lookupItemExpr iitems c with
      | some e => e
      | none => .lit .null
    else .col l p c

/-- Check that `e` is pure, mentions position `pos` at level `lvl`, and every
level-`lvl` reference is `(lvl, pos, c)` whose projected expression `ie` in
`iitems` satisfies `pred ie`, while all other references are at levels `< lvl`. -/
def filterPushableAt (lvl pos : Nat) (iitems : List (Expr × String))
    (pred : Expr → Bool) (e : Expr) : Bool :=
  exprPure e && exprHasPos lvl pos e &&
  Expr.allCols none (fun l p c =>
    if l == lvl then
      p == pos && match lookupItemExpr iitems c with
        | some ie => pred ie
        | none => true
    else l < lvl) (lvl + 1) e

/-! ## Rewrite A: Preserved-side `WHERE` strengthening into `LEFT JOIN` `ON` -/

/-- Conjoin every eligible preserved-side `WHERE` conjunct onto `on`, skipping
trivial `TRUE` and conjuncts already present in `splitAnd acc`. -/
def strengthenOn (lvl pos : Nat) (filter : List Expr) (on : Expr) : Expr :=
  filter.foldl (fun acc c =>
    if !isTrivialTrue c && exprNoAgg c && c.scoped lvl pos lvl &&
        !(splitAnd acc).any (exprEq c) then
      .and acc c
    else acc) on

/-- Walk `froms` left-to-right, strengthening each `.leftJoin`'s `ON` condition
with preserved-side conjuncts from `filter`. -/
def strengthenLeftJoins (lvl pos : Nat) (filter : List Expr) : List From → List From
  | [] => []
  | .item i :: rest => .item i :: strengthenLeftJoins lvl (pos + 1) filter rest
  | .leftJoin is on :: rest =>
    let on' := strengthenOn lvl pos filter on
    .leftJoin is on' :: strengthenLeftJoins lvl (pos + is.length) filter rest

/-- Apply preserved-side `WHERE` strengthening into `LEFT JOIN` `ON` on one `Select`. -/
def strengthenLeftJoinSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items (strengthenLeftJoins lvl 0 filter froms) filter grp ord off lim
  | q@(.unionAll ..) => q

/-! ## Rewrite B: Push `WHERE` predicates into top-level `.item (.derived ...)` -/

/-- Walk `froms` left-to-right, pushing eligible `WHERE` conjuncts into any
top-level `.item (.derived ...)` (including those on the preserved side of a
`LEFT JOIN`) and removing pushed conjuncts from the outer `WHERE`. -/
def pushdownDerivedFroms (lvl pos : Nat) (filter : List Expr) :
    List From → List From × List Expr
  | [] => ([], filter)
  | .item (.derived (.mk idist iitems ifroms ifilt none [] 0 none)) :: rest =>
    let projPred (ie : Expr) : Bool :=
      exprPure ie && Expr.allCols none (fun l _ _ => l <= lvl) 0 ie
    let part := filter.partition (filterPushableAt lvl pos iitems projPred)
    if part.1.isEmpty then
      let (fs', flt') := pushdownDerivedFroms lvl (pos + 1) filter rest
      (.item (.derived (.mk idist iitems ifroms ifilt none [] 0 none)) :: fs', flt')
    else
      let pushed := exprsMapCols none (substDerivedColAt lvl pos iitems) (lvl + 1) part.1
      let inner' := Select.mk idist iitems ifroms (ifilt ++ pushed) none [] 0 none
      let (fs', flt') := pushdownDerivedFroms lvl (pos + 1) part.2 rest
      (.item (.derived inner') :: fs', flt')
  | .item (.derived (.mk idist iitems ifroms ifilt (some (k :: ks)) [] 0 none)) :: rest =>
    let keyPred (ie : Expr) : Bool :=
      exprPure ie && Expr.allCols none (fun l _ _ => l <= lvl) 0 ie &&
      (k :: ks).any (exprEq ie)
    let part := filter.partition (filterPushableAt lvl pos iitems keyPred)
    if part.1.isEmpty then
      let (fs', flt') := pushdownDerivedFroms lvl (pos + 1) filter rest
      (.item (.derived (.mk idist iitems ifroms ifilt (some (k :: ks)) [] 0 none)) :: fs', flt')
    else
      let pushed := exprsMapCols none (substDerivedColAt lvl pos iitems) (lvl + 1) part.1
      let inner' := Select.mk idist iitems ifroms (ifilt ++ pushed) (some (k :: ks)) [] 0 none
      let (fs', flt') := pushdownDerivedFroms lvl (pos + 1) part.2 rest
      (.item (.derived inner') :: fs', flt')
  | .item i :: rest =>
    let (fs', flt') := pushdownDerivedFroms lvl (pos + 1) filter rest
    (.item i :: fs', flt')
  | .leftJoin is on :: rest =>
    let (fs', flt') := pushdownDerivedFroms lvl (pos + is.length) filter rest
    (.leftJoin is on :: fs', flt')

/-- Apply multi-item derived-table predicate pushdown on one `Select`. -/
def pushdownDerivedFromsSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let (froms', filter') := pushdownDerivedFroms lvl 0 filter froms
    .mk d items froms' filter' grp ord off lim
  | q@(.unionAll ..) => q

/-! ## Combined Pass -/

/-- Apply both outer-join-aware predicate pushdown rewrites to one `Select`. -/
def leftJoinPushdownSelect (lvl : Nat) (s : Select) : Select :=
  strengthenLeftJoinSelect lvl (pushdownDerivedFromsSelect lvl s)

/-- **`leftJoinPushdown`**: bottom-up outer-join-aware predicate pushdown across
the whole query (derived tables, `LATERAL`, `EXISTS`, scalar subqueries, and
`UNION ALL`). -/
def leftJoinPushdown (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) leftJoinPushdownSelect 0

/-! ## Output Names -/

theorem strengthenLeftJoinSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (strengthenLeftJoinSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem pushdownDerivedFromsSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (pushdownDerivedFromsSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem leftJoinPushdownSelect_outputNames (lvl : Nat) (q : Select) :
    (leftJoinPushdownSelect lvl q).outputNames = q.outputNames := by
  unfold leftJoinPushdownSelect
  rw [strengthenLeftJoinSelect_outputNames, pushdownDerivedFromsSelect_outputNames]

theorem leftJoinPushdown_outputNames (q : Query) :
    (leftJoinPushdown q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ leftJoinPushdownSelect_outputNames 0 q

/-! ## Soundness Proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ### Part A: Soundness of `strengthenLeftJoinSelect` -/

private theorem isTrue_andCell_eq' (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [andCell, isTrue, truthOf, boolCell]
  cases ha : a.bind Scalar.truth <;> cases hb : b.bind Scalar.truth
  · rfl
  · rename_i bb; cases bb <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba; cases ba <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba bb; cases ba <;> cases bb <;> simp [and3, Scalar.truth_ofBool]

private theorem holdsAll_false_of_mem (db : Tables α) (S : Stack α) {c : Expr}
    (hc : isTrue (evalExpr db S [] c) = false) :
    ∀ {fs : List Expr}, c ∈ fs → holdsAll db S fs = false
  | [], h => by cases h
  | e :: rest, h => by
    simp only [holdsAll]
    rcases List.mem_cons.mp h with rfl | hrest
    · rw [hc]; rfl
    · rw [holdsAll_false_of_mem db S hc hrest, Bool.and_false]

private theorem filter_eq_nil_of_all_false' {p : β → Bool} :
    ∀ {xs : List β}, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: rest, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact filter_eq_nil_of_all_false' (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem strengthenOn_eq_of_sat (db : Tables α) (S : Stack α)
    (lv ext : Level α) (pos : Nat) (hlen : lv.length = pos) :
    ∀ (cs : List Expr) (acc : Expr),
      (∀ c ∈ cs, c.scoped S.length pos S.length = true →
        isTrue (evalExpr db (S ++ [lv]) [] c) = true) →
      isTrue (evalExpr db (S ++ [lv ++ ext]) [] (strengthenOn S.length pos cs acc)) =
      isTrue (evalExpr db (S ++ [lv ++ ext]) [] acc)
  | [], acc, _ => rfl
  | c :: rest, acc, hsat => by
    simp only [strengthenOn, List.foldl_cons]
    have hrest : ∀ x ∈ rest, x.scoped S.length pos S.length = true →
        isTrue (evalExpr db (S ++ [lv]) [] x) = true :=
      fun x hx => hsat x (List.mem_cons_of_mem c hx)
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hsc : c.scoped S.length pos S.length = true := hcond.1.2
      refine (strengthenOn_eq_of_sat db S lv ext pos hlen rest (.and acc c) hrest).trans ?_
      simp only [evalExpr, isTrue_andCell_eq']
      rw [evalExpr_grow db S lv ext pos (Nat.le_of_eq hlen.symm) c hsc]
      rw [hsat c List.mem_cons_self hsc, Bool.and_true]
    · exact strengthenOn_eq_of_sat db S lv ext pos hlen rest acc hrest

private theorem strengthenLeftJoins_sound (db : Tables α) (S : Stack α) (filter : List Expr) :
    ∀ (froms : List From) (pos : Nat) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos) →
      (evalFroms db S (strengthenLeftJoins S.length pos filter froms) acc).filter
        (fun lv => holdsAll db (S ++ [lv]) filter) =
      (evalFroms db S froms acc).filter
        (fun lv => holdsAll db (S ++ [lv]) filter)
  | [], _, _, _ => rfl
  | .item i :: rest, pos, acc, hlen => by
    simp only [strengthenLeftJoins, evalFroms]
    have hlen' : ∀ lv ∈ acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]),
        lv.length = pos + 1 := by
      intro lv hlv
      obtain ⟨lv0, hlv0, hmem⟩ := List.mem_flatMap.mp hlv
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp hmem
      simp [hlen lv0 hlv0]
    exact strengthenLeftJoins_sound db S filter rest (pos + 1) _ hlen'
  | .leftJoin is on :: rest, pos, acc, hlen => by
    simp only [strengthenLeftJoins, evalFroms]
    let rest' := strengthenLeftJoins S.length (pos + is.length) filter rest
    let on' := strengthenOn S.length pos filter on
    rw [evalFroms_flatMap db S rest', List.flatMap_assoc, List.filter_flatMap]
    rw [evalFroms_flatMap db S rest, List.flatMap_assoc, List.filter_flatMap]
    apply flatMap_congr'
    intro lv hlv
    have hlv_len : lv.length = pos := hlen lv hlv
    by_cases hsat : ∀ c ∈ filter, c.scoped S.length pos S.length = true →
        isTrue (evalExpr db (S ++ [lv]) [] c) = true
    · -- Preserved-side row `lv` satisfies all scoped filter conjuncts: `ms' = ms`.
      have hfilt_eq :
          (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) =
          (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
        apply List.filter_congr
        intro lv' hlv'
        obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S is lv lv' hlv'
        exact strengthenOn_eq_of_sat db S lv ext pos hlv_len filter on hsat
      rw [hfilt_eq]
      let step :=
        let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms
      have hstep_len : ∀ lv' ∈ step, lv'.length = pos + is.length := by
        intro lv' hlv'
        dsimp only [step] at hlv'
        split at hlv'
        · simp only [List.mem_singleton] at hlv'; subst hlv'; simp [hlv_len]
        · obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S is lv lv' (List.mem_filter.mp hlv').1
          simp [hlv_len, hext]
      rw [← evalFroms_flatMap db S rest' step, ← evalFroms_flatMap db S rest step]
      exact strengthenLeftJoins_sound db S filter rest (pos + is.length) step hstep_len
    · -- Some scoped conjunct `c ∈ filter` is false on `lv`: both sides filter to `[]`.
      have hex : ∃ c ∈ filter, c.scoped S.length pos S.length = true ∧
          isTrue (evalExpr db (S ++ [lv]) [] c) = false :=
        Classical.byContradiction fun hnone => hsat fun c hc hsc => by
          cases hval : isTrue (evalExpr db (S ++ [lv]) [] c)
          · exact absurd ⟨c, hc, hsc, hval⟩ hnone
          · rfl
      obtain ⟨c, hc_mem, hc_sc, hc_false⟩ := hex
      have hkill : ∀ (fs : List From) (o : Expr),
          ((let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] o)
            if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms).flatMap
              fun x => evalFroms db S fs [x]).filter
            (fun lv'' => holdsAll db (S ++ [lv'']) filter) = [] := by
        intro fs o
        apply filter_eq_nil_of_all_false'
        intro lv'' hlv''
        obtain ⟨x, hx, hrest⟩ := List.mem_flatMap.mp hlv''
        have hx_pre : ∃ e1, x = lv ++ e1 := by
          dsimp only at hx
          split at hx
          · simp only [List.mem_singleton] at hx; exact ⟨_, hx⟩
          · obtain ⟨e1, he1, _⟩ := crossItems_prefix db S is lv x (List.mem_filter.mp hx).1
            exact ⟨e1, he1⟩
        obtain ⟨e1, rfl⟩ := hx_pre
        obtain ⟨e2, rfl, _⟩ := evalFroms_prefix db S fs (lv ++ e1) lv'' hrest
        rw [List.append_assoc]
        apply holdsAll_false_of_mem db (S ++ [lv ++ (e1 ++ e2)]) _ hc_mem
        rw [evalExpr_grow db S lv (e1 ++ e2) pos (Nat.le_of_eq hlv_len.symm) c hc_sc]
        exact hc_false
      rw [hkill rest' on', hkill rest on]

theorem strengthenLeftJoinSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (strengthenLeftJoinSelect S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    have h := strengthenLeftJoins_sound db S filter froms 0 [[]] (fun lv hlv => by
      simp at hlv; subst hlv; rfl)
    exact evalSelect_mk_congr db S S d items items _ froms filter filter grp grp ord off lim
      h (fun _ => rfl) (fun _ => rfl)
  | .unionAll _ _ _ => rfl

/-! ### Part B: Soundness of `pushdownDerivedFromsSelect` -/

mutual
private theorem evalExpr_ext_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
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
    simp only [evalExpr, evalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      evalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .not a, d, hcol, hp | .isNull a, d, hcol, hp | .isNotNull a, d, hcol, hp
  | .size a, d, hcol, hp | .abs a, d, hcol, hp => by
    simp only [evalExpr, evalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .caseWhen arms o, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalArms_ext_pure db S₁ S₂ g₁ g₂ bound hpref arms d hcol.1 hp.1,
      evalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref o d hcol.2 hp.2]
  | .fn _ args, d, hcol, hp | .array args, d, hcol, hp => by
    simp only [evalExpr, evalValues_ext_pure db S₁ S₂ g₁ g₂ bound hpref args d hcol hp]
  | .countStar, _, _, hp | .agg _ _, _, _, hp | .exists _, _, _, hp | .sub _, _, _, hp => by
    cases hp

private theorem evalValues_ext_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (es : List Expr) (d : Nat),
      exprsAllCols none (fun l _ _ => l < bound) d es = true →
      exprsPure es = true →
      evalValues db S₂ g₂ es = evalValues db S₁ g₁ es
  | [], _, _, _ => rfl
  | e :: es, d, hcol, hp => by
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [evalValues, evalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref e d hcol.1 hp.1,
      evalValues_ext_pure db S₁ S₂ g₁ g₂ bound hpref es d hcol.2 hp.2]

private theorem evalArms_ext_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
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
      evalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref c d ha.1.1 hpa.1.1,
      evalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref t d ha.1.2 hpa.1.2,
      evalArms_ext_pure db S₁ S₂ g₁ g₂ bound hpref rest d ha.2 hpa.2]
end

mutual
private theorem evalExpr_mapCols_pure' (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool) (f : Nat → Nat → String → Expr)
    (hcol : ∀ l p c, P l p c = true → evalExpr db S₂ [] (f l p c) = lookupCol S₁ l p c) :
    ∀ (e : Expr) (d : Nat), exprPure e = true → Expr.allCols none P d e = true →
      evalExpr db S₂ [] (Expr.mapCols none f d e) = evalExpr db S₁ [] e
  | .col l p c, _, _, hc => by
    simp only [Expr.allCols] at hc
    simp only [Expr.mapCols, evalExpr]
    exact hcol l p c hc
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hp, hc | .arith _ a b, d, hp, hc | .and a b, d, hp, hc
  | .or a b, d, hp, hc | .strPred _ a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalExpr_mapCols_pure' db S₁ S₂ P f hcol a d hp.1 hc.1,
      evalExpr_mapCols_pure' db S₁ S₂ P f hcol b d hp.2 hc.2]
  | .not a, d, hp, hc | .isNull a, d, hp, hc | .isNotNull a, d, hp, hc
  | .size a, d, hp, hc | .abs a, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalExpr_mapCols_pure' db S₁ S₂ P f hcol a d hp hc]
  | .caseWhen arms o, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalArms_mapCols_pure' db S₁ S₂ P f hcol arms d hp.1 hc.1,
      evalExpr_mapCols_pure' db S₁ S₂ P f hcol o d hp.2 hc.2]
  | .fn _ args, d, hp, hc | .array args, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalValues_mapCols_pure' db S₁ S₂ P f hcol args d hp hc]
  | .countStar, _, hp, _ | .agg _ _, _, hp, _ | .exists _, _, hp, _ | .sub _, _, hp, _ => by
    cases hp

private theorem evalValues_mapCols_pure' (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool) (f : Nat → Nat → String → Expr)
    (hcol : ∀ l p c, P l p c = true → evalExpr db S₂ [] (f l p c) = lookupCol S₁ l p c) :
    ∀ (es : List Expr) (d : Nat), exprsPure es = true → exprsAllCols none P d es = true →
      evalValues db S₂ [] (exprsMapCols none f d es) = evalValues db S₁ [] es
  | [], _, _, _ => rfl
  | e :: es, d, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hc
    simp only [exprsMapCols, evalValues,
      evalExpr_mapCols_pure' db S₁ S₂ P f hcol e d hp.1 hc.1,
      evalValues_mapCols_pure' db S₁ S₂ P f hcol es d hp.2 hc.2]

private theorem evalArms_mapCols_pure' (db : Tables α) (S₁ S₂ : Stack α)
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
      evalExpr_mapCols_pure' db S₁ S₂ P f hcol c d hpa.1.1 hca.1.1,
      evalExpr_mapCols_pure' db S₁ S₂ P f hcol t d hpa.1.2 hca.1.2,
      evalArms_mapCols_pure' db S₁ S₂ P f hcol rest d hpa.2 hca.2]
end

private theorem lookupCell_evalItems' (db : Tables α) (S : Stack α) (g : List (Level α))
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

private theorem holdsAll_partition' (db : Tables α) (S : Stack α)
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
  rw [List.partition_eq_filter_filter]
  exact haux fs

private theorem uniqueBy_id_filter' {γ : Type} [DecidableEq γ] (P : γ → Bool) (xs : List γ) :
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

private theorem groupBy_nonempty_keys' {β κ : Type} [DecidableEq κ] (key : β → κ) (xs : List β) :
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
          · simpa using (List.mem_filter.mp hf).2
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) g hrest
  exact haux xs.length xs (Nat.le_refl _)

private def headPred {β : Type} (P : β → Bool) : List β → Bool
  | a :: _ => P a
  | [] => false

private theorem groupBy_filter_of_key_const' {β κ : Type} [DecidableEq κ]
    (key : β → κ) (P : β → Bool) (hconst : ∀ a b, key a = key b → P a = P b) (xs : List β) :
    groupBy key (xs.filter P) =
      (groupBy key xs).filter (headPred P) := by
  rw [groupBy_filter_of_key_det key P xs (fun a _ b _ h => hconst a b h)]
  apply List.filter_congr; intro g _; cases g <;> rfl

private theorem evalKeys_get_eq' (db : Tables α) (S : Stack α) (lv₁ lv₂ : Level α) :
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
    · exact evalKeys_get_eq' db S lv₁ lv₂ ks ie heq.2 hrest

/-- Canonical level with `row` at position `pos`. -/
private def padAt (pos : Nat) (row : Row α) : Level α :=
  List.replicate pos nullRow ++ [row]

private theorem padAt_getElem? (pos : Nat) (row : Row α) :
    (padAt pos row)[pos]? = some row := by
  unfold padAt
  rw [List.getElem?_append_right (by simp)]
  simp

/-- If `es` only reads `(S.length, pos, _)` and levels `< S.length`, its truth
depends only on `lv[pos]?`. -/
private theorem holdsAll_congr_pos (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (pred : Expr → Bool)
    (lv₁ lv₂ : Level α) (hpos : lv₁[pos]? = lv₂[pos]?) :
    ∀ (es : List Expr), (∀ e ∈ es, filterPushableAt S.length pos iitems pred e = true) →
      holdsAll db (S ++ [lv₁]) es = holdsAll db (S ++ [lv₂]) es
  | [], _ => rfl
  | e :: es, hall => by
    have he := hall e List.mem_cons_self
    simp only [filterPushableAt, Bool.and_eq_true] at he
    have hev : evalExpr db (S ++ [lv₁]) [] e = evalExpr db (S ++ [lv₂]) [] e := by
      have h := evalExpr_mapCols_pure' db (S ++ [lv₂]) (S ++ [lv₁]) _ Expr.col
        (fun l p c hc => by
          by_cases hl : l = S.length
          · subst hl
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, _⟩ := hc
            simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, hpos]
          · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
            simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
            simp only [evalExpr, lookupCol, List.getElem?_append_left hc])
        e (S.length + 1) he.1.1 he.2
      rwa [Expr.mapCols_id] at h
    simp only [holdsAll, hev,
      holdsAll_congr_pos db S pos iitems pred lv₁ lv₂ hpos es
        (fun x hx => hall x (List.mem_cons_of_mem e hx))]

private theorem holdsAll_mapCols_derivedAt (db : Tables α) (S : Stack α) (pos : Nat)
    (iitems : List (Expr × String)) (g : List (Level α)) (lv : Level α) (pred : Expr → Bool)
    (hpred_eval : ∀ ie, pred ie = true → evalExpr db (S ++ [lv]) [] ie = evalExpr db (S ++ [lv]) g ie) :
    ∀ (es : List Expr), (∀ e ∈ es, filterPushableAt S.length pos iitems pred e = true) →
      holdsAll db (S ++ [lv])
        (exprsMapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) es) =
      holdsAll db (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv]) g iitems))]) es
  | [], _ => rfl
  | e :: es, hall => by
    have he := hall e List.mem_cons_self
    simp only [filterPushableAt, Bool.and_eq_true] at he
    have hev : evalExpr db (S ++ [lv]) []
        (Expr.mapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) e) =
        evalExpr db (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv]) g iitems))]) [] e := by
      apply evalExpr_mapCols_pure' db
        (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv]) g iitems))]) (S ++ [lv])
        _ (substDerivedColAt S.length pos iitems) _ e (S.length + 1) he.1.1 he.2
      intro l p c hc
      simp only [substDerivedColAt]
      by_cases hl : l = S.length
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hlk⟩ := hc
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, lookupCol,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          padAt_getElem?]
        rw [lookupCell_evalItems']
        cases hf : lookupItemExpr iitems c with
        | none => exact Scalar.ofLit_null
        | some ie => rw [hf] at hlk; exact hpred_eval ie hlk
      · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
        simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
          List.getElem?_append_left hc]
    simp only [exprsMapCols, holdsAll, hev,
      holdsAll_mapCols_derivedAt db S pos iitems g lv pred hpred_eval es
        (fun x hx => hall x (List.mem_cons_of_mem e hx))]

private theorem evalSelect_pushdown_none (db : Tables α) (S : Stack α) (pos : Nat)
    (idist : Bool) (iitems : List (Expr × String)) (ifroms : List From) (ifilt : List Expr)
    (push : List Expr)
    (hpush : ∀ e ∈ push, filterPushableAt S.length pos iitems
      (fun ie => exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie) e = true) :
    (evalSelect db S (.mk idist iitems ifroms
        (ifilt ++ exprsMapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) push)
        none [] 0 none)).map lookupCell =
    ((evalSelect db S (.mk idist iitems ifroms ifilt none [] 0 none)).map lookupCell).filter
      fun row => holdsAll db (S ++ [padAt pos row]) push := by
  let projPred : Expr → Bool := fun ie =>
    exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie
  let pushed := exprsMapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) push
  have hpred_eval : ∀ (lv : Level α) (ie : Expr),
      projPred ie = true → evalExpr db (S ++ [lv]) [] ie = evalExpr db (S ++ [lv]) [lv] ie := by
    intro lv ie hpp
    simp only [projPred, Bool.and_eq_true] at hpp
    have hcol_lt : Expr.allCols none (fun l' _ _ => l' < S.length + 1) 0 ie = true := by
      have hle_lt : (fun (l' : Nat) (_ : Nat) (_ : String) => decide (l' <= S.length)) =
          (fun l' _ _ => decide (l' < S.length + 1)) := by
        funext l' _ _; simp [Nat.lt_succ_iff]
      simpa [hle_lt] using hpp.2
    exact evalExpr_ext_pure db (S ++ [lv]) (S ++ [lv]) [lv] [] (S.length + 1)
      (fun _ _ => rfl) ie 0 hcol_lt hpp.1
  simp only [evalSelect, orderRows_nil, window, List.drop_zero, List.map_map, Function.comp_def]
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
        fun row => holdsAll db (S ++ [padAt pos (lookupCell row)]) push := by
    rw [List.filter_map]
    congr 1; apply List.filter_congr; intro lv _
    exact holdsAll_mapCols_derivedAt db S pos iitems [lv] lv projPred (hpred_eval lv) push hpush
  cases idist with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hmap_flt]
    exact (List.filter_map (f := lookupCell) (p := fun row => holdsAll db (S ++ [padAt pos row]) push)).symm
  | true =>
    simp only [↓reduceIte]
    rw [hmap_flt, uniqueBy_id_filter', List.filter_map]
    rfl

private theorem evalSelect_pushdown_groupBy (db : Tables α) (S : Stack α) (pos : Nat)
    (idist : Bool) (iitems : List (Expr × String)) (ifroms : List From) (ifilt : List Expr)
    (k : Expr) (ks : List Expr) (push : List Expr)
    (hpush : ∀ e ∈ push, filterPushableAt S.length pos iitems
      (fun ie => exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie &&
        (k :: ks).any (exprEq ie)) e = true) :
    (evalSelect db S (.mk idist iitems ifroms
        (ifilt ++ exprsMapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) push)
        (some (k :: ks)) [] 0 none)).map lookupCell =
    ((evalSelect db S (.mk idist iitems ifroms ifilt (some (k :: ks)) [] 0 none)).map lookupCell).filter
      fun row => holdsAll db (S ++ [padAt pos row]) push := by
  let keyPred : Expr → Bool := fun ie =>
    exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie &&
    (k :: ks).any (exprEq ie)
  let pushed := exprsMapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) push
  have hpred_eval : ∀ (lv : Level α) (g : List (Level α)) (ie : Expr),
      keyPred ie = true → evalExpr db (S ++ [lv]) [] ie = evalExpr db (S ++ [lv]) g ie := by
    intro lv g ie hkp
    simp only [keyPred, Bool.and_eq_true] at hkp
    have hcol_lt : Expr.allCols none (fun l' _ _ => l' < S.length + 1) 0 ie = true := by
      have hle_lt : (fun (l' : Nat) (_ : Nat) (_ : String) => decide (l' <= S.length)) =
          (fun l' _ _ => decide (l' < S.length + 1)) := by
        funext l' _ _; simp [Nat.lt_succ_iff]
      simpa [hle_lt] using hkp.1.2
    exact evalExpr_ext_pure db (S ++ [lv]) (S ++ [lv]) g [] (S.length + 1)
      (fun _ _ => rfl) ie 0 hcol_lt hkp.1.1
  have hconst : ∀ lv₁ lv₂ : Level α,
      evalKeys db (S ++ [lv₁]) (k :: ks) = evalKeys db (S ++ [lv₂]) (k :: ks) →
      holdsAll db (S ++ [lv₁]) pushed = holdsAll db (S ++ [lv₂]) pushed := by
    intro lv₁ lv₂ hkeq
    have haux : ∀ (es : List Expr), (∀ e ∈ es, filterPushableAt S.length pos iitems keyPred e = true) →
        holdsAll db (S ++ [lv₁])
          (exprsMapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) es) =
        holdsAll db (S ++ [lv₂])
          (exprsMapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) es) := by
      intro es hes
      induction es with
      | nil => rfl
      | cons e rest ih =>
        have he := hes e List.mem_cons_self
        simp only [filterPushableAt, Bool.and_eq_true] at he
        have h1 : ∀ (lv : Level α),
            evalExpr db (S ++ [lv]) []
              (Expr.mapCols none (substDerivedColAt S.length pos iitems) (S.length + 1) e) =
            evalExpr db (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv]) [] iitems))]) [] e := by
          intro lv
          apply evalExpr_mapCols_pure' db
            (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv]) [] iitems))])
            (S ++ [lv]) _ (substDerivedColAt S.length pos iitems) _ e (S.length + 1) he.1.1 he.2
          intro l p c hc
          simp only [substDerivedColAt]
          by_cases hl : l = S.length
          · subst hl
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, _⟩ := hc
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, lookupCol,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              padAt_getElem?]
            rw [lookupCell_evalItems']
            cases lookupItemExpr iitems c with
            | none => exact Scalar.ofLit_null
            | some _ => rfl
          · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
            simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
            simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
              List.getElem?_append_left hc]
        have h2 : evalExpr db (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv₁]) [] iitems))]) [] e =
            evalExpr db (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv₂]) [] iitems))]) [] e := by
          have h := evalExpr_mapCols_pure' db
            (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv₂]) [] iitems))])
            (S ++ [padAt pos (lookupCell (evalItems db (S ++ [lv₁]) [] iitems))]) _ Expr.col
            (fun l p c hpc => by
              by_cases hl : l = S.length
              · subst hl
                simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpc
                obtain ⟨rfl, hlk⟩ := hpc
                simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, padAt_getElem?, lookupCell_evalItems']
                cases hf : lookupItemExpr iitems c with
                | none => rfl
                | some ie =>
                  rw [hf] at hlk
                  simp only [keyPred, Bool.and_eq_true] at hlk
                  exact evalKeys_get_eq' db S lv₁ lv₂ (k :: ks) ie hkeq hlk.2
              · have hlf : (l == S.length) = false := beq_eq_false_iff_ne.mpr hl
                simp only [hlf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpc
                simp only [evalExpr, lookupCol, List.getElem?_append_left hpc])
            e (S.length + 1) he.1.1 he.2
          rwa [Expr.mapCols_id] at h
        simp only [exprsMapCols, holdsAll, h1 lv₁, h1 lv₂, h2,
          ih (fun x hx => hes x (List.mem_cons_of_mem e hx))]
    exact haux push hpush
  simp only [evalSelect, orderRows_nil, window, List.drop_zero, List.map_map, Function.comp_def]
  have hflt_app : (evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (ifilt ++ pushed)) =
      ((evalFroms db S ifroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) ifilt)).filter
        (fun lv => holdsAll db (S ++ [lv]) pushed) := by
    rw [List.filter_filter]
    apply List.filter_congr; intro lv _
    simp only [holdsAll_append, Bool.and_comm]
  rw [hflt_app, groupBy_filter_of_key_const' _ _ hconst]
  have hne := groupBy_nonempty_keys' (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
    ((evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt)
  have hmap_flt :
      ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
          ((evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt)).filter
        (headPred fun lv => holdsAll db (S ++ [lv]) pushed)).map
        (fun g => evalItems db (S ++ [g.headD []]) g iitems) =
      ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
          ((evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt)).map
        fun g => evalItems db (S ++ [g.headD []]) g iitems).filter
        fun row => holdsAll db (S ++ [padAt pos (lookupCell row)]) push := by
    rw [List.filter_map]
    congr 1; apply List.filter_congr; intro g hg
    have hgne := (hne g hg).1
    cases g with
    | nil => exact absurd rfl hgne
    | cons hd tl =>
      simp only [headPred, Function.comp_def, List.headD_cons]
      exact holdsAll_mapCols_derivedAt db S pos iitems (hd :: tl) hd keyPred
        (hpred_eval hd (hd :: tl)) push hpush
  cases idist with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hmap_flt]
    exact (List.filter_map (f := lookupCell) (p := fun row => holdsAll db (S ++ [padAt pos row]) push)).symm
  | true =>
    simp only [↓reduceIte]
    rw [hmap_flt, uniqueBy_id_filter', List.filter_map]
    rfl

private theorem evalFroms_pushdown_step (db : Tables α) (S : Stack α)
    (pos : Nat) (iitems : List (Expr × String)) (pred : Expr → Bool)
    (inner inner' : Select) (rest rest' : List From)
    (filter filter' : List Expr) (acc : List (Level α))
    (hlen : ∀ lv ∈ acc, lv.length = pos)
    (hinner : (evalSelect db S inner').map lookupCell =
      ((evalSelect db S inner).map lookupCell).filter
        fun row => holdsAll db (S ++ [padAt pos row])
          (filter.partition (filterPushableAt S.length pos iitems pred)).1)
    (hih : ∀ acc', (∀ lv ∈ acc', lv.length = pos + 1) →
      (evalFroms db S rest' acc').filter (fun lv => holdsAll db (S ++ [lv]) filter') =
      (evalFroms db S rest acc').filter
        (fun lv => holdsAll db (S ++ [lv])
          (filter.partition (filterPushableAt S.length pos iitems pred)).2)) :
    (evalFroms db S (.item (.derived inner') :: rest') acc).filter
      (fun lv => holdsAll db (S ++ [lv]) filter') =
    (evalFroms db S (.item (.derived inner) :: rest) acc).filter
      (fun lv => holdsAll db (S ++ [lv]) filter) := by
  let push := (filter.partition (filterPushableAt S.length pos iitems pred)).1
  let keep := (filter.partition (filterPushableAt S.length pos iitems pred)).2
  have hpush_all : ∀ e ∈ push, filterPushableAt S.length pos iitems pred e = true := by
    intro e he
    have : e ∈ filter.filter (filterPushableAt S.length pos iitems pred) := by
      simpa [push, List.partition_eq_filter_filter] using he
    exact (List.mem_filter.mp this).2
  simp only [evalFroms, evalItem]
  have hlen_new : ∀ lv ∈ acc.flatMap (fun lv =>
      ((evalSelect db S inner').map lookupCell).map fun row => lv ++ [row]),
      lv.length = pos + 1 := by
    intro lv hlv
    obtain ⟨lv0, hlv0, hmem⟩ := List.mem_flatMap.mp hlv
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hmem
    simp [hlen lv0 hlv0]
  rw [hih _ hlen_new]
  rw [evalFroms_flatMap db S rest, List.flatMap_assoc, List.filter_flatMap]
  rw [evalFroms_flatMap db S rest, List.flatMap_assoc, List.filter_flatMap]
  apply flatMap_congr'
  intro lv0 hlv0
  have hlv0_len : lv0.length = pos := hlen lv0 hlv0
  rw [hinner]
  rw [List.flatMap_map, List.flatMap_map, List.filter_flatMap, List.filter_flatMap]
  rw [flatMap_filter']
  apply flatMap_congr'
  intro row _
  have hpos_eq : ∀ lv ∈ evalFroms db S rest [lv0 ++ [row]],
      holdsAll db (S ++ [lv]) push = holdsAll db (S ++ [padAt pos row]) push := by
    intro lv hlv
    obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S rest (lv0 ++ [row]) lv hlv
    apply holdsAll_congr_pos db S pos iitems pred ((lv0 ++ [row]) ++ ext) (padAt pos row) _ push hpush_all
    rw [padAt_getElem?, List.append_assoc, List.getElem?_append_right (by omega)]
    simp [hlv0_len]
  cases hpr : holdsAll db (S ++ [padAt pos row]) push
  · simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    apply filter_eq_nil_of_all_false'
    intro lv hlv
    rw [holdsAll_partition' db (S ++ [lv]) (filterPushableAt S.length pos iitems pred) filter]
    change (holdsAll db (S ++ [lv]) push && holdsAll db (S ++ [lv]) keep) = false
    rw [hpos_eq lv hlv, hpr]; rfl
  · simp only [↓reduceIte]
    apply List.filter_congr
    intro lv hlv
    rw [holdsAll_partition' db (S ++ [lv]) (filterPushableAt S.length pos iitems pred) filter]
    change holdsAll db (S ++ [lv]) keep = (holdsAll db (S ++ [lv]) push && holdsAll db (S ++ [lv]) keep)
    rw [hpos_eq lv hlv, hpr, Bool.true_and]

private theorem pushdownDerivedFroms_sound (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (filter : List Expr) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos) →
      let (froms', filter') := pushdownDerivedFroms S.length pos filter froms
      (evalFroms db S froms' acc).filter (fun lv => holdsAll db (S ++ [lv]) filter') =
      (evalFroms db S froms acc).filter (fun lv => holdsAll db (S ++ [lv]) filter)
  | [], _, _, _, _ => rfl
  | .leftJoin is on :: rest, pos, filter, acc, hlen => by
    simp only [pushdownDerivedFroms, evalFroms]
    have hlen' : ∀ lv' ∈ acc.flatMap (fun lv =>
        let ms := (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms),
        lv'.length = pos + is.length := by
      intro lv' hlv'
      obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
      dsimp only at hmem
      split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; simp [hlen lv hlv]
      · obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S is lv lv' (List.mem_filter.mp hmem).1
        simp [hlen lv hlv, hext]
    exact pushdownDerivedFroms_sound db S rest (pos + is.length) filter _ hlen'
  | .item i :: rest, pos, filter, acc, hlen => by
    have hstep_same : ∀ (i : Item),
        let (fs', flt') := pushdownDerivedFroms S.length (pos + 1) filter rest
        (evalFroms db S (.item i :: fs') acc).filter (fun lv => holdsAll db (S ++ [lv]) flt') =
        (evalFroms db S (.item i :: rest) acc).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      intro i
      simp only [evalFroms]
      have hlen' : ∀ lv ∈ acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]),
          lv.length = pos + 1 := by
        intro lv hlv
        obtain ⟨lv0, hlv0, hmem⟩ := List.mem_flatMap.mp hlv
        obtain ⟨row, _, rfl⟩ := List.mem_map.mp hmem
        simp [hlen lv0 hlv0]
      exact pushdownDerivedFroms_sound db S rest (pos + 1) filter _ hlen'
    cases i with
    | derived q =>
      cases q with
      | mk idist iitems ifroms ifilt igrp iord ioff ilim =>
        cases igrp with
        | none =>
          cases iord with
          | cons _ _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _
          | nil =>
            cases ioff with
            | succ _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _
            | zero =>
              cases ilim with
              | some _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _
              | none =>
                dsimp only [pushdownDerivedFroms]
                split
                · exact hstep_same _
                · dsimp only
                  let projPred : Expr → Bool := fun ie =>
                    exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie
                  have hpush : ∀ e ∈ (filter.partition (filterPushableAt S.length pos iitems projPred)).1,
                      filterPushableAt S.length pos iitems projPred e = true := by
                    intro e he
                    have : e ∈ filter.filter (filterPushableAt S.length pos iitems projPred) := by
                      simpa [List.partition_eq_filter_filter] using he
                    exact (List.mem_filter.mp this).2
                  exact evalFroms_pushdown_step db S pos iitems projPred _ _ rest _ filter _ acc hlen
                    (evalSelect_pushdown_none db S pos idist iitems ifroms ifilt _ hpush)
                    (fun acc' hacc' => pushdownDerivedFroms_sound db S rest (pos + 1) _ acc' hacc')
        | some ks =>
          cases ks with
          | nil => dsimp only [pushdownDerivedFroms]; exact hstep_same _
          | cons k ks' =>
            cases iord with
            | cons _ _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _
            | nil =>
              cases ioff with
              | succ _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _
              | zero =>
                cases ilim with
                | some _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _
                | none =>
                  dsimp only [pushdownDerivedFroms]
                  split
                  · exact hstep_same _
                  · dsimp only
                    let keyPred : Expr → Bool := fun ie =>
                      exprPure ie && Expr.allCols none (fun l _ _ => l <= S.length) 0 ie &&
                      (k :: ks').any (exprEq ie)
                    have hpush : ∀ e ∈ (filter.partition (filterPushableAt S.length pos iitems keyPred)).1,
                        filterPushableAt S.length pos iitems keyPred e = true := by
                      intro e he
                      have : e ∈ filter.filter (filterPushableAt S.length pos iitems keyPred) := by
                        simpa [List.partition_eq_filter_filter] using he
                      exact (List.mem_filter.mp this).2
                    exact evalFroms_pushdown_step db S pos iitems keyPred _ _ rest _ filter _ acc hlen
                      (evalSelect_pushdown_groupBy db S pos idist iitems ifroms ifilt k ks' _ hpush)
                      (fun acc' hacc' => pushdownDerivedFroms_sound db S rest (pos + 1) _ acc' hacc')
      | unionAll _ _ _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _
    | _ => dsimp only [pushdownDerivedFroms]; exact hstep_same _

theorem pushdownDerivedFromsSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (pushdownDerivedFromsSelect S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    have h := pushdownDerivedFroms_sound db S froms 0 filter [[]] (fun lv hlv => by
      simp at hlv; subst hlv; rfl)
    dsimp only at h
    exact evalSelect_mk_congr db S S d items items _ froms _ filter grp grp ord off lim
      h (fun _ => rfl) (fun _ => rfl)
  | .unionAll _ _ _ => rfl

/-! ### Combined Soundness -/

theorem leftJoinPushdownSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (leftJoinPushdownSelect S.length q) = evalSelect db S q := by
  unfold leftJoinPushdownSelect
  rw [strengthenLeftJoinSelect_sound, pushdownDerivedFromsSelect_sound]

/-- **`leftJoinPushdown_sound`**: outer-join-aware predicate pushdown preserves
`evalQuery db` (exact rows, multiplicities, and order) on every database, at the
top level and inside every subquery. -/
theorem leftJoinPushdown_sound (db : Tables α) (q : Query) :
    evalQuery db (leftJoinPushdown q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (leftJoinPushdownSelect_sound db) [] q

end Soundness

end CypherLean.Sql
