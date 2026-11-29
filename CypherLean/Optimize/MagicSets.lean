import CypherLean.Optimize.PullupDecorrelate
import CypherLean.Optimize.RecPushdown
import CypherLean.Proof.Aggregate
import CypherLean.Optimize.Rewrite

/-!
# Formally Verified Set-at-a-Time Magic Sets Decorrelation for `WITH RECURSIVE`

Decorrelates `LATERAL (WITH RECURSIVE ...)` (`Sql.Item.recTrail`) into an **uncorrelated**
set-at-a-time magic-seeded `WITH RECURSIVE` (`Sql.Item.magicRecTrail`) joined back to the
enclosing query on the origin key `("__mk0", "__mk1", ...)`.

For an unbounded recursive query such as:
```cypher
MATCH (a:Person)-[:KNOWS*1..]->(b:Person)
WHERE a.name = 'Alice' AND b.tenant = 42
RETURN a.name AS a, b.name AS b
```
1. The magic seed query computes the distinct non-NULL start keys from the outer rows
   that satisfy repeatable outer `WHERE` predicates over the prefix `FROM` entries (`a.name = 'Alice'`):
   ```sql
   SELECT DISTINCT "t0_0"."tenant" AS "__mk0", "t0_0"."id" AS "__mk1"
   FROM "people" AS "t0_0"
   WHERE ("t0_0"."name" = 'Alice') AND ("t0_0"."tenant") IS NOT NULL AND ("t0_0"."id") IS NOT NULL
   ```
2. A single uncorrelated `WITH RECURSIVE` CTE runs set-at-a-time from that magic seed
   (no `LATERAL`), carrying `("__mk0", "__mk1")` through every hop and applying any
   pushed-down invariant `keyFilters` (`tenant = 42`) to both mapped tables.
3. The enclosing `WHERE` joins back on `srcKey[i] = "__mk{i}"`, preserving exact bag
   multiplicities, NULLs, and row order on every database (`magicSets_sound`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Definitions -/

/-- Column names used for magic origin keys: `"__mk0"`, `"__mk1"`, ... -/
def mkKeyNames (n : Nat) : List String :=
  (List.range n).map fun i => "__mk" ++ toString i

/-- Pair each `srcKey` expression with its magic alias `"__mk0"`, `"__mk1"`, ... -/
def mkSeedItems (sk : List Expr) : List (Expr × String) :=
  (List.range sk.length).filterMap fun i =>
    match sk[i]? with
    | some e => some (e, "__mk" ++ toString i)
    | none => none

/-- Join predicates `sk[i] = col 0 pos ("__mk" ++ toString i)` linking outer rows to magic rows. -/
def mkJoinConds (pos : Nat) (sk : List Expr) : List Expr :=
  (List.range sk.length).filterMap fun i =>
    match sk[i]? with
    | some e => some (.cmp .eq e (.col 0 pos ("__mk" ++ toString i)))
    | none => none

/-- Only copy filters whose expressions can be evaluated again without calling a
SQL function with unknown volatility. The enclosing query still evaluates every filter. -/
def seedFilterSafe : Expr → Bool
  | .col .. | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    seedFilterSafe a && seedFilterSafe b
  | .not a | .isNull a | .isNotNull a | .abs a => seedFilterSafe a
  | _ => false

mutual
/-- The seed repeats the prefix scan, so a prefix subquery must be repeatable. -/
def seedQuerySafe : Select → Bool
  | .unionAll _ a b => seedQuerySafe a && seedQuerySafe b
  | .mk _ items froms filter grp _ off lim =>
    items.all (fun p => seedFilterSafe p.1) && seedFromsSafe froms &&
      filter.all seedFilterSafe && grp.all (fun es => es.all seedFilterSafe) &&
      off == 0 && lim.isNone

def seedItemSafe : Item → Bool
  | .table _ => true
  | .derived q | .lateral q => seedQuerySafe q
  | .unnest e => seedFilterSafe e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    sk.all seedFilterSafe && sc.all (fun p => seedFilterSafe p.2) &&
      prior.all (fun es => es.all seedFilterSafe) && kf.all (fun p => seedFilterSafe p.2)
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
    seedQuerySafe seed && kf.all (fun p => seedFilterSafe p.2)

def seedItemsSafe : List Item → Bool
  | [] => true
  | i :: rest => seedItemSafe i && seedItemsSafe rest

def seedFromsSafe : List From → Bool
  | [] => true
  | .item i :: rest => seedItemSafe i && seedFromsSafe rest
  | .leftJoin is on :: rest => seedItemsSafe is && seedFilterSafe on && seedFromsSafe rest
end

def magicSeedFilters (pos : Nat) (filter : List Expr) : List Expr :=
  (simplifyFilters filter).filter fun e => e.noPosFrom 0 pos && seedFilterSafe e

/-- Check whether `e` contains no column references at all (and no subqueries), so it
evaluates identically at stack `[]` and at `[lv]`. -/
def keyFiltersConst : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => e.noPosFrom 0 0 && keyFiltersConst rest

/-- Split `froms` at the first `.item (.recTrail ...)` eligible for set-at-a-time Magic Sets
at top level (`lvl = 0`). -/
def findMagicRec (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr)) :
    List From → List From → Option (List From × Item × List From × List Expr)
  | _, [] => none
  | pre, .item (.recTrail et near far eid tt tk tc minD sk _sc prior kf) :: post =>
    let pos := width pre
    let aliases := mkKeyNames tk.length
    if minD ≥ 1 && prior.isEmpty && tk.length == sk.length && tk.length > 0 &&
        decide aliases.Nodup &&
        exprsNoPosFrom 0 pos sk && noAggValues sk && keyFiltersConst kf &&
        seedFromsSafe pre && sk.all seedFilterSafe && (kf.all fun p => seedFilterSafe p.2) &&
        fromsNoColNames 0 pos aliases post &&
        itemsNoColNames 0 pos aliases items &&
        exprsNoColNames 0 pos aliases filter &&
        optExprsNoColNames 0 pos aliases grp then
      let preFilter := magicSeedFilters pos filter
      let seed : Select := .mk true (mkSeedItems sk) pre (preFilter ++ sk.map Expr.isNotNull) none [] 0 none
      let magicItem : Item := .magicRecTrail seed et near far eid tt tk tc minD kf
      some (pre, magicItem, post, mkJoinConds pos sk)
    else
      findMagicRec items filter grp (pre ++ [.item (.recTrail et near far eid tt tk tc minD sk _sc prior kf)]) post
  | pre, f :: post =>
    findMagicRec items filter grp (pre ++ [f]) post

/-- One Magic Sets rewrite step on a top-level `Select.mk`. -/
def magicSetsStep : Select → Select
  | .mk d items froms filter grp ord off lim =>
    match findMagicRec items filter grp [] froms with
    | some (pre, magicItem, post, joinConds) =>
      .mk d items (pre ++ [.item magicItem] ++ post) (filter ++ joinConds) grp ord off lim
    | none => .mk d items froms filter grp ord off lim
  | q => q

/-- Iterate `magicSetsStep` up to `n` times (one per `FROM` entry). -/
def magicSetsIter : Nat → Select → Select
  | 0, q => q
  | n + 1, q => magicSetsIter n (magicSetsStep q)

/- Top-level Magic Sets decorrelation pass (recurses into `.unionAll` branches and
top-level `.derived` subqueries). -/
mutual
def magicSets : Query → Query
  | .unionAll names a b => .unionAll names (magicSets a) (magicSets b)
  | .mk d items froms filter grp ord off lim =>
    let froms' := magicSetsFroms froms
    magicSetsIter froms'.length (.mk d items froms' filter grp ord off lim)

def magicSetsFroms : List From → List From
  | [] => []
  | .item (.derived q) :: rest => .item (.derived (magicSets q)) :: magicSetsFroms rest
  | .item i :: rest => .item i :: magicSetsFroms rest
  | .leftJoin is on :: rest => .leftJoin (magicSetsItems is) on :: magicSetsFroms rest

def magicSetsItems : List Item → List Item
  | [] => []
  | .derived q :: rest => .derived (magicSets q) :: magicSetsItems rest
  | i :: rest => i :: magicSetsItems rest
end

/-! ## Soundness Proof (`magicSets_sound`) -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalRecTrail_minDepth_ge1_srcRow (edges targets : List (Row α))
    (near far edgeId targetKey : List String) (minDepth : Nat)
    (srcKey : List (Option α)) (srcRow1 srcRow2 : OutRow α)
    (priorIds : List (List (Option α))) (hmin : 1 ≤ minDepth) :
    evalRecTrail edges targets near far edgeId targetKey minDepth srcKey srcRow1 priorIds =
    evalRecTrail edges targets near far edgeId targetKey minDepth srcKey srcRow2 priorIds := by
  unfold evalRecTrail
  split
  · rfl
  · have hcongr : ∀ (l : List Nat), (∀ k ∈ l, 1 ≤ k) →
        l.flatMap (fun k => match k with | 0 => [lookupCell srcRow1] | k' + 1 => recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds) =
        l.flatMap (fun k => match k with | 0 => [lookupCell srcRow2] | k' + 1 => recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons k rest ih =>
        have hk : 1 ≤ k := hl k (List.mem_cons_self ..)
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.flatMap_cons]
          exact congrArg (_ ++ ·) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    apply hcongr
    intro k hk
    simp only [List.mem_range', Nat.one_mul] at hk
    obtain ⟨_, _, rfl⟩ := hk; omega

private theorem evalRecTrailKeyFiltered_minDepth_ge1_srcRow (edges targets : List (Row α))
    (near far edgeId targetKey : List String) (minDepth : Nat)
    (srcKey : List (Option α)) (srcRow1 srcRow2 : OutRow α)
    (priorIds : List (List (Option α))) (keyVals : List (Nat × Option α))
    (hmin : 1 ≤ minDepth) :
    evalRecTrailKeyFiltered edges targets near far edgeId targetKey minDepth srcKey srcRow1 priorIds keyVals =
    evalRecTrailKeyFiltered edges targets near far edgeId targetKey minDepth srcKey srcRow2 priorIds keyVals := by
  unfold evalRecTrailKeyFiltered
  split
  · exact evalRecTrail_minDepth_ge1_srcRow _ _ _ _ _ _ _ _ _ _ _ hmin
  · dsimp only
    split
    · rfl
    · exact evalRecTrail_minDepth_ge1_srcRow _ _ _ _ _ _ _ _ _ _ _ hmin

private theorem evalKeyFilters_const (db : Tables α) (lv : Level α) :
    ∀ (kf : List (Nat × Expr)), keyFiltersConst kf = true →
      evalKeyFilters db [lv] [] kf = evalKeyFilters db [] [] kf
  | [], _ => rfl
  | (idx, e) :: rest, h => by
    simp only [keyFiltersConst, Bool.and_eq_true] at h
    simp only [evalKeyFilters]
    have he : evalExpr db [lv] [] e = evalExpr db [] [] e := by
      -- `e.noPosFrom 0 0 = true` means `e` has no `.col`, `.exists`, or `.sub` at all!
      have hconst : ∀ n,
          (∀ e' : Expr, sizeOf e' ≤ n → e'.noPosFrom 0 0 = true → evalExpr db [lv] [] e' = evalExpr db [] [] e') ∧
          (∀ arms : List (Expr × Expr), sizeOf arms ≤ n → armsNoPosFrom 0 0 arms = true →
            evalArms db [lv] [] arms = evalArms db [] [] arms) ∧
          (∀ es : List Expr, sizeOf es ≤ n → exprsNoPosFrom 0 0 es = true →
            evalValues db [lv] [] es = evalValues db [] [] es) := by
        intro n; induction n with
        | zero =>
          exact ⟨fun e' h => by cases e' <;> simp at h,
                 fun a h => by cases a <;> simp at h,
                 fun es h => by cases es <;> simp at h⟩
        | succ m ih =>
          obtain ⟨ihE, ihA, ihV⟩ := ih
          refine ⟨?_, ?_, ?_⟩
          · intro e' hsz hnp
            cases e' with
            | col l p c => simp [Expr.noPosFrom] at hnp
            | lit _ | countStar | agg _ _ => rfl
            | cmp op a b =>
              simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
              simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
            | arith op a b =>
              simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
              simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
            | and a b =>
              simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
              simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
            | or a b =>
              simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
              simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
            | strPred op a b =>
              simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
              simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
            | not a => simp only [Expr.noPosFrom] at hnp; simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
            | isNull a => simp only [Expr.noPosFrom] at hnp; simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
            | isNotNull a => simp only [Expr.noPosFrom] at hnp; simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
            | size a => simp only [Expr.noPosFrom] at hnp; simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
            | abs a => simp only [Expr.noPosFrom] at hnp; simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
            | caseWhen arms d =>
              simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
              simp only [evalExpr, ihA arms (by simp at hsz; omega) hnp.1, ihE d (by simp at hsz; omega) hnp.2]
            | array xs => simp only [Expr.noPosFrom] at hnp; simp only [evalExpr, ihV xs (by simp at hsz; omega) hnp]
            | fn name xs => simp only [Expr.noPosFrom] at hnp; simp only [evalExpr, ihV xs (by simp at hsz; omega) hnp]
            | «exists» _ => simp [Expr.noPosFrom] at hnp
            | sub _ => simp [Expr.noPosFrom] at hnp
          · intro arms hsz hnp
            cases arms with
            | nil => rfl
            | cons p rest' =>
              cases p with | mk c v =>
              simp only [armsNoPosFrom, Bool.and_eq_true] at hnp
              simp only [evalArms, ihE c (by simp at hsz; omega) hnp.1.1,
                ihE v (by simp at hsz; omega) hnp.1.2, ihA rest' (by simp at hsz; omega) hnp.2]
          · intro es hsz hnp
            cases es with
            | nil => rfl
            | cons e' rest' =>
              simp only [exprsNoPosFrom, Bool.and_eq_true] at hnp
              simp only [evalValues, ihE e' (by simp at hsz; omega) hnp.1, ihV rest' (by simp at hsz; omega) hnp.2]
      exact (hconst (sizeOf e)).1 e (Nat.le_refl _) h.1
    rw [he, evalKeyFilters_const db lv rest h.2]

private theorem holdsAll_append_m (db : Tables α) (S : Stack α) (xs ys : List Expr) :
    holdsAll db S (xs ++ ys) = (holdsAll db S xs && holdsAll db S ys) := by
  induction xs with
  | nil => simp [holdsAll]
  | cons x r ih => simp [holdsAll, ih, Bool.and_assoc]

private theorem holdsAll_noPosFrom_m (db : Tables α) (lv ext : Level α) :
    ∀ (es : List Expr), (∀ e ∈ es, e.noPosFrom 0 lv.length = true) →
      holdsAll db [lv ++ ext] es = holdsAll db [lv] es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [holdsAll]
    have h1 := evalExpr_noPosFrom db [] lv ext e (h e (List.mem_cons_self ..))
    simp only [List.nil_append] at h1
    rw [h1, holdsAll_noPosFrom_m db lv ext rest (fun x hx => h x (List.mem_cons_of_mem e hx))]

private theorem holdsAll_filter_of_holdsAll (db : Tables α) (S : Stack α) (p : Expr → Bool) :
    ∀ (es : List Expr), holdsAll db S es = true → holdsAll db S (es.filter p) = true
  | [], _ => rfl
  | e :: rest, h => by
    simp only [holdsAll, Bool.and_eq_true] at h
    simp only [List.filter_cons]
    split
    · simp only [holdsAll, h.1, Bool.true_and]
      exact holdsAll_filter_of_holdsAll db S p rest h.2
    · exact holdsAll_filter_of_holdsAll db S p rest h.2

private theorem isTrue_cmpCell_eq_iff_m (a b : Option α) :
    isTrue (cmpCell .eq a b) = true ↔ ∃ x, a = some x ∧ b = some x := by
  cases a with
  | none => simp [cmpCell, isTrue, truthOf]
  | some x =>
    cases b with
    | none => simp [cmpCell, isTrue, truthOf]
    | some y =>
      simp only [cmpCell, cmpVal, isTrue, truthOf, Option.bind, Scalar.truth_ofBool,
        beq_iff_eq, Option.some.injEq, decide_eq_true_eq]
      constructor
      · intro h; subst h; exact ⟨x, rfl, rfl⟩
      · rintro ⟨z, h1, h2⟩; cases h1; cases h2; rfl

private theorem holdsAll_isNotNull_iff (db : Tables α) (S : Stack α) (sk : List Expr) :
    holdsAll db S (sk.map Expr.isNotNull) = true ↔
    (evalValues db S [] sk).any Option.isNone = false := by
  induction sk with
  | nil => simp [holdsAll, evalValues]
  | cons e rest ih =>
    simp only [List.map_cons, holdsAll, evalValues, List.any_cons, Bool.and_eq_true, Bool.or_eq_false_iff]
    have h1 : isTrue (evalExpr db S [] (.isNotNull e)) = true ↔ (evalExpr db S [] e).isNone = false := by
      simp only [evalExpr]
      cases evalExpr db S [] e <;> simp [isTrue, truthOf, Scalar.truth_ofBool]
    rw [h1, ih]

private theorem nodup_getElem_inj {β : Type} :
    ∀ {l : List β}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    obtain ⟨hx, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : x ∈ xs := heq ▸ List.getElem_mem (by simp at hj; omega)
    exact absurd hmem hx
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    obtain ⟨hx, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : x ∈ xs := heq.symm ▸ List.getElem_mem (by simp at hi; omega)
    exact absurd hmem hx
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (nodup_getElem_inj hnd' (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem nodup_mkKeyNames_inj {n : Nat} (hnd : (mkKeyNames n).Nodup)
    {i j : Nat} (hi : i < n) (hj : j < n)
    (heq : "__mk" ++ toString i = "__mk" ++ toString j) : i = j := by
  have h1 : i < (mkKeyNames n).length := by simp [mkKeyNames, hi]
  have h2 : j < (mkKeyNames n).length := by simp [mkKeyNames, hj]
  have hget : (mkKeyNames n)[i]'h1 = (mkKeyNames n)[j]'h2 := by
    simp [mkKeyNames, heq]
  exact nodup_getElem_inj hnd h1 h2 hget

private theorem tagMk_lookup (n : Nat) (hnd : (mkKeyNames n).Nodup)
    (sk : List (Option α)) (row : Row α) (i : Nat) (hi : i < n) :
    (fun c => match (List.range n).find? (fun k => c == "__mk" ++ toString k) with
      | some k => sk[k]?.join
      | none => row c) ("__mk" ++ toString i) = sk[i]?.join := by
  have hfind : (List.range n).find? (fun k => ("__mk" ++ toString i) == ("__mk" ++ toString k)) = some i := by
    have haux : ∀ l : List Nat, (∀ x ∈ l, x < n) → i ∈ l →
        l.find? (fun k => ("__mk" ++ toString i) == ("__mk" ++ toString k)) = some i := by
      intro l hlt hm
      induction l with
      | nil => cases hm
      | cons x xs ih =>
        simp only [List.find?]
        cases hbeq : (("__mk" ++ toString i) == ("__mk" ++ toString x)) with
        | true =>
          have heq := nodup_mkKeyNames_inj hnd hi (hlt x (List.mem_cons_self ..)) (beq_iff_eq.mp hbeq)
          subst heq; rfl
        | false =>
          rcases List.mem_cons.mp hm with rfl | hxs
          · simp at hbeq
          · exact ih (fun y hy => hlt y (List.mem_cons_of_mem x hy)) hxs
    exact haux (List.range n) (fun x hx => List.mem_range.mp hx) (List.mem_range.mpr hi)
  dsimp only
  rw [hfind]

private theorem tagMk_rowAgree (n : Nat) (sk : List (Option α)) (row : Row α) :
    RowAgree (mkKeyNames n) row
      (fun c => match (List.range n).find? (fun k => c == "__mk" ++ toString k) with
        | some k => sk[k]?.join
        | none => row c) := by
  intro c hc
  dsimp only
  cases hf : (List.range n).find? (fun k => c == "__mk" ++ toString k) with
  | none => rfl
  | some k =>
    have hmem : k ∈ List.range n := List.mem_of_find?_eq_some hf
    have hpred : (c == "__mk" ++ toString k) = true := List.find?_some (p := fun k => c == "__mk" ++ toString k) hf
    have hceq : c = "__mk" ++ toString k := beq_iff_eq.mp hpred
    exfalso
    have hmem_mk : c ∈ mkKeyNames n := by
      rw [hceq]; simp only [mkKeyNames]; exact List.mem_map.mpr ⟨k, hmem, rfl⟩
    have hc' : (mkKeyNames n).contains c = true := List.elem_eq_true_of_mem hmem_mk
    rw [hc'] at hc; cases hc

private theorem uniqueBy_id_mem {β : Type} [DecidableEq β] (xs : List β) (x : β) :
    x ∈ uniqueBy id xs ↔ x ∈ xs :=
  mem_uniqueBy_id

private theorem uniqueBy_id_nodup {β : Type} [DecidableEq β] :
    ∀ xs : List β, (uniqueBy id xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [uniqueBy]
    split
    · exact uniqueBy_id_nodup ys
    · rename_i h
      refine List.nodup_cons.mpr ⟨?_, uniqueBy_id_nodup ys⟩
      intro hy
      have hy' : y ∈ ys := (mem_uniqueBy_id (l := ys)).mp hy
      exact h (List.any_eq_true.mpr ⟨y, hy', decide_eq_true rfl⟩)

private theorem evalValues_length (db : Tables α) (S : Stack α) (es : List Expr) :
    (evalValues db S [] es).length = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [evalValues, ih]

private theorem evalValues_getElem? (db : Tables α) (S : Stack α) :
    ∀ (es : List Expr) (j : Nat) (hj : j < es.length),
      (evalValues db S [] es)[j]? = some (evalExpr db S [] es[j])
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => rfl
  | _ :: xs, j + 1, hj => evalValues_getElem? db S xs j (by simp at hj; omega)

private theorem exprsNoPosFrom_getElem {lvl p : Nat} :
    ∀ (es : List Expr), exprsNoPosFrom lvl p es = true → ∀ (j : Nat) (hj : j < es.length),
      es[j].noPosFrom lvl p = true
  | [], _, _, hj => by simp at hj
  | _ :: _, hnp, 0, _ => (Bool.and_eq_true _ _ |>.mp hnp).1
  | _ :: xs, hnp, j + 1, hj => exprsNoPosFrom_getElem xs (Bool.and_eq_true _ _ |>.mp hnp).2 j (by simp at hj; omega)

private theorem evalItems_mkSeedItems (db : Tables α) (S : Stack α) (grp : List (Level α))
    (sk : List Expr) (hsk : noAggValues sk = true) :
    evalItems db S grp (mkSeedItems sk) =
    (List.range sk.length).map fun i => ("__mk" ++ toString i, (evalValues db S [] sk)[i]?.join) := by
  have haux : ∀ (l : List Nat), (∀ i ∈ l, i < sk.length) →
      evalItems db S grp (l.filterMap fun i => match sk[i]? with | some e => some (e, "__mk" ++ toString i) | none => none) =
      l.map fun i => ("__mk" ++ toString i, (evalValues db S [] sk)[i]?.join) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i rest ih =>
      have hi : i < sk.length := hl i (List.mem_cons_self ..)
      have hget : sk[i]? = some sk[i] := List.getElem?_eq_getElem hi
      simp only [List.filterMap_cons, hget, evalItems, List.map_cons]
      have hval : (evalValues db S [] sk)[i]?.join = evalExpr db S [] sk[i] := by
        rw [evalValues_getElem? db S sk i hi]; rfl
      have ha : ∀ xs : List Expr, noAggValues xs = true → ∀ e ∈ xs, e.noAgg = true := by
        intro xs hxs e he
        induction xs with
        | nil => cases he
        | cons x xs ih =>
          simp only [noAggValues, Bool.and_eq_true] at hxs
          rcases List.mem_cons.mp he with rfl | he
          · exact hxs.1
          · exact ih hxs.2 he
      rw [noAgg_grp db S grp _ (ha sk hsk _ (List.getElem_mem hi)), hval,
        ih (fun x hx => hl x (List.mem_cons_of_mem i hx))]
  exact haux (List.range sk.length) (fun i hi => List.mem_range.mp hi)

private theorem lookupCell_mkSeedRow (vals : List (Option α)) (hnd : (mkKeyNames vals.length).Nodup)
    (i : Nat) (hi : i < vals.length) :
    lookupCell ((List.range vals.length).map fun k => ("__mk" ++ toString k, vals[k]?.join)) ("__mk" ++ toString i) =
    vals[i]?.join := by
  have haux : ∀ (l : List Nat), (∀ x ∈ l, x < vals.length) → i ∈ l →
      lookupCell (l.map fun k => ("__mk" ++ toString k, vals[k]?.join)) ("__mk" ++ toString i) = vals[i]?.join := by
    intro l hlt hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      simp only [lookupCell, List.map_cons, List.find?]
      cases hbeq : (("__mk" ++ toString x) == ("__mk" ++ toString i)) with
      | true =>
        have heq := nodup_mkKeyNames_inj hnd (hlt x (List.mem_cons_self ..)) hi (beq_iff_eq.mp hbeq)
        subst heq; rfl
      | false =>
        rcases List.mem_cons.mp hm with rfl | hxs
        · simp at hbeq
        · exact ih (fun y hy => hlt y (List.mem_cons_of_mem x hy)) hxs
  exact haux (List.range vals.length) (fun x hx => List.mem_range.mp hx) (List.mem_range.mpr hi)

private theorem map_lookupCell_mkSeedRow (vals : List (Option α)) (hnd : (mkKeyNames vals.length).Nodup) :
    (List.range vals.length).map (fun i =>
      lookupCell ((List.range vals.length).map fun k => ("__mk" ++ toString k, vals[k]?.join)) ("__mk" ++ toString i)) =
    vals := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [lookupCell_mkSeedRow vals hnd i h2, List.getElem?_eq_getElem h2]
    rfl

private theorem holdsAll_mkJoinConds_iff (db : Tables α) (lv : Level α) (row : Row α)
    (sk : List Expr) (sk' : List (Option α))
    (hnd : (mkKeyNames sk.length).Nodup)
    (hnp : exprsNoPosFrom 0 lv.length sk = true)
    (hlen : sk'.length = sk.length) :
    holdsAll db [lv ++ [fun c => match (List.range sk.length).find? (fun k => c == "__mk" ++ toString k) with
        | some k => sk'[k]?.join
        | none => row c]] (mkJoinConds lv.length sk) = true ↔
    ((evalValues db [lv] [] sk).any Option.isNone = false ∧ evalValues db [lv] [] sk = sk') := by
  let row' : Row α := fun c => match (List.range sk.length).find? (fun k => c == "__mk" ++ toString k) with
    | some k => sk'[k]?.join
    | none => row c
  have haux : ∀ (l : List Nat), (∀ i ∈ l, i < sk.length) →
      (holdsAll db [lv ++ [row']] (l.filterMap fun i => match sk[i]? with | some e => some (.cmp .eq e (.col 0 lv.length ("__mk" ++ toString i))) | none => none) = true ↔
       ∀ i ∈ l, isTrue (cmpCell .eq ((evalValues db [lv] [] sk)[i]?.join) (sk'[i]?.join)) = true) := by
    intro l hl
    induction l with
    | nil => simp [holdsAll]
    | cons i rest ih =>
      have hi : i < sk.length := hl i (List.mem_cons_self ..)
      have hget : sk[i]? = some sk[i] := List.getElem?_eq_getElem hi
      simp only [List.filterMap_cons, hget, holdsAll, Bool.and_eq_true]
      have hnp_i : sk[i].noPosFrom 0 lv.length = true :=
        exprsNoPosFrom_getElem sk hnp i hi
      have hev : evalExpr db [lv ++ [row']] [] sk[i] = (evalValues db [lv] [] sk)[i]?.join := by
        have h1 := evalExpr_noPosFrom db [] lv [row'] sk[i] hnp_i
        simp only [List.nil_append] at h1
        rw [h1, evalValues_getElem? db [lv] sk i hi]; rfl
      have hcol : lookupCol [lv ++ [row']] 0 lv.length ("__mk" ++ toString i) = sk'[i]?.join := by
        simp only [lookupCol, List.getElem?_cons_zero]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        exact tagMk_lookup sk.length hnd sk' row i hi
      simp only [evalExpr, hev, hcol]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem i hx))]
      constructor
      · intro ⟨h1, h2⟩ j hj
        rcases List.mem_cons.mp hj with rfl | hr
        · exact h1
        · exact h2 j hr
      · intro h
        exact ⟨h i (List.mem_cons_self ..), fun j hj => h j (List.mem_cons_of_mem i hj)⟩
  rw [mkJoinConds, haux (List.range sk.length) (fun i hi => List.mem_range.mp hi)]
  have hlenv : (evalValues db [lv] [] sk).length = sk.length := evalValues_length db [lv] sk
  constructor
  · intro h
    constructor
    · rw [Bool.eq_false_iff]; intro hany
      obtain ⟨v, hv, hvn⟩ := List.any_eq_true.mp hany
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hv
      have hi' : i < sk.length := hlenv ▸ hi
      have h1 := h i (List.mem_range.mpr hi')
      rw [List.getElem?_eq_getElem hi] at h1
      simp only [Option.join, Option.bind, hget] at h1
      cases v with
      | none => simp [cmpCell, isTrue, truthOf] at h1
      | some _ => simp at hvn
    · apply List.ext_getElem (by omega)
      intro i h1 h2
      have hi' : i < sk.length := hlenv ▸ h1
      have hm := h i (List.mem_range.mpr hi')
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hm
      simp only [Option.join, Option.bind, id] at hm
      obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff_m _ _).mp hm
      rw [hx1, hx2]
  · rintro ⟨hnone, rfl⟩ i hi
    have hi' : i < (evalValues db [lv] [] sk).length := by rw [hlenv]; exact List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hi']
    simp only [Option.join]
    cases hval : (evalValues db [lv] [] sk)[i] with
    | none =>
      have : (evalValues db [lv] [] sk).any Option.isNone = true :=
        List.any_eq_true.mpr ⟨none, hval ▸ List.getElem_mem hi', rfl⟩
      rw [hnone] at this; cases this
    | some x =>
      exact (isTrue_cmpCell_eq_iff_m (some x) (some x)).mpr ⟨x, rfl, rfl⟩

private theorem flatMap_filter_unique_mem {β γ : Type} [DecidableEq β]
    (xs : List β) (x : β) (f : β → List γ) (p : β → γ → Bool)
    (hnd : xs.Nodup) (hmem : x ∈ xs)
    (hmatch : ∀ y ∈ xs, ∀ z ∈ f y, p y z = decide (y = x)) :
    (xs.flatMap fun y => (f y).filter (p y)).map id = f x := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.map_id, List.flatMap_cons]
    obtain ⟨hy_not_in, hnd_ys⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | hys
    · have h1 : (f x).filter (p x) = f x := by
        rw [List.filter_eq_self]; intro z hz
        rw [hmatch x (List.mem_cons_self ..) z hz]; simp
      have h2 : ys.flatMap (fun w => (f w).filter (p w)) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro w hw
        rw [List.filter_eq_nil_iff]; intro z hz
        rw [hmatch w (List.mem_cons_of_mem x hw) z hz]
        have hne : w ≠ x := fun h => hy_not_in (h ▸ hw)
        simp [hne]
      rw [h1, h2, List.append_nil]
    · have hne : y ≠ x := fun h => hy_not_in (h ▸ hys)
      have h1 : (f y).filter (p y) = [] := by
        rw [List.filter_eq_nil_iff]; intro z hz
        rw [hmatch y (List.mem_cons_self ..) z hz]; simp [hne]
      rw [h1, List.nil_append]
      have hih := ih hnd_ys hys (fun w hw => hmatch w (List.mem_cons_of_mem y hw))
      simpa using hih

private theorem noPosFrom_mono_aux (lvl p1 p2 : Nat) (hle : p1 ≤ p2) :
    ∀ n,
    (∀ e : Expr, sizeOf e ≤ n → e.noPosFrom lvl p1 = true → e.noPosFrom lvl p2 = true) ∧
    (∀ arms : List (Expr × Expr), sizeOf arms ≤ n → armsNoPosFrom lvl p1 arms = true → armsNoPosFrom lvl p2 arms = true) ∧
    (∀ es : List Expr, sizeOf es ≤ n → exprsNoPosFrom lvl p1 es = true → exprsNoPosFrom lvl p2 es = true)
  | 0 => ⟨fun e h => by cases e <;> simp at h,
          fun a h => by cases a <;> simp at h,
          fun es h => by cases es <;> simp at h⟩
  | n + 1 => by
    obtain ⟨ihE, ihA, ihV⟩ := noPosFrom_mono_aux lvl p1 p2 hle n
    refine ⟨?_, ?_, ?_⟩
    · intro e hsz hnp
      cases e with
      | col l p c =>
        simp only [Expr.noPosFrom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnp ⊢
        rcases hnp with hlt | ⟨rfl, hplt⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨rfl, by omega⟩
      | lit _ | countStar => rfl
      | cmp _ a b | arith _ a b | and a b | or a b | strPred _ a b =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp ⊢
        exact ⟨ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2⟩
      | not a | isNull a | isNotNull a | size a | abs a | agg _ a =>
        simp only [Expr.noPosFrom] at hnp ⊢
        exact ihE a (by simp at hsz; omega) hnp
      | caseWhen arms d =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp ⊢
        exact ⟨ihA arms (by simp at hsz; omega) hnp.1, ihE d (by simp at hsz; omega) hnp.2⟩
      | array xs | fn _ xs =>
        simp only [Expr.noPosFrom] at hnp ⊢
        exact ihV xs (by simp at hsz; omega) hnp
      | «exists» _ | sub _ => simp [Expr.noPosFrom] at hnp
    · intro arms hsz hnp
      cases arms with
      | nil => rfl
      | cons p rest =>
        cases p with | mk c v =>
        simp only [armsNoPosFrom, Bool.and_eq_true] at hnp ⊢
        exact ⟨⟨ihE c (by simp at hsz; omega) hnp.1.1, ihE v (by simp at hsz; omega) hnp.1.2⟩,
          ihA rest (by simp at hsz; omega) hnp.2⟩
    · intro es hsz hnp
      cases es with
      | nil => rfl
      | cons e rest =>
        simp only [exprsNoPosFrom, Bool.and_eq_true] at hnp ⊢
        exact ⟨ihE e (by simp at hsz; omega) hnp.1, ihV rest (by simp at hsz; omega) hnp.2⟩

private theorem noPosFrom_mono {lvl p1 p2 : Nat} (hle : p1 ≤ p2) {e : Expr}
    (h : e.noPosFrom lvl p1 = true) : e.noPosFrom lvl p2 = true :=
  (noPosFrom_mono_aux lvl p1 p2 hle (sizeOf e)).1 e (Nat.le_refl _) h

private theorem width_append_m (fs1 fs2 : List From) : width (fs1 ++ fs2) = width fs1 + width fs2 := by
  induction fs1 with
  | nil => simp [width]
  | cons f r ih => simp only [List.cons_append, width, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem forall2_map_same_m {β γ : Type} {R : γ → γ → Prop} {f g : β → γ} :
    ∀ {xs : List β}, (∀ x ∈ xs, R (f x) (g x)) → Forall2 R (xs.map f) (xs.map g)
  | [], _ => .nil
  | x :: _, h => .cons (h x (List.mem_cons_self ..)) (forall2_map_same_m (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem forall2_flatMap_same_m {β γ : Type} {R : γ → γ → Prop} {f g : β → List γ} :
    ∀ {xs : List β}, (∀ x ∈ xs, Forall2 R (f x) (g x)) → Forall2 R (xs.flatMap f) (xs.flatMap g)
  | [], _ => .nil
  | x :: _, h =>
    Forall2.append (h x (List.mem_cons_self ..)) (forall2_flatMap_same_m (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem magicSetsStep_sound (db : Tables α) (q : Select) :
    evalSelect db [] (magicSetsStep q) = evalSelect db [] q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [magicSetsStep]
    -- Show that whenever `findMagicRec items filter grp pre rest = some (L, magicItem, R, joinConds)`
    -- and `pre ++ rest = froms`, replacing `L ++ [.item rt] ++ R` with `L ++ [.item magicItem] ++ R`
    -- and `filter` with `filter ++ joinConds` preserves `evalSelect db []`.
    suffices ∀ (pre rest : List From), pre ++ rest = froms →
        ∀ L magicItem R joinConds,
          findMagicRec items filter grp pre rest = some (L, magicItem, R, joinConds) →
          evalSelect db [] (.mk d items (L ++ [.item magicItem] ++ R) (filter ++ joinConds) grp ord off lim) =
          evalSelect db [] (.mk d items froms filter grp ord off lim) by
      cases hf : findMagicRec items filter grp [] froms with
      | none => rfl
      | some res =>
        rcases res with ⟨L, magicItem, R, joinConds⟩
        exact this [] froms rfl L magicItem R joinConds hf
    intro pre rest
    induction rest generalizing pre with
    | nil => intro _ _ _ _ _ hf; simp [findMagicRec] at hf
    | cons fr tail ih =>
      intro hcat L magicItem R joinConds hf
      cases fr with
      | leftJoin is on =>
        simp only [findMagicRec] at hf
        exact ih (pre ++ [.leftJoin is on]) (by simp [List.append_assoc, hcat]) L magicItem R joinConds hf
      | item it =>
        cases it with
        | table _ | derived _ | lateral _ | unnest _ | magicRecTrail _ _ _ _ _ _ _ _ _ _ =>
          simp only [findMagicRec] at hf
          exact ih (pre ++ [.item _]) (by simp [List.append_assoc, hcat]) L magicItem R joinConds hf
        | recTrail et near far eid tt tk tc minD sk sc prior kf =>
          simp only [findMagicRec] at hf
          split at hf
          · rename_i hcond
            cases hf
            subst hcat
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at hcond
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmin, hprior⟩, hlen⟩, htk_pos⟩, hnd_mk⟩, hsk_np⟩, hsk_noAgg⟩, hkf_const⟩, _⟩, _⟩, _⟩, hR⟩, hIts⟩, hFilt⟩, hGrp⟩ := hcond
            subst hprior
            have hnd_sk_names : (mkKeyNames sk.length).Nodup := hlen ▸ hnd_mk
            let pos := width pre
            let aliases := mkKeyNames tk.length
            let preFilter := magicSeedFilters pos filter
            let seed : Select := .mk true (mkSeedItems sk) pre (preFilter ++ sk.map Expr.isNotNull) none [] 0 none
            let iLat : Item := .recTrail et near far eid tt tk tc minD sk sc [] kf
            let iDer : Item := .magicRecTrail seed et near far eid tt tk tc minD kf
            let lifted := mkJoinConds pos sk
            -- Both sides filter by `filter`, which implies `preFilter`!
            -- So we only need `Forall2 (LevAgree pos aliases)` after filtering `L ++ [.item iLat]` by `preFilter`
            -- and `L ++ [.item iDer]` by `preFilter ++ lifted`!
            have hseed_rows :
                let seedKeys := (evalSelect db [] seed).map fun row =>
                  (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)
                seedKeys.Nodup ∧
                (∀ sk' ∈ seedKeys, sk'.length = sk.length) ∧
                (∀ lv ∈ evalFroms db [] pre [[]],
                  holdsAll db [lv] preFilter = true →
                  (evalValues db [lv] [] sk).any Option.isNone = false →
                  evalValues db [lv] [] sk ∈ seedKeys) := by
              -- Compute `evalSelect db [] seed`.
              have hseed_eval : evalSelect db [] seed =
                  uniqueBy id (((evalFroms db [] pre [[]]).filter fun lv =>
                    holdsAll db [lv] (preFilter ++ sk.map Expr.isNotNull)).map fun lv =>
                      (List.range sk.length).map fun i => ("__mk" ++ toString i, (evalValues db [lv] [] sk)[i]?.join)) := by
                simp only [seed, evalSelect, window, orderRows_nil, List.drop_zero, List.map_map,
                  Function.comp_def, List.nil_append, ↓reduceIte]
                congr 1
                apply List.map_congr_left; intro lv _
                exact evalItems_mkSeedItems db [lv] [lv] sk hsk_noAgg
              have hsk_map : ((evalSelect db [] seed).map fun row =>
                  (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)) =
                  uniqueBy id (((evalFroms db [] pre [[]]).filter fun lv =>
                    holdsAll db [lv] (preFilter ++ sk.map Expr.isNotNull)).map fun lv =>
                      evalValues db [lv] [] sk) := by
                rw [hseed_eval, hlen]
                let enc : List (Option α) → OutRow α := fun vals =>
                  (List.range sk.length).map fun i => ("__mk" ++ toString i, vals[i]?.join)
                let dec : OutRow α → List (Option α) := fun row =>
                  (List.range sk.length).map fun i => lookupCell row ("__mk" ++ toString i)
                have hdec_enc : ∀ vals : List (Option α), vals.length = sk.length → dec (enc vals) = vals := by
                  intro vals hvl
                  simpa [dec, enc, hvl] using map_lookupCell_mkSeedRow vals (hvl ▸ hnd_sk_names)
                have hcomm : ∀ (l : List (List (Option α))), (∀ x ∈ l, x.length = sk.length) →
                    (uniqueBy id (l.map enc)).map dec = uniqueBy id l := by
                  intro l hl
                  induction l with
                  | nil => rfl
                  | cons y ys ihl =>
                    have hy : y.length = sk.length := hl y (List.mem_cons_self ..)
                    have hys : ∀ x ∈ ys, x.length = sk.length := fun x hx => hl x (List.mem_cons_of_mem y hx)
                    simp only [List.map_cons, uniqueBy, id]
                    have hany : (ys.map enc).any (fun z => decide (z = enc y)) = ys.any (fun z => decide (z = y)) := by
                      apply Bool.eq_iff_iff.mpr
                      simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
                      constructor
                      · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
                        have hd := congrArg dec he
                        rw [hdec_enc z (hys z hz), hdec_enc y hy] at hd
                        exact ⟨z, hz, hd⟩
                      · rintro ⟨z, hz, rfl⟩
                        exact ⟨enc z, ⟨z, hz, rfl⟩, rfl⟩
                    simp only [hany]
                    split
                    · exact ihl hys
                    · simp only [List.map_cons, hdec_enc y hy, ihl hys]
                have hmap_eq : (((evalFroms db [] pre [[]]).filter fun lv =>
                    holdsAll db [lv] (preFilter ++ sk.map Expr.isNotNull)).map fun lv =>
                      (List.range sk.length).map fun i => ("__mk" ++ toString i, (evalValues db [lv] [] sk)[i]?.join)) =
                    (((evalFroms db [] pre [[]]).filter fun lv =>
                      holdsAll db [lv] (preFilter ++ sk.map Expr.isNotNull)).map fun lv =>
                        evalValues db [lv] [] sk).map enc := by
                  simp [List.map_map, Function.comp_def, enc]
                rw [hmap_eq]
                exact hcomm _ (fun x hx => by
                  obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hx
                  exact evalValues_length db [lv] sk)
              rw [hsk_map]
              refine ⟨uniqueBy_id_nodup _, ?_, ?_⟩
              · intro sk' hmem
                have hmem' := (uniqueBy_id_mem _ sk').mp hmem
                obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hmem'
                exact evalValues_length db [lv] sk
              · intro lv hlv hpf hnn
                rw [uniqueBy_id_mem]
                apply List.mem_map.mpr
                refine ⟨lv, List.mem_filter.mpr ⟨hlv, ?_⟩, rfl⟩
                rw [holdsAll_append_m, hpf, Bool.true_and]
                exact (holdsAll_isNotNull_iff db [lv] sk).mpr hnn
            -- Now prove the main `Forall2 (LevAgree pos aliases)` on the filtered `pre ++ [.item ...]` rows!
            have hpre_len : ∀ lv ∈ evalFroms db [] pre [[]], lv.length = pos :=
              fun lv hlv => by
                have := evalFroms_width_eq db [] pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
                simpa [pos] using this
            have hmid_pre : Forall2 (LevAgree pos aliases)
                ((evalFroms db [] (pre ++ [.item iLat]) [[]]).filter fun cur => holdsAll db [cur] preFilter)
                ((evalFroms db [] (pre ++ [.item iDer]) [[]]).filter fun cur => holdsAll db [cur] (preFilter ++ lifted)) := by
              rw [evalFroms_append, evalFroms_append]
              simp only [evalFroms]
              rw [filter_flatMap_m, filter_flatMap_m]
              -- Pointwise on each `lv ∈ evalFroms db [] pre [[]]`.
              have hstep : ∀ lv ∈ evalFroms db [] pre [[]],
                  Forall2 (LevAgree pos aliases)
                    (((evalItem db [] lv iLat).map fun row => lv ++ [row]).filter fun cur => holdsAll db [cur] preFilter)
                    (((evalItem db [] lv iDer).map fun row => lv ++ [row]).filter fun cur => holdsAll db [cur] (preFilter ++ lifted)) := by
                intro lv hlv
                have hlv_len : lv.length = pos := hpre_len lv hlv
                have hpf_inv : ∀ row : Row α, holdsAll db [lv ++ [row]] preFilter = holdsAll db [lv] preFilter := by
                  intro row
                  apply holdsAll_noPosFrom_m db lv [row] preFilter
                  intro e he
                  rw [hlv_len]
                  exact (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).1
                cases hpf : holdsAll db [lv] preFilter with
                | false =>
                  have h1 : (((evalItem db [] lv iLat).map fun row => lv ++ [row]).filter fun cur => holdsAll db [cur] preFilter) = [] := by
                    rw [List.filter_eq_nil_iff]; intro cur hcur
                    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hcur
                    rw [hpf_inv, hpf]; decide
                  have h2 : (((evalItem db [] lv iDer).map fun row => lv ++ [row]).filter fun cur => holdsAll db [cur] (preFilter ++ lifted)) = [] := by
                    rw [List.filter_eq_nil_iff]; intro cur hcur
                    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hcur
                    simp [holdsAll_append_m, hpf_inv, hpf]
                  rw [h1, h2]; exact .nil
                | true =>
                  have h1 : (((evalItem db [] lv iLat).map fun row => lv ++ [row]).filter fun cur => holdsAll db [cur] preFilter) =
                      (evalItem db [] lv iLat).map fun row => lv ++ [row] := by
                    rw [List.filter_eq_self]; intro cur hcur
                    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hcur
                    rw [hpf_inv, hpf]
                  have h2 : (((evalItem db [] lv iDer).map fun row => lv ++ [row]).filter fun cur => holdsAll db [cur] (preFilter ++ lifted)) =
                      ((evalItem db [] lv iDer).filter fun row => holdsAll db [lv ++ [row]] lifted).map fun row => lv ++ [row] := by
                    rw [List.filter_map]
                    congr 1; congr 1; funext row
                    simp only [Function.comp_def, holdsAll_append_m, hpf_inv, hpf, Bool.true_and]
                  rw [h1, h2]
                  -- Now compare `evalItem db [] lv iLat` vs `(evalItem db [] lv iDer).filter (holdsAll lifted)`.
                  cases hnn : (evalValues db [lv] [] sk).any Option.isNone with
                  | true =>
                    have hlat_nil : evalItem db [] lv iLat = [] := by
                      simp only [iLat, evalItem, List.nil_append, evalRecTrailKeyFiltered]
                      split
                      · simp [evalRecTrail, hnn]
                      · split
                        · rfl
                        · simp [evalRecTrail, hnn]
                    have hder_nil : (evalItem db [] lv iDer).filter (fun row => holdsAll db [lv ++ [row]] lifted) = [] := by
                      rw [List.filter_eq_nil_iff]; intro r hr
                      simp only [iDer, evalItem, List.mem_flatMap, List.mem_map] at hr
                      obtain ⟨sk', hsk'_mem, row0, _, rfl⟩ := hr
                      have hsk'_len : sk'.length = sk.length := hseed_rows.2.1 sk' (List.mem_map.mpr hsk'_mem)
                      intro htr
                      have htr' := (holdsAll_mkJoinConds_iff db lv row0 sk sk' hnd_sk_names (hlv_len ▸ hsk_np) hsk'_len).mp (by
                        simpa [lifted, hlv_len, hlen] using htr)
                      rw [hnn] at htr'; cases htr'.1
                    rw [hlat_nil, hder_nil]; exact .nil
                  | false =>
                    obtain ⟨hnd_sk, hlen_sk, hmem_sk⟩ := hseed_rows
                    have hmem_lv : evalValues db [lv] [] sk ∈ ((evalSelect db [] seed).map fun row =>
                        (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)) :=
                      hmem_sk lv hlv hpf hnn
                    let seedKeys := (evalSelect db [] seed).map fun row =>
                      (List.range tk.length).map fun i => lookupCell row ("__mk" ++ toString i)
                    have hder_eq : (evalItem db [] lv iDer).filter (fun row => holdsAll db [lv ++ [row]] lifted) =
                        (evalRecTrailKeyFiltered (db et) (db tt) near far eid tk minD
                          (evalValues db [lv] [] sk) [] [] (evalKeyFilters db [] [] kf)).map fun row =>
                          fun c => match (List.range tk.length).find? (fun k => c == "__mk" ++ toString k) with
                            | some k => (evalValues db [lv] [] sk)[k]?.join
                            | none => row c := by
                      have hflat : evalItem db [] lv iDer =
                          seedKeys.flatMap fun sk' =>
                            (evalRecTrailKeyFiltered (db et) (db tt) near far eid tk minD sk' [] [] (evalKeyFilters db [] [] kf)).map fun row =>
                              fun c => match (List.range tk.length).find? (fun k => c == "__mk" ++ toString k) with
                                | some k => sk'[k]?.join
                                | none => row c := by
                        rfl
                      rw [hflat, filter_flatMap_m]
                      have hfm := flatMap_filter_unique_mem seedKeys (evalValues db [lv] [] sk)
                        (fun sk' => (evalRecTrailKeyFiltered (db et) (db tt) near far eid tk minD sk' [] [] (evalKeyFilters db [] [] kf)).map fun row =>
                          fun c => match (List.range tk.length).find? (fun k => c == "__mk" ++ toString k) with
                            | some k => sk'[k]?.join
                            | none => row c)
                        (fun _ row => holdsAll db [lv ++ [row]] lifted)
                        hnd_sk hmem_lv
                        (fun sk' hsk' r hr => by
                          obtain ⟨row0, _, rfl⟩ := List.mem_map.mp hr
                          have hsk'_len : sk'.length = sk.length := hlen_sk sk' hsk'
                          have hiff := holdsAll_mkJoinConds_iff db lv row0 sk sk' hnd_sk_names (hlv_len ▸ hsk_np) hsk'_len
                          cases hb : holdsAll db [lv ++ [fun c => match (List.range tk.length).find? (fun k => c == "__mk" ++ toString k) with
                              | some k => sk'[k]?.join | none => row0 c]] lifted with
                          | true =>
                            have ⟨_, heq⟩ := hiff.mp (by simpa [lifted, hlv_len, hlen] using hb)
                            simpa only [hb] using (decide_eq_true heq.symm).symm
                          | false =>
                            have hne : sk' ≠ evalValues db [lv] [] sk := fun heq => by
                              have htr := hiff.mpr ⟨hnn, heq.symm⟩
                              have htr' : holdsAll db [lv ++ [fun c => match (List.range tk.length).find? (fun k => c == "__mk" ++ toString k) with
                                  | some k => sk'[k]?.join | none => row0 c]] lifted = true := by
                                simpa [lifted, hlv_len, hlen] using htr
                              rw [hb] at htr'; cases htr'
                            simpa only [hb] using (decide_eq_false hne).symm)
                      simpa using hfm
                    rw [hder_eq]
                    have hlat_eq : evalItem db [] lv iLat =
                        evalRecTrailKeyFiltered (db et) (db tt) near far eid tk minD
                          (evalValues db [lv] [] sk) [] [] (evalKeyFilters db [] [] kf) := by
                      simp only [iLat, evalItem, List.nil_append]
                      rw [evalKeyFilters_const db lv kf hkf_const]
                      exact evalRecTrailKeyFiltered_minDepth_ge1_srcRow _ _ _ _ _ _ _ _ _ _ _ _ hmin
                    rw [hlat_eq, List.map_map]
                    apply forall2_map_same_m
                    intro row _
                    exact ⟨lv, [], row, _, hlv_len, by simp, by simp [Function.comp_def],
                      tagMk_rowAgree tk.length (evalValues db [lv] [] sk) row⟩
              exact forall2_flatMap_same_m hstep
            -- Now lift `hmid_pre` across `post` and the enclosing `SELECT`!
            have hpf_ext : ∀ cur ∈ evalFroms db [] (pre ++ [.item iLat]) [[]], ∀ ext : Level α,
                holdsAll db [cur ++ ext] preFilter = holdsAll db [cur] preFilter := by
              intro cur hcur ext
              have hcur_len : cur.length = pos + 1 := by
                have := evalFroms_width_eq db [] (pre ++ [.item iLat]) 0 [[]]
                  (fun x hx => by simp at hx; subst hx; rfl) cur hcur
                simpa only [pos, Nat.zero_add, width_append_m] using this
              apply holdsAll_noPosFrom_m db cur ext preFilter
              intro e he
              exact noPosFrom_mono (by omega) ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).1)
            have hpf_lifted_ext : ∀ cur ∈ evalFroms db [] (pre ++ [.item iDer]) [[]], ∀ ext : Level α,
                holdsAll db [cur ++ ext] (preFilter ++ lifted) = holdsAll db [cur] (preFilter ++ lifted) := by
              intro cur hcur ext
              have hcur_len : cur.length = pos + 1 := by
                have := evalFroms_width_eq db [] (pre ++ [.item iDer]) 0 [[]]
                  (fun x hx => by simp at hx; subst hx; rfl) cur hcur
                simpa only [pos, Nat.zero_add, width_append_m] using this
              apply holdsAll_noPosFrom_m db cur ext (preFilter ++ lifted)
              intro e he
              rcases List.mem_append.mp he with h1 | h2
              · exact noPosFrom_mono (by omega) ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h1).2).1)
              · simp only [lifted, mkJoinConds, List.mem_filterMap] at h2
                obtain ⟨i, hi, heq⟩ := h2
                have hi' : i < sk.length := List.mem_range.mp hi
                have hget : sk[i]? = some sk[i] := List.getElem?_eq_getElem hi'
                rw [hget] at heq; cases heq
                have hnp_i : sk[i].noPosFrom 0 pos = true := exprsNoPosFrom_getElem sk hsk_np i hi'
                simp only [Expr.noPosFrom, Bool.and_eq_true]
                exact ⟨noPosFrom_mono (by omega) hnp_i, by simp [hcur_len]⟩
            -- Combine with `evalFroms_agree` across `post` and `evalSelect`!
            have hrows_post : Forall2 (LevAgree pos aliases)
                ((evalFroms db [] (pre ++ [.item iLat] ++ tail) [[]]).filter fun cur => holdsAll db [cur] preFilter)
                ((evalFroms db [] (pre ++ [.item iDer] ++ tail) [[]]).filter fun cur => holdsAll db [cur] (preFilter ++ lifted)) := by
              simp only [evalFroms_append db [] (pre ++ [.item iLat]) tail,
                evalFroms_append db [] (pre ++ [.item iDer]) tail]
              rw [
                ← evalFroms_filter_comm db [] tail (fun cur => holdsAll db [cur] preFilter) _ hpf_ext,
                ← evalFroms_filter_comm db [] tail (fun cur => holdsAll db [cur] (preFilter ++ lifted)) _ hpf_lifted_ext]
              exact evalFroms_agree db [] tail hR hmid_pre
            have hpreFilter_kept (cur : Level α) (h : holdsAll db [cur] filter = true) :
                holdsAll db [cur] preFilter = true :=
              holdsAll_filter_of_holdsAll db [cur] _ (simplifyFilters filter)
                ((holdsAll_simplifyFilters db [cur] filter).trans h)
            have hkept : Forall2 (LevAgree pos aliases)
                ((evalFroms db [] (pre ++ [.item iLat] ++ tail) [[]]).filter fun cur => holdsAll db [cur] filter)
                ((evalFroms db [] (pre ++ [.item iDer] ++ tail) [[]]).filter fun cur => holdsAll db [cur] (filter ++ lifted)) := by
              have hlat_f : (evalFroms db [] (pre ++ [.item iLat] ++ tail) [[]]).filter (fun cur => holdsAll db [cur] filter) =
                  ((evalFroms db [] (pre ++ [.item iLat] ++ tail) [[]]).filter (fun cur => holdsAll db [cur] preFilter)).filter
                    (fun cur => holdsAll db [cur] filter) := by
                rw [List.filter_filter]; apply List.filter_congr; intro cur _
                cases hf' : holdsAll db [cur] filter with
                | false => simp
                | true => simp [hpreFilter_kept cur hf']
              have hder_f : (evalFroms db [] (pre ++ [.item iDer] ++ tail) [[]]).filter (fun cur => holdsAll db [cur] (filter ++ lifted)) =
                  ((evalFroms db [] (pre ++ [.item iDer] ++ tail) [[]]).filter (fun cur => holdsAll db [cur] (preFilter ++ lifted))).filter
                    (fun cur => holdsAll db [cur] filter) := by
                rw [List.filter_filter]; apply List.filter_congr; intro cur _
                simp only [holdsAll_append_m]
                cases hf' : holdsAll db [cur] filter with
                | false => simp
                | true => simp [hpreFilter_kept cur hf']
              rw [hlat_f, hder_f]
              exact Forall2.filter (p := fun cur => holdsAll db [cur] filter) (q := fun cur => holdsAll db [cur] filter)
                (fun a b hab => holdsAll_agree db [] hFilt hab) hrows_post
            exact evalSelect_of_kept_agree db [] d items _ _ _ _ grp ord off lim hIts hGrp (by
              simpa only [List.nil_append, List.append_assoc, List.cons_append] using hkept)
          · exact ih (pre ++ [.item (.recTrail et near far eid tt tk tc minD sk sc prior kf)])
              (by simp [List.append_assoc, hcat]) L magicItem R joinConds hf
where
  filter_flatMap_m {β γ : Type} (p : γ → Bool) (f : β → List γ) (xs : List β) :
      (xs.flatMap f).filter p = xs.flatMap (fun x => (f x).filter p) := by
    induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.flatMap_cons, List.filter_append, ih]

private theorem magicSetsIter_sound (db : Tables α) :
    ∀ n q, evalSelect db [] (magicSetsIter n q) = evalSelect db [] q
  | 0, _ => rfl
  | n + 1, q => by
    simp only [magicSetsIter]
    rw [magicSetsIter_sound db n (magicSetsStep q), magicSetsStep_sound db q]

private theorem magicSetsItems_map_nullRow :
    ∀ is : List Item, (magicSetsItems is).map (fun _ => (nullRow : Row α)) = is.map (fun _ => nullRow)
  | [] => rfl
  | .derived _ :: rest => by simp [magicSetsItems, magicSetsItems_map_nullRow rest]
  | .table _ :: rest => by simp [magicSetsItems, magicSetsItems_map_nullRow rest]
  | .lateral _ :: rest => by simp [magicSetsItems, magicSetsItems_map_nullRow rest]
  | .unnest _ :: rest => by simp [magicSetsItems, magicSetsItems_map_nullRow rest]
  | .recTrail .. :: rest => by simp [magicSetsItems, magicSetsItems_map_nullRow rest]
  | .magicRecTrail .. :: rest => by simp [magicSetsItems, magicSetsItems_map_nullRow rest]

private theorem flatMap_congr_m {β γ : Type} {xs : List β} {f g : β → List γ}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem magicSets_aux (db : Tables α) :
    ∀ n,
    (∀ q : Query, sizeOf q ≤ n → evalSelect db [] (magicSets q) = evalSelect db [] q) ∧
    (∀ fs : List From, sizeOf fs ≤ n → ∀ acc : List (Level α),
      evalFroms db [] (magicSetsFroms fs) acc = evalFroms db [] fs acc) ∧
    (∀ is : List Item, sizeOf is ≤ n → ∀ acc : List (Level α),
      crossItems db [] (magicSetsItems is) acc = crossItems db [] is acc)
  | 0 => ⟨fun q h => by cases q <;> simp at h,
          fun fs h => by cases fs <;> simp at h,
          fun is h => by cases is <;> simp at h⟩
  | n + 1 => by
    obtain ⟨ihQ, ihF, ihI⟩ := magicSets_aux db n
    refine ⟨?_, ?_, ?_⟩
    · intro q hsz
      cases q with
      | unionAll names a b =>
        simp only [magicSets, evalSelect]
        rw [ihQ a (by simp at hsz; omega), ihQ b (by simp at hsz; omega)]
      | mk d items froms filter grp ord off lim =>
        simp only [magicSets]
        rw [magicSetsIter_sound db]
        have hfroms := ihF froms (by simp at hsz; omega) [[]]
        unfold evalSelect
        simp only [hfroms]
    · intro fs hsz acc
      cases fs with
      | nil => rfl
      | cons f rest =>
        cases f with
        | item i =>
          cases i with
          | derived q =>
            simp only [magicSetsFroms, evalFroms]
            rw [ihF rest (by simp at hsz; omega)]
            congr 1; apply flatMap_congr_m; intro lv _
            simp only [evalItem, ihQ q (by simp at hsz; omega)]
          | table _ | lateral _ | unnest _ | recTrail _ _ _ _ _ _ _ _ _ _ _ _ | magicRecTrail _ _ _ _ _ _ _ _ _ _ =>
            simp only [magicSetsFroms, evalFroms]
            exact ihF rest (by simp at hsz; omega) _
        | leftJoin is on =>
          simp only [magicSetsFroms, evalFroms]
          rw [ihF rest (by simp at hsz; omega)]
          congr 1; apply flatMap_congr_m; intro lv _
          rw [ihI is (by simp at hsz; omega) [lv], magicSetsItems_map_nullRow]
    · intro is hsz acc
      cases is with
      | nil => rfl
      | cons i rest =>
        cases i with
        | derived q =>
          simp only [magicSetsItems, crossItems]
          rw [ihI rest (by simp at hsz; omega)]
          congr 1; apply flatMap_congr_m; intro lv _
          simp only [evalItem, ihQ q (by simp at hsz; omega)]
        | table _ | lateral _ | unnest _ | recTrail _ _ _ _ _ _ _ _ _ _ _ _ | magicRecTrail _ _ _ _ _ _ _ _ _ _ =>
          simp only [magicSetsItems, crossItems]
          exact ihI rest (by simp at hsz; omega) _

/-- **`magicSets_sound`**: set-at-a-time Magic Sets decorrelation for `WITH RECURSIVE`
is exact (same rows, multiplicities, NULLs, and order on every database). -/
theorem magicSets_sound (db : Tables α) (q : Query) :
    evalQuery db (magicSets q) = evalQuery db q :=
  (magicSets_aux db (sizeOf q)).1 q (Nat.le_refl _)

private theorem magicSetsStep_outputNames : ∀ q : Select, (magicSetsStep q).outputNames = q.outputNames
  | .unionAll .. => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [magicSetsStep]
    cases findMagicRec items filter grp [] froms <;> rfl

private theorem magicSetsIter_outputNames : ∀ n q, (magicSetsIter n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    simp only [magicSetsIter]
    rw [magicSetsIter_outputNames n, magicSetsStep_outputNames]

theorem magicSets_outputNames : ∀ q : Query, (magicSets q).outputNames = q.outputNames
  | .unionAll .. => rfl
  | .mk .. => by simp only [magicSets]; rw [magicSetsIter_outputNames]; rfl

end Soundness

end CypherLean.Sql
