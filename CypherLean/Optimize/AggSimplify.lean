import CypherLean.Mapping
import CypherLean.Sql.Traverse
import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.ExprSimplify

/-!
# Aggregate Simplification Passes (`agg.reduce-functions`, `agg.scalar-aggregate-merge`, `agg.merge-stacked`)

Three verified, semantics-preserving SQL IR optimization passes for aggregates:

1. **`aggReduceFunctions` (`agg.reduce-functions`):**
   - Rewrites `COUNT(e)` → `COUNT(*)` whenever `e.isAlwaysNonNull = true` or `e` is a
     `NOT NULL` column of a guaranteed inner base table (under `NotNullDb m db`).
   - Rewrites `COUNT(DISTINCT pk)` → `COUNT(*)` when the query scans a single base node
     table whose single-column primary key is `[pk]` (under `ValidDb m db`).

2. **`aggScalarMerge` (`agg.scalar-aggregate-merge`):**
   - Merges ≥ 2 scalar aggregate subqueries in a 1-row `SELECT`
     (`SELECT (SELECT agg₁ FROM f WHERE p), (SELECT agg₂ FROM f WHERE p), ...`)
     that share the exact same `(FROM, WHERE)` scan (plus any constant expressions) into
     a single `GROUP BY ()` scan `SELECT agg₁', agg₂', ... FROM f' WHERE p'`.

3. **`aggMergeStacked` (`agg.merge-stacked`):**
   - Collapses stacked single-group aggregates over a grouped derived table
     (`SUM(COUNT(*))` → `COUNT(*)`, `MIN(MIN(x))` → `MIN(x)`, `MAX(MAX(x))` → `MAX(x)`)
     under `AggDecompLaws α`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Pass 1: Aggregate Function Reduction (`agg.reduce-functions`) -/

/-- Check whether `tbl` is declared as a node table with single-column primary key `[pk]`. -/
def aggSimpIsNodeSinglePk (m : Mapping) (tbl pk : String) : Bool :=
  m.nodes.any fun nm => nm.table == tbl && nm.key == [pk]

/-- Extract the table name when `froms` is a single inner base table `[.item (.table tbl)]`. -/
def aggSimpSingleBaseTable : List From → Option String
  | [.item (.table tbl)] => some tbl
  | _ => none

/-- Local reduction step for an aggregate `.agg fn e'` whose argument `e'` is already reduced. -/
def aggSimpReduceAgg (m : Mapping) (tbls : List (Nat × String)) (singleTbl : Option String)
    (lvl : Nat) (fn : AggFn) (e' : Expr) : Expr :=
  match fn with
  | .count =>
    if e'.isAlwaysNonNull then .countStar
    else match e' with
      | .col l p c =>
        if l == lvl && isInnerNotNullCol m tbls p c then .countStar
        else .agg .count e'
      | _ => .agg .count e'
  | .countDistinct =>
    match singleTbl, e' with
    | some tbl, .col l p c =>
      if l == lvl && p == 0 && aggSimpIsNodeSinglePk m tbl c then .countStar
      else .agg .countDistinct e'
    | _, _ => .agg .countDistinct e'
  | _ => .agg fn e'

mutual
/-- Rewrite reducible `COUNT` and `COUNT(DISTINCT ...)` aggregates in an expression at level `lvl`
(leaving subqueries `.exists`/`.sub` to `transformBottomUp`). -/
def aggSimpReduceExpr (m : Mapping) (tbls : List (Nat × String)) (singleTbl : Option String)
    (lvl : Nat) : Expr → Expr
  | .agg fn e => aggSimpReduceAgg m tbls singleTbl lvl fn (aggSimpReduceExpr m tbls singleTbl lvl e)
  | .cmp op a b => .cmp op (aggSimpReduceExpr m tbls singleTbl lvl a) (aggSimpReduceExpr m tbls singleTbl lvl b)
  | .arith op a b => .arith op (aggSimpReduceExpr m tbls singleTbl lvl a) (aggSimpReduceExpr m tbls singleTbl lvl b)
  | .and a b => .and (aggSimpReduceExpr m tbls singleTbl lvl a) (aggSimpReduceExpr m tbls singleTbl lvl b)
  | .or a b => .or (aggSimpReduceExpr m tbls singleTbl lvl a) (aggSimpReduceExpr m tbls singleTbl lvl b)
  | .not a => .not (aggSimpReduceExpr m tbls singleTbl lvl a)
  | .isNull a => .isNull (aggSimpReduceExpr m tbls singleTbl lvl a)
  | .isNotNull a => .isNotNull (aggSimpReduceExpr m tbls singleTbl lvl a)
  | .caseWhen arms d =>
    .caseWhen (aggSimpReduceArms m tbls singleTbl lvl arms) (aggSimpReduceExpr m tbls singleTbl lvl d)
  | .size a => .size (aggSimpReduceExpr m tbls singleTbl lvl a)
  | .abs a => .abs (aggSimpReduceExpr m tbls singleTbl lvl a)
  | .strPred op a b => .strPred op (aggSimpReduceExpr m tbls singleTbl lvl a) (aggSimpReduceExpr m tbls singleTbl lvl b)
  | .fn name xs => .fn name (aggSimpReduceExprs m tbls singleTbl lvl xs)
  | .array xs => .array (aggSimpReduceExprs m tbls singleTbl lvl xs)
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .exists q => .exists q
  | .sub q => .sub q

def aggSimpReduceExprs (m : Mapping) (tbls : List (Nat × String)) (singleTbl : Option String)
    (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => aggSimpReduceExpr m tbls singleTbl lvl e :: aggSimpReduceExprs m tbls singleTbl lvl es

def aggSimpReduceArms (m : Mapping) (tbls : List (Nat × String)) (singleTbl : Option String)
    (lvl : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (aggSimpReduceExpr m tbls singleTbl lvl c, aggSimpReduceExpr m tbls singleTbl lvl v) ::
      aggSimpReduceArms m tbls singleTbl lvl rest
end

/-- Apply aggregate function reduction to one `Select`. -/
def aggReduceFunctionsSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let tbls := innerTablePositions froms 0
    let singleTbl := aggSimpSingleBaseTable froms
    let items' := items.map fun (e, n) => (aggSimpReduceExpr m tbls singleTbl lvl e, n)
    .mk d items' froms filter grp ord off lim
  | q@(.unionAll ..) => q

/-- **`aggReduceFunctions`** (`agg.reduce-functions`): bottom-up aggregate function reduction. -/
def aggReduceFunctions (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (aggReduceFunctionsSelect m) 0

private theorem aggReduceFunctionsSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (aggReduceFunctionsSelect m lvl q).outputNames = q.outputNames
  | .mk .. => by simp [aggReduceFunctionsSelect, Select.outputNames, List.map_map]
  | .unionAll .. => rfl

theorem aggReduceFunctions_outputNames (m : Mapping) (q : Query) :
    (aggReduceFunctions m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (aggReduceFunctionsSelect_outputNames m) 0 q

section ReduceSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem aggSimp_filterMap_id_length {β : Type} (xs : List β) (f : β → Option α)
    (h : ∀ x ∈ xs, (f x).isSome = true) :
    ((xs.map f).filterMap id).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    cases hfx : f x with
    | none => rw [hfx] at hx; cases hx
    | some v =>
      simp only [List.map_cons, List.filterMap_cons, id, hfx, List.length_cons]
      exact congrArg (· + 1) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem aggSimp_uniqueBy_id_of_nodup :
    ∀ {xs : List α}, xs.Nodup → uniqueBy id xs = xs
  | [], _ => rfl
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [uniqueBy]
    have hnot : (xs.any fun y => decide (id y = id x)) = false := by
      cases h : xs.any (fun y => decide (id y = id x)) with
      | false => rfl
      | true =>
        simp only [List.any_eq_true, id, decide_eq_true_eq] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact absurd hy hnd.1
    rw [hnot]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (x :: ·) (aggSimp_uniqueBy_id_of_nodup hnd.2)

private theorem aggSimp_nodup_filterMap_id_of_pairwise {β : Type}
    (xs : List β) (f : β → Option α)
    (hpair : xs.Pairwise fun a b => f a ≠ f b) :
    ((xs.map f).filterMap id).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpair
    simp only [List.map_cons, List.filterMap_cons, id]
    cases hfx : f x with
    | none => exact ih hpair.2
    | some v =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hpair.2⟩
      intro hmem
      simp only [List.mem_filterMap, List.mem_map, id] at hmem
      obtain ⟨_, ⟨y, hy, rfl⟩, hfy⟩ := hmem
      exact hpair.1 y hy (by rw [hfx, hfy])

private theorem aggSimp_pairwise_groupBy {β κ : Type} [DecidableEq κ] {R : β → β → Prop}
    (key : β → κ) (xs : List β) (hpair : xs.Pairwise R) :
    ∀ g ∈ groupBy key xs, g.Pairwise R := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → xs.Pairwise R →
      ∀ g ∈ groupBy key xs, g.Pairwise R := by
    intro n; induction n with
    | zero =>
      intro xs hl _ g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl hp g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        rw [List.pairwise_cons] at hp
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hr
        · rw [List.pairwise_cons]
          exact ⟨fun y hy => hp.1 y (List.mem_filter.mp hy).1, hp.2.filter _⟩
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
            (hp.2.filter _) g hr
  exact aux xs.length xs (Nat.le_refl _) hpair

private theorem aggSimp_evalFroms_innerTablePositions (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (known : List (Nat × String)) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv[p]? = some r) →
      ∀ lv ∈ evalFroms db S froms acc,
        ∀ p t, (p, t) ∈ known ++ innerTablePositions froms pos → ∃ r ∈ db t, lv[p]? = some r
  | [], _, _, _, hacc, lv, hlv => by
    intro p t hmem
    simp only [evalFroms] at hlv
    simp only [innerTablePositions, List.append_nil] at hmem
    exact (hacc lv hlv).2 p t hmem
  | .item it :: rest, pos, known, acc, hacc, lv, hlv => by
    have hpreserve : ∀ lv' ∈ acc.flatMap (fun lv => (evalItem db S lv it).map (fun r => lv ++ [r])),
        lv'.length = pos + 1 ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      refine ⟨by simp [hlen], fun p t hpt => ?_⟩
      obtain ⟨r0, hr0, hget⟩ := hk p t hpt
      have hlt : p < lv0.length := by
        cases hlt' : Nat.decLt p lv0.length with
        | isTrue h => exact h
        | isFalse h =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
          cases hget
      exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
    cases it with
    | table tname =>
      simp only [evalFroms, evalItem, innerTablePositions] at hlv ⊢
      have hnext : ∀ lv' ∈ acc.flatMap (fun lv => (db tname).map (fun r => lv ++ [r])),
          lv'.length = pos + 1 ∧
          ∀ p t, (p, t) ∈ known ++ [(pos, tname)] → ∃ r ∈ db t, lv'[p]? = some r := by
        intro lv' hlv'
        obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap
        have ⟨hlen, hk⟩ := hacc lv0 hlv0
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hpt
        rcases hpt with hpt | ⟨rfl, rfl⟩
        · obtain ⟨r0, hr0, hget⟩ := hk p t hpt
          have hlt : p < lv0.length := by
            cases hlt' : Nat.decLt p lv0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
        · exact ⟨r, hr, by simp [hlen]⟩
      have hrec := aggSimp_evalFroms_innerTablePositions db S rest (pos + 1) (known ++ [(pos, tname)]) _ hnext lv hlv
      intro p t hmem
      apply hrec p t
      simpa [List.append_assoc] using hmem
    | _ =>
      simp only [evalFroms, innerTablePositions] at hlv ⊢
      exact aggSimp_evalFroms_innerTablePositions db S rest (pos + 1) known _ hpreserve lv hlv
  | .leftJoin items on :: rest, pos, known, acc, hacc, lv, hlv => by
    simp only [evalFroms, innerTablePositions] at hlv ⊢
    have hcross : ∀ (its : List Item) (n : Nat) (a : List (Level α)),
        (∀ e ∈ a, e.length = n ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r) →
        ∀ e ∈ crossItems db S its a,
          e.length = n + its.length ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r := by
      intro its
      induction its with
      | nil =>
        intro n a ha e he
        simpa [crossItems] using ha e he
      | cons it its' ih =>
        intro n a ha e he
        simp only [crossItems] at he
        have hstep := ih (n + 1) _ (fun e' he' => by
          obtain ⟨e0, he0, hmap⟩ := List.mem_flatMap.mp he'
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
          have ⟨hlen0, hk0⟩ := ha e0 he0
          refine ⟨by simp [hlen0], fun p t hpt => ?_⟩
          obtain ⟨r0, hr0, hget⟩ := hk0 p t hpt
          have hlt : p < e0.length := by
            cases hlt' : Nat.decLt p e0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩) e he
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep.1, hstep.2⟩
    have hnext : ∀ lv' ∈ acc.flatMap (fun lv =>
        let ms := (crossItems db S items [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ items.map fun _ => nullRow] else ms),
        lv'.length = pos + items.length ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hbranch⟩ := List.mem_flatMap.mp hlv'
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      dsimp only at hbranch
      split at hbranch
      · simp only [List.mem_singleton] at hbranch
        subst hbranch
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        obtain ⟨r0, hr0, hget⟩ := hk p t hpt
        have hlt : p < lv0.length := by
          cases hlt' : Nat.decLt p lv0.length with
          | isTrue h => exact h
          | isFalse h =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
            cases hget
        exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
      · have hmem := (List.mem_filter.mp hbranch).1
        exact hcross items pos [lv0] (by intro e he; simp at he; subst he; exact ⟨hlen, hk⟩) lv' hmem
    exact aggSimp_evalFroms_innerTablePositions db S rest (pos + items.length) known _ hnext lv hlv

private theorem aggSimp_isInnerNotNullCol_evalCol {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (S : Stack α) {lv : Level α}
    {tbls : List (Nat × String)}
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    {p : Nat} {c : String}
    (hcol : isInnerNotNullCol m tbls p c = true) :
    (evalExpr db (S ++ [lv]) [] (.col S.length p c)).isSome = true := by
  simp only [isInnerNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
  obtain ⟨⟨p', tname⟩, hmem, rfl, hnotNull⟩ := hcol
  simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnotNull
  obtain ⟨tm, htm, rfl, cm, hcm, rfl, hnull⟩ := hnotNull
  obtain ⟨r, hr, hget⟩ := htbls p' tm.name hmem
  have hsome := hnn tm htm r hr cm hcm hnull
  simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hget]
  exact hsome

private theorem aggSimp_evalExpr_reduceAgg (m : Mapping) (db : Tables α)
    (hv : ValidDb m db) (hnn : NotNullDb m db)
    (S : Stack α) (cur : Level α) (grp : List (Level α))
    (tbls : List (Nat × String)) (singleTbl : Option String)
    (htbls : ∀ lv ∈ grp, ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (hsingle : ∀ tbl, singleTbl = some tbl →
      (∀ lv ∈ grp, ∃ r ∈ db tbl, lv = [r]) ∧
      ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
        grp.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk))
    (fn : AggFn) (e' : Expr) :
    evalExpr db (S ++ [cur]) grp (aggSimpReduceAgg m tbls singleTbl S.length fn e') =
      evalExpr db (S ++ [cur]) grp (.agg fn e') := by
  cases fn with
  | count =>
    simp only [aggSimpReduceAgg]
    split
    · rename_i hnnE
      simp only [evalExpr, aggCells]
      congr 2
      exact (aggSimp_filterMap_id_length grp _ fun lv _ => by
        simp only [List.dropLast_concat]
        exact evalExpr_isAlwaysNonNull db (S ++ [lv]) [] _ hnnE).symm
    · cases e' with
      | col l p c =>
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, hcol⟩ := hcond
          simp only [evalExpr, aggCells]
          congr 2
          exact (aggSimp_filterMap_id_length grp _ fun lv hlv => by
            simp only [List.dropLast_concat]
            exact aggSimp_isInnerNotNullCol_evalCol hnn S (htbls lv hlv) hcol).symm
        · rfl
      | _ => rfl
  | countDistinct =>
    simp only [aggSimpReduceAgg]
    cases hst : singleTbl with
    | none => rfl
    | some tbl =>
      cases e' with
      | col l p c =>
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨rfl, rfl⟩, hpk⟩ := hcond
          have ⟨hrows, hpair⟩ := hsingle tbl hst
          have hpair' := hpair c hpk
          have hpkMem : ∃ nm ∈ m.nodes, nm.table = tbl ∧ nm.key = [c] := by
            simp only [aggSimpIsNodeSinglePk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpk
            exact hpk
          obtain ⟨nm, hnm, rfl, hkey⟩ := hpkMem
          have hvalid := hv.1 nm hnm
          have hsome : ∀ lv ∈ grp,
              (lookupCol ((S ++ [cur]).dropLast ++ [lv]) S.length 0 c).isSome = true := by
            intro lv hlv
            obtain ⟨r, hr, rfl⟩ := hrows lv hlv
            simp only [List.dropLast_concat, lookupCol,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            exact hvalid.1 r hr c (by simp [hkey])
          have hpairEval : grp.Pairwise fun lv1 lv2 =>
              lookupCol ((S ++ [cur]).dropLast ++ [lv1]) S.length 0 c ≠
              lookupCol ((S ++ [cur]).dropLast ++ [lv2]) S.length 0 c := by
            refine hpair'.imp fun {lv1 lv2} hne => ?_
            simp only [List.dropLast_concat, lookupCol,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            cases h1 : lv1[0]? <;> cases h2 : lv2[0]? <;> simp_all
          simp only [evalExpr, aggCells]
          have hnd := aggSimp_nodup_filterMap_id_of_pairwise grp _ hpairEval
          rw [aggSimp_uniqueBy_id_of_nodup hnd, aggSimp_filterMap_id_length grp _ hsome]
        · rfl
      | _ => rfl
  | countStar | sum | avg | min | max | collect | collectDistinct | collectList => rfl

mutual
private theorem aggSimp_evalExpr_reduce (m : Mapping) (db : Tables α)
    (hv : ValidDb m db) (hnn : NotNullDb m db)
    (S : Stack α) (cur : Level α) (grp : List (Level α))
    (tbls : List (Nat × String)) (singleTbl : Option String)
    (htbls : ∀ lv ∈ grp, ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (hsingle : ∀ tbl, singleTbl = some tbl →
      (∀ lv ∈ grp, ∃ r ∈ db tbl, lv = [r]) ∧
      ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
        grp.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk)) :
    ∀ e : Expr,
      evalExpr db (S ++ [cur]) grp (aggSimpReduceExpr m tbls singleTbl S.length e) =
        evalExpr db (S ++ [cur]) grp e
  | .agg fn e => by
    rw [aggSimpReduceExpr, aggSimp_evalExpr_reduceAgg m db hv hnn S cur grp tbls singleTbl htbls hsingle]
    simp only [evalExpr]
    congr 1
    apply List.map_congr_left; intro lv _
    simp only [List.dropLast_concat]
    exact aggSimp_evalExpr_reduce m db hv hnn S lv [] tbls singleTbl
      (fun _ h => by cases h) (fun _ _ => ⟨(fun _ h => by cases h), fun _ _ => .nil⟩) e
  | .cmp op a b | .arith op a b | .strPred op a b => by
    simp only [aggSimpReduceExpr, evalExpr,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle a,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle b]
  | .and a b | .or a b => by
    simp only [aggSimpReduceExpr, evalExpr,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle a,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [aggSimpReduceExpr, evalExpr,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle a]
  | .caseWhen arms d => by
    simp only [aggSimpReduceExpr, evalExpr,
      aggSimp_evalArms_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle arms,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle d]
  | .fn name xs | .array xs => by
    simp only [aggSimpReduceExpr, evalExpr,
      aggSimp_evalValues_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle xs]
  | .col _ _ _ | .lit _ | .countStar | .exists _ | .sub _ => rfl

private theorem aggSimp_evalValues_reduce (m : Mapping) (db : Tables α)
    (hv : ValidDb m db) (hnn : NotNullDb m db)
    (S : Stack α) (cur : Level α) (grp : List (Level α))
    (tbls : List (Nat × String)) (singleTbl : Option String)
    (htbls : ∀ lv ∈ grp, ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (hsingle : ∀ tbl, singleTbl = some tbl →
      (∀ lv ∈ grp, ∃ r ∈ db tbl, lv = [r]) ∧
      ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
        grp.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk)) :
    ∀ xs : List Expr,
      evalValues db (S ++ [cur]) grp (aggSimpReduceExprs m tbls singleTbl S.length xs) =
        evalValues db (S ++ [cur]) grp xs
  | [] => rfl
  | e :: es => by
    simp only [aggSimpReduceExprs, evalValues,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle e,
      aggSimp_evalValues_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle es]

private theorem aggSimp_evalArms_reduce (m : Mapping) (db : Tables α)
    (hv : ValidDb m db) (hnn : NotNullDb m db)
    (S : Stack α) (cur : Level α) (grp : List (Level α))
    (tbls : List (Nat × String)) (singleTbl : Option String)
    (htbls : ∀ lv ∈ grp, ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (hsingle : ∀ tbl, singleTbl = some tbl →
      (∀ lv ∈ grp, ∃ r ∈ db tbl, lv = [r]) ∧
      ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
        grp.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk)) :
    ∀ arms : List (Expr × Expr),
      evalArms db (S ++ [cur]) grp (aggSimpReduceArms m tbls singleTbl S.length arms) =
        evalArms db (S ++ [cur]) grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [aggSimpReduceArms, evalArms,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle c,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle v,
      aggSimp_evalArms_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle rest]
end

private theorem aggSimp_evalItems_reduce (m : Mapping) (db : Tables α)
    (hv : ValidDb m db) (hnn : NotNullDb m db)
    (S : Stack α) (cur : Level α) (grp : List (Level α))
    (tbls : List (Nat × String)) (singleTbl : Option String)
    (htbls : ∀ lv ∈ grp, ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (hsingle : ∀ tbl, singleTbl = some tbl →
      (∀ lv ∈ grp, ∃ r ∈ db tbl, lv = [r]) ∧
      ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
        grp.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk)) :
    ∀ items : List (Expr × String),
      evalItems db (S ++ [cur]) grp (items.map fun (e, n) => (aggSimpReduceExpr m tbls singleTbl S.length e, n)) =
        evalItems db (S ++ [cur]) grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      aggSimp_evalExpr_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle e,
      aggSimp_evalItems_reduce m db hv hnn S cur grp tbls singleTbl htbls hsingle rest]

private theorem aggSimp_singleTbl_kept (m : Mapping) (db : Tables α) (hv : ValidDb m db)
    (S : Stack α) (froms : List From) (filter : List Expr)
    (tbl : String) (hst : aggSimpSingleBaseTable froms = some tbl) :
    let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
    (∀ lv ∈ kept, ∃ r ∈ db tbl, lv = [r]) ∧
    ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
      kept.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk) := by
  have hfroms : froms = [.item (.table tbl)] := by
    cases froms with
    | nil => cases hst
    | cons f rest =>
      cases f with
      | leftJoin _ _ => cases hst
      | item it =>
        cases it with
        | table t =>
          cases rest with
          | nil => simp [aggSimpSingleBaseTable] at hst; subst hst; rfl
          | cons _ _ => cases hst
        | _ => cases hst
  subst hfroms
  have heval : evalFroms db S [.item (.table tbl)] [[]] = (db tbl).map fun r => [r] := by
    simp [evalFroms, evalItem]
  dsimp only
  rw [heval]
  refine ⟨?_, ?_⟩
  · intro lv hlv
    have hm := (List.mem_filter.mp hlv).1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact ⟨r, hr, rfl⟩
  · intro pk hpk
    simp only [aggSimpIsNodeSinglePk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpk
    obtain ⟨nm, hnm, rfl, hkey⟩ := hpk
    have hpw := (hv.1 nm hnm).2
    have hmapPw : ((db nm.table).map fun r => [r]).Pairwise
        (fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk)) := by
      rw [List.pairwise_map]
      refine hpw.imp fun {r s} hne => ?_
      simp only [List.getElem?_cons_zero]
      intro heq
      dsimp only [Option.bind] at heq
      apply hne
      simp [hkey, heq]
    exact hmapPw.filter _

private theorem aggReduceFunctionsSelect_sound (m : Mapping) (db : Tables α)
    (hv : ValidDb m db) (hnn : NotNullDb m db) (S : Stack α) (q : Select) :
    evalSelect db S (aggReduceFunctionsSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [aggReduceFunctionsSelect]
    unfold evalSelect
    dsimp only
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
    have htblsAll : ∀ lv ∈ kept, ∀ p t, (p, t) ∈ innerTablePositions froms 0 →
        ∃ r ∈ db t, lv[p]? = some r := by
      intro lv hlv p t hmem
      have hfrom := (List.mem_filter.mp hlv).1
      exact aggSimp_evalFroms_innerTablePositions db S froms 0 [] [[]]
        (by intro lv0 h0; simp at h0; subst h0; exact ⟨rfl, fun _ _ h => by cases h⟩)
        lv hfrom p t hmem
    have hsingleAll : ∀ tbl, aggSimpSingleBaseTable froms = some tbl →
        (∀ lv ∈ kept, ∃ r ∈ db tbl, lv = [r]) ∧
        ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
          kept.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk) :=
      fun tbl hst => aggSimp_singleTbl_kept m db hv S froms filter tbl hst
    apply List.map_congr_left
    intro pr hpr
    have hsub : ∀ lv ∈ pr.2, lv ∈ kept := by
      cases grp with
      | none =>
        simp only [List.mem_map] at hpr
        obtain ⟨lv0, hlv0, rfl⟩ := hpr
        intro lv hlv; simp at hlv; subst hlv; exact hlv0
      | some ks =>
        cases ks with
        | nil =>
          simp only [List.mem_singleton] at hpr
          subst hpr; intro lv hlv; exact hlv
        | cons k ks' =>
          simp only [List.mem_map] at hpr
          obtain ⟨g, hg, rfl⟩ := hpr
          exact fun lv hlv => groupBy_mem_subset _ kept g hg lv hlv
    have hpwGroup : ∀ tbl, aggSimpSingleBaseTable froms = some tbl →
        ∀ pk, aggSimpIsNodeSinglePk m tbl pk = true →
          pr.2.Pairwise fun lv1 lv2 => lv1[0]?.bind (· pk) ≠ lv2[0]?.bind (· pk) := by
      intro tbl hst pk hpk
      have hpwKept := (hsingleAll tbl hst).2 pk hpk
      cases grp with
      | none =>
        simp only [List.mem_map] at hpr
        obtain ⟨_, _, rfl⟩ := hpr
        exact List.pairwise_singleton _ _
      | some ks =>
        cases ks with
        | nil =>
          simp only [List.mem_singleton] at hpr
          subst hpr; exact hpwKept
        | cons k ks' =>
          simp only [List.mem_map] at hpr
          obtain ⟨g, hg, rfl⟩ := hpr
          exact aggSimp_pairwise_groupBy _ kept hpwKept g hg
    exact aggSimp_evalItems_reduce m db hv hnn S pr.1 pr.2
      (innerTablePositions froms 0) (aggSimpSingleBaseTable froms)
      (fun lv hlv => htblsAll lv (hsub lv hlv))
      (fun tbl hst => ⟨fun lv hlv => (hsingleAll tbl hst).1 lv (hsub lv hlv), hpwGroup tbl hst⟩)
      items

/-- **`aggReduceFunctions_sound`**: aggregate function reduction preserves `evalQuery db`
under `ValidDb m db` and `NotNullDb m db`. -/
theorem aggReduceFunctions_sound (m : Mapping) (db : Tables α)
    (hv : ValidDb m db) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (aggReduceFunctions m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggReduceFunctionsSelect_sound m db hv hnn) [] q

end ReduceSound

/-! ## Pass 2: Scalar Aggregate Merge (`agg.scalar-aggregate-merge`) -/

/-- Conservative syntactic equality on `List (String × Expr)`. -/
private def aggSimpNamedExprsSynEq : List (String × Expr) → List (String × Expr) → Bool
  | [], [] => true
  | (n1, e1) :: r1, (n2, e2) :: r2 => n1 == n2 && exprSynEq e1 e2 && aggSimpNamedExprsSynEq r1 r2
  | _, _ => false

/-- Conservative syntactic equality on `List (List Expr)`. -/
private def aggSimpExprListsSynEq : List (List Expr) → List (List Expr) → Bool
  | [], [] => true
  | x :: xs, y :: ys => exprsSynEq x y && aggSimpExprListsSynEq xs ys
  | _, _ => false

/-- Conservative syntactic equality on `List (Nat × Expr)`. -/
private def aggSimpKeyFiltersSynEq : List (Nat × Expr) → List (Nat × Expr) → Bool
  | [], [] => true
  | (i1, e1) :: r1, (i2, e2) :: r2 => i1 == i2 && exprSynEq e1 e2 && aggSimpKeyFiltersSynEq r1 r2
  | _, _ => false

/-- Conservative syntactic equality on `Item` (returns `false` for nested `Select` items). -/
def aggSimpItemSynEq : Item → Item → Bool
  | .table a, .table b => a == b
  | .unnest a, .unnest b => exprSynEq a b
  | .windowAgg t1 p1 w1 a1, .windowAgg t2 p2 w2 a2 =>
    t1 == t2 && p1 == p2 && w1 == w2 && a1 == a2
  | .reach et1 n1 f1 tt1 tk1 sk1, .reach et2 n2 f2 tt2 tk2 sk2 =>
    et1 == et2 && n1 == n2 && f1 == f2 && tt1 == tt2 && tk1 == tk2 && exprsSynEq sk1 sk2
  | .minDepthReach et1 n1 f1 tt1 tk1 sk1, .minDepthReach et2 n2 f2 tt2 tk2 sk2 =>
    et1 == et2 && n1 == n2 && f1 == f2 && tt1 == tt2 && tk1 == tk2 && exprsSynEq sk1 sk2
  | .recTrail et1 n1 f1 eid1 tt1 tk1 tc1 md1 sk1 sc1 pr1 kf1,
    .recTrail et2 n2 f2 eid2 tt2 tk2 tc2 md2 sk2 sc2 pr2 kf2 =>
    et1 == et2 && n1 == n2 && f1 == f2 && eid1 == eid2 && tt1 == tt2 && tk1 == tk2 &&
    tc1 == tc2 && md1 == md2 && exprsSynEq sk1 sk2 && aggSimpNamedExprsSynEq sc1 sc2 &&
    aggSimpExprListsSynEq pr1 pr2 && aggSimpKeyFiltersSynEq kf1 kf2
  | _, _ => false

/-- Conservative syntactic equality on `List Item`. -/
def aggSimpItemListSynEq : List Item → List Item → Bool
  | [], [] => true
  | i1 :: r1, i2 :: r2 => aggSimpItemSynEq i1 i2 && aggSimpItemListSynEq r1 r2
  | _, _ => false

/-- Conservative syntactic equality on `List From`. -/
def aggSimpFromsSynEq : List From → List From → Bool
  | [], [] => true
  | .item i1 :: r1, .item i2 :: r2 => aggSimpItemSynEq i1 i2 && aggSimpFromsSynEq r1 r2
  | .leftJoin is1 on1 :: r1, .leftJoin is2 on2 :: r2 =>
    aggSimpItemListSynEq is1 is2 && exprSynEq on1 on2 && aggSimpFromsSynEq r1 r2
  | _, _ => false

private theorem aggSimpNamedExprsSynEq_eq :
    ∀ xs ys, aggSimpNamedExprsSynEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (n1, e1) :: r1, (n2, e2) :: r2, h => by
    simp only [aggSimpNamedExprsSynEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, exprSynEq_eq e1 e2 h.1.2, aggSimpNamedExprsSynEq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem aggSimpExprListsSynEq_eq :
    ∀ xs ys, aggSimpExprListsSynEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [aggSimpExprListsSynEq, Bool.and_eq_true] at h
    rw [exprsSynEq_eq x y h.1, aggSimpExprListsSynEq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem aggSimpKeyFiltersSynEq_eq :
    ∀ xs ys, aggSimpKeyFiltersSynEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (i1, e1) :: r1, (i2, e2) :: r2, h => by
    simp only [aggSimpKeyFiltersSynEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, exprSynEq_eq e1 e2 h.1.2, aggSimpKeyFiltersSynEq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem aggSimpItemSynEq_eq (a b : Item) (h : aggSimpItemSynEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [aggSimpItemSynEq] at h <;> try cases h
  · simp only [beq_iff_eq] at h; rw [h]
  · rw [exprSynEq_eq _ _ h]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩, hsc⟩, hpr⟩, hkf⟩ := h
    rw [exprsSynEq_eq _ _ hsk, aggSimpNamedExprsSynEq_eq _ _ hsc,
      aggSimpExprListsSynEq_eq _ _ hpr, aggSimpKeyFiltersSynEq_eq _ _ hkf]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩ := h
    rw [exprsSynEq_eq _ _ hsk]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩ := h
    rw [exprsSynEq_eq _ _ hsk]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rfl

private theorem aggSimpItemListSynEq_eq :
    ∀ xs ys, aggSimpItemListSynEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [aggSimpItemListSynEq, Bool.and_eq_true] at h
    rw [aggSimpItemSynEq_eq x y h.1, aggSimpItemListSynEq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem aggSimpFromsSynEq_eq :
    ∀ xs ys, aggSimpFromsSynEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | .item i1 :: r1, .item i2 :: r2, h => by
    simp only [aggSimpFromsSynEq, Bool.and_eq_true] at h
    rw [aggSimpItemSynEq_eq i1 i2 h.1, aggSimpFromsSynEq_eq r1 r2 h.2]
  | .leftJoin is1 on1 :: r1, .leftJoin is2 on2 :: r2, h => by
    simp only [aggSimpFromsSynEq, Bool.and_eq_true] at h
    rw [aggSimpItemListSynEq_eq is1 is2 h.1.1, exprSynEq_eq on1 on2 h.1.2,
      aggSimpFromsSynEq_eq r1 r2 h.2]
  | [], _ :: _, h => by cases h
  | .item _ :: _, [], h | .leftJoin _ _ :: _, [], h
  | .item _ :: _, .leftJoin _ _ :: _, h | .leftJoin _ _ :: _, .item _ :: _, h => by cases h

mutual
/-- Pure constant expressions (no columns, aggregates, or subqueries): evaluate identically
on every stack and group. -/
def aggSimpIsConstExpr : Expr → Bool
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    aggSimpIsConstExpr a && aggSimpIsConstExpr b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => aggSimpIsConstExpr a
  | .caseWhen arms d => aggSimpIsConstArms arms && aggSimpIsConstExpr d
  | .fn _ xs | .array xs => aggSimpIsConstExprs xs
  | .col .. | .countStar | .agg .. | .exists _ | .sub _ => false

def aggSimpIsConstExprs : List Expr → Bool
  | [] => true
  | e :: es => aggSimpIsConstExpr e && aggSimpIsConstExprs es

def aggSimpIsConstArms : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => aggSimpIsConstExpr c && aggSimpIsConstExpr v && aggSimpIsConstArms rest
end

/-- Shift down column references strictly above level `lvl` by 1. -/
def aggSimpShiftDown (lvl : Nat) (l p : Nat) (c : String) : Expr :=
  .col (if l > lvl then l - 1 else l) p c

/-- Extract `(aggExpr, sFroms, sFilter)` from a 1-row scalar-aggregate subquery. -/
def aggSimpAsScalarAgg : Expr → Option (Expr × List From × List Expr)
  | .sub (.mk false [(agg, _)] sFroms sFilter (some []) [] 0 none) =>
    some (agg, sFroms, sFilter)
  | _ => none

/-- Find the first `(sFroms, sFilter)` among scalar-aggregate items. -/
private def aggSimpFirstScalarScan : List (Expr × String) → Option (List From × List Expr)
  | [] => none
  | (e, _) :: rest =>
    match aggSimpAsScalarAgg e with
    | some (_, sFroms, sFilter) => some (sFroms, sFilter)
    | none => aggSimpFirstScalarScan rest

/-- Count how many items are scalar-aggregate subqueries matching `(sFroms, sFilter)`. -/
private def aggSimpCountMatching (lvl : Nat) (sFroms : List From) (sFilter : List Expr) :
    List (Expr × String) → Nat
  | [] => 0
  | (e, _) :: rest =>
    let restCount := aggSimpCountMatching lvl sFroms sFilter rest
    match aggSimpAsScalarAgg e with
    | some (agg, f, p) =>
      if aggSimpFromsSynEq sFroms f && exprsSynEq sFilter p &&
          agg.allCols none (fun l _ _ => l != lvl) 0 then
        restCount + 1
      else restCount
    | none => restCount

/-- Check that every item is either a matching scalar-aggregate subquery or a constant expression. -/
private def aggSimpAllMergeable (lvl : Nat) (sFroms : List From) (sFilter : List Expr) :
    List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest =>
    let ok :=
      match aggSimpAsScalarAgg e with
      | some (agg, f, p) =>
        aggSimpFromsSynEq sFroms f && exprsSynEq sFilter p &&
          agg.allCols none (fun l _ _ => l != lvl) 0
      | none => aggSimpIsConstExpr e
    ok && aggSimpAllMergeable lvl sFroms sFilter rest

/-- Rewrite each item for the merged single-scan `GROUP BY ()` query. -/
private def aggSimpMergeItems (lvl : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, nm) :: rest =>
    let e' := match aggSimpAsScalarAgg e with
      | some (agg, _, _) => agg.mapCols none (aggSimpShiftDown lvl) 0
      | none => e
    (e', nm) :: aggSimpMergeItems lvl rest

private theorem aggSimpMergeItems_names (lvl : Nat) :
    ∀ items : List (Expr × String), (aggSimpMergeItems lvl items).map Prod.snd = items.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [aggSimpMergeItems, aggSimpMergeItems_names lvl rest]

/-- Apply scalar-aggregate merging to one `Select` at level `lvl`. -/
def aggScalarMergeSelect (lvl : Nat) : Select → Select
  | q@(.mk d items [] [] none ord off lim) =>
    match aggSimpFirstScalarScan items with
    | none => q
    | some (sFroms, sFilter) =>
      if fromsAllCols none (fun l _ _ => l != lvl) 0 sFroms &&
          exprsAllCols none (fun l _ _ => l != lvl) 0 sFilter &&
          aggSimpAllMergeable lvl sFroms sFilter items &&
          aggSimpCountMatching lvl sFroms sFilter items ≥ 2 then
        let sFroms' := fromsMapCols none (aggSimpShiftDown lvl) 0 sFroms
        let sFilter' := exprsMapCols none (aggSimpShiftDown lvl) 0 sFilter
        .mk d (aggSimpMergeItems lvl items) sFroms' sFilter' (some []) ord off lim
      else q
  | q => q

/-- **`aggScalarMerge`** (`agg.scalar-aggregate-merge`): bottom-up merging of identical-scan
scalar aggregate subqueries. -/
def aggScalarMerge (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggScalarMergeSelect 0

private theorem aggScalarMergeSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (aggScalarMergeSelect lvl q).outputNames = q.outputNames
  | .mk d items [] [] none ord off lim => by
    simp only [aggScalarMergeSelect]
    cases aggSimpFirstScalarScan items with
    | none => rfl
    | some fp =>
      dsimp only
      split
      · simp [Select.outputNames, aggSimpMergeItems_names]
      · rfl
  | .mk _ _ (_ :: _) _ _ _ _ _ | .mk _ _ [] (_ :: _) _ _ _ _
  | .mk _ _ [] [] (some _) _ _ _ | .unionAll .. => rfl

theorem aggScalarMerge_outputNames (q : Query) :
    (aggScalarMerge q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggScalarMergeSelect_outputNames 0 q

section ScalarMergeSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem aggSimp_evalExpr_const (db : Tables α) (S1 S2 : Stack α)
    (grp1 grp2 : List (Level α)) :
    ∀ e : Expr, aggSimpIsConstExpr e = true →
      evalExpr db S1 grp1 e = evalExpr db S2 grp2 e
  | .lit _, _ => rfl
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [aggSimpIsConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, aggSimp_evalExpr_const db S1 S2 grp1 grp2 a h.1,
      aggSimp_evalExpr_const db S1 S2 grp1 grp2 b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [aggSimpIsConstExpr] at h
    simp only [evalExpr, aggSimp_evalExpr_const db S1 S2 grp1 grp2 a h]
  | .caseWhen arms d, h => by
    simp only [aggSimpIsConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, aggSimp_evalArms_const db S1 S2 grp1 grp2 arms h.1,
      aggSimp_evalExpr_const db S1 S2 grp1 grp2 d h.2]
  | .fn _ xs, h | .array xs, h => by
    simp only [aggSimpIsConstExpr] at h
    simp only [evalExpr, aggSimp_evalValues_const db S1 S2 grp1 grp2 xs h]
  | .col .., h | .countStar, h | .agg .., h | .exists _, h | .sub _, h => by cases h

private theorem aggSimp_evalValues_const (db : Tables α) (S1 S2 : Stack α)
    (grp1 grp2 : List (Level α)) :
    ∀ xs : List Expr, aggSimpIsConstExprs xs = true →
      evalValues db S1 grp1 xs = evalValues db S2 grp2 xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [aggSimpIsConstExprs, Bool.and_eq_true] at h
    simp only [evalValues, aggSimp_evalExpr_const db S1 S2 grp1 grp2 e h.1,
      aggSimp_evalValues_const db S1 S2 grp1 grp2 es h.2]

private theorem aggSimp_evalArms_const (db : Tables α) (S1 S2 : Stack α)
    (grp1 grp2 : List (Level α)) :
    ∀ arms : List (Expr × Expr), aggSimpIsConstArms arms = true →
      evalArms db S1 grp1 arms = evalArms db S2 grp2 arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [aggSimpIsConstArms, Bool.and_eq_true] at h
    simp only [evalArms, aggSimp_evalExpr_const db S1 S2 grp1 grp2 c h.1.1,
      aggSimp_evalExpr_const db S1 S2 grp1 grp2 v h.1.2,
      aggSimp_evalArms_const db S1 S2 grp1 grp2 rest h.2]
end

private theorem aggSimp_shiftDown_spec (db : Tables α) (S : Stack α) :
    MapColsSpec db none (fun l _ _ => l != S.length) (aggSimpShiftDown S.length)
      (fun _ S1 S2 => ∃ extra : Stack α, S1 = S ++ [[]] ++ extra ∧ S2 = S ++ extra) where
  push _ _ _ lv hR _ := by
    obtain ⟨extra, rfl, rfl⟩ := hR
    exact ⟨extra ++ [lv], by simp [List.append_assoc], by simp [List.append_assoc]⟩
  onStop _ _ _ _ hst := by cases hst
  onCol _ _ _ _ _ l pos c hR _ hp := by
    obtain ⟨extra, rfl, rfl⟩ := hR
    simp only [bne_iff_ne, ne_eq] at hp
    simp only [aggSimpShiftDown, evalExpr, lookupCol]
    by_cases hgt : l > S.length
    · rw [if_pos hgt]
      have hge1 : S.length ≤ l - 1 := by omega
      have hge2 : S.length ≤ l := by omega
      rw [List.getElem?_append_right hge1, List.append_assoc, List.getElem?_append_right hge2]
      have hsub : l - S.length = (l - 1 - S.length) + 1 := by omega
      rw [hsub]
      rfl
    · rw [if_neg hgt]
      have hlt : l < S.length := by omega
      rw [List.getElem?_append_left hlt, List.append_assoc, List.getElem?_append_left hlt]

private theorem aggSimp_evalItems_merge (db : Tables α) (S : Stack α)
    (sFroms : List From) (sFilter : List Expr)
    (hfroms : fromsAllCols none (fun l _ _ => l != S.length) 0 sFroms = true)
    (hfilter : exprsAllCols none (fun l _ _ => l != S.length) 0 sFilter = true) :
    let sFroms' := fromsMapCols none (aggSimpShiftDown S.length) 0 sFroms
    let sFilter' := exprsMapCols none (aggSimpShiftDown S.length) 0 sFilter
    let kept' := (evalFroms db S sFroms' [[]]).filter fun lv => holdsAll db (S ++ [lv]) sFilter'
    ∀ items : List (Expr × String),
      aggSimpAllMergeable S.length sFroms sFilter items = true →
      evalItems db (S ++ [kept'.headD []]) kept' (aggSimpMergeItems S.length items) =
        evalItems db (S ++ [[]]) [[]] items := by
  intro sFroms' sFilter' kept' items
  have hspec := aggSimp_shiftDown_spec db S
  have hkeptEq : kept' = (evalFroms db (S ++ [[]]) sFroms [[]]).filter
      (fun lv => holdsAll db (S ++ [[]] ++ [lv]) sFilter) := by
    have hf := evalFroms_mapCols hspec (d := 0) (S1 := S ++ [[]]) (S2 := S)
      ⟨[], by simp, by simp⟩ (by simp) sFroms [[]] hfroms
    change (evalFroms db S sFroms' [[]]).filter _ = _
    rw [hf]
    apply List.filter_congr
    intro lv _
    rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
    exact congrArg (List.all · isTrue)
      (evalValues_mapCols hspec (d := 0) (S1 := S ++ [[]] ++ [lv]) (S2 := S ++ [lv])
        ⟨[lv], rfl, rfl⟩ .nil sFilter hfilter)
  induction items with
  | nil => intro _; rfl
  | cons hd rest ih =>
    rcases hd with ⟨e, nm⟩
    intro hall
    simp only [aggSimpAllMergeable, Bool.and_eq_true] at hall
    simp only [aggSimpMergeItems, evalItems]
    congr 1
    · congr 1
      cases he : aggSimpAsScalarAgg e with
      | none =>
        rw [he] at hall
        exact aggSimp_evalExpr_const db (S ++ [kept'.headD []]) (S ++ [[]]) kept' [[]] e hall.1
      | some triple =>
        rcases triple with ⟨agg, f, p⟩
        rw [he] at hall
        simp only [Bool.and_eq_true] at hall
        have hfeq := aggSimpFromsSynEq_eq sFroms f hall.1.1.1
        have hpeq := exprsSynEq_eq sFilter p hall.1.1.2
        have haggCols := hall.1.2
        have heForm : ∃ nm0, e = .sub (.mk false [(agg, nm0)] f p (some []) [] 0 none) := by
          cases e with
          | sub q =>
            cases q with
            | mk d0 items0 froms0 filter0 grp0 ord0 off0 lim0 =>
              cases d0 <;> try cases he
              cases items0 with
              | nil => cases he
              | cons it0 rest0 =>
                cases rest0 with
                | cons _ _ => cases he
                | nil =>
                  cases grp0 with
                  | none => cases he
                  | some ks0 =>
                    cases ks0 with
                    | cons _ _ => cases he
                    | nil =>
                      cases ord0 with
                      | cons _ _ => cases he
                      | nil =>
                        cases off0 with
                        | succ _ => cases he
                        | zero =>
                          cases lim0 with
                          | some _ => cases he
                          | none =>
                            simp only [aggSimpAsScalarAgg, Option.some.injEq, Prod.mk.injEq] at he
                            obtain ⟨rfl, rfl, rfl⟩ := he
                            exact ⟨it0.2, rfl⟩
            | unionAll _ _ _ => cases he
          | _ => cases he
        obtain ⟨nm0, rfl⟩ := heForm
        subst hfeq; subst hpeq
        simp only [evalExpr, evalSelect, evalItems, orderRows_nil, window, List.drop_zero,
          List.map_cons, List.map_nil, List.head?_cons, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
        rw [← hkeptEq]
        have hgrpR : Forall2 (fun l1 l2 => ∃ extra,
            (S ++ [[]] ++ [kept'.headD []]).dropLast ++ [l1] = S ++ [[]] ++ extra ∧
            (S ++ [kept'.headD []]).dropLast ++ [l2] = S ++ extra) kept' kept' :=
          Forall2.refl_of_mem kept' fun lv _ =>
            ⟨[lv], by simp [List.dropLast_concat], by simp [List.dropLast_concat]⟩
        exact evalExpr_mapCols hspec (d := 0) ⟨[kept'.headD []], rfl, rfl⟩ hgrpR agg haggCols
    · exact ih hall.2

private theorem aggScalarMergeSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (aggScalarMergeSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases froms with
    | cons _ _ => rfl
    | nil =>
      cases filter with
      | cons _ _ => rfl
      | nil =>
        cases grp with
        | some _ => rfl
        | none =>
          simp only [aggScalarMergeSelect]
          cases hfirst : aggSimpFirstScalarScan items with
          | none => rfl
          | some fp =>
            rcases fp with ⟨sFroms, sFilter⟩
            dsimp only
            split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              have hfroms := hcond.1.1.1
              have hfilter := hcond.1.1.2
              have hall := hcond.1.2
              unfold evalSelect
              dsimp only [evalFroms, holdsAll, List.filter_cons, List.filter_nil, ↓reduceIte,
                List.map_cons, List.map_nil]
              apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
              congr 1
              exact aggSimp_evalItems_merge db S sFroms sFilter hfroms hfilter items hall
            · rfl

/-- **`aggScalarMerge_sound`**: merging identical-scan scalar aggregate subqueries preserves
`evalQuery db` unconditionally. -/
theorem aggScalarMerge_sound (db : Tables α) (q : Query) :
    evalQuery db (aggScalarMerge q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggScalarMergeSelect_sound db) [] q

end ScalarMergeSound

/-! ## Pass 3: Stacked Aggregate Merge (`agg.merge-stacked`) -/

/-- Algebraic decomposition laws required for merging stacked aggregates
(`SUM(COUNT(*)) → COUNT(*)`, `MIN(MIN(x)) → MIN(x)`, `MAX(MAX(x)) → MAX(x)`). -/
structure AggDecompLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  sum_count_nat : ∀ ns : List Nat,
    aggCells (α := α) .sum (ns.map fun n => some (Scalar.ofNat (α := α) n)) =
      some (Scalar.ofNat (α := α) ns.sum)
  min_flatten : ∀ gss : List (List (Option α)),
    aggCells .min (gss.map (aggCells .min)) = aggCells .min gss.flatten
  min_perm : ∀ {xs ys : List (Option α)}, xs.Perm ys → aggCells .min xs = aggCells .min ys
  max_flatten : ∀ gss : List (List (Option α)),
    aggCells .max (gss.map (aggCells .max)) = aggCells .max gss.flatten
  max_perm : ∀ {xs ys : List (Option α)}, xs.Perm ys → aggCells .max xs = aggCells .max ys

private def aggSimpNodupStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && aggSimpNodupStr xs

private theorem aggSimpNodupStr_nodup : ∀ {xs : List String}, aggSimpNodupStr xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [aggSimpNodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, aggSimpNodupStr_nodup h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hx
    rw [hc] at h
    cases h.1

/-- Apply stacked-aggregate merging to one `Select` at level `lvl`. -/
def aggMergeStackedSelect (lvl : Nat) : Select → Select
  | q@(.mk d [(.agg outerFn (.col l 0 cAlias), outName)]
      [.item (.derived (.mk false innerItems iFroms iFilter (some (_ :: _)) [] 0 none))]
      [] (some []) ord off lim) =>
    if l == lvl && aggSimpNodupStr (innerItems.map Prod.snd) then
      match innerItems.find? (fun p => p.2 == cAlias) with
      | some (innerExpr, _) =>
        match outerFn, innerExpr with
        | .sum, .countStar =>
          .mk d [(.countStar, outName)] iFroms iFilter (some []) ord off lim
        | .min, .agg .min x =>
          .mk d [(.agg .min x, outName)] iFroms iFilter (some []) ord off lim
        | .max, .agg .max x =>
          .mk d [(.agg .max x, outName)] iFroms iFilter (some []) ord off lim
        | _, _ => q
      | none => q
    else q
  | q => q

/-- **`aggMergeStacked`** (`agg.merge-stacked`): bottom-up collapsing of stacked single-group
aggregates over grouped derived tables. -/
def aggMergeStacked (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggMergeStackedSelect 0

private theorem aggMergeStackedSelect_outputNames (lvl : Nat) (q : Select) :
    (aggMergeStackedSelect lvl q).outputNames = q.outputNames := by
  unfold aggMergeStackedSelect
  split
  · rename_i d outerFn l cAlias outName innerItems iFroms iFilter k ks ord off lim
    split
    · cases innerItems.find? (fun p => p.2 == cAlias) with
      | none => rfl
      | some p =>
        rcases p with ⟨innerExpr, _⟩
        cases outerFn <;> cases innerExpr <;> try rfl
        · rename_i fn _; cases fn <;> rfl
        · rename_i fn _; cases fn <;> rfl
    · rfl
  · rfl

theorem aggMergeStacked_outputNames (q : Query) :
    (aggMergeStacked q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggMergeStackedSelect_outputNames 0 q

section MergeStackedSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem aggSimp_filter_append_perm {β : Type} (p : β → Bool) (xs : List β) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => exact .refl []
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle (l₁ := xs.filter p) (a := x) (l₂ := xs.filter fun y => !p y)).trans (ih.cons x)

private theorem aggSimp_groupBy_flatten_perm {β κ : Type} [DecidableEq κ]
    (key : β → κ) (xs : List β) :
    (groupBy key xs).flatten.Perm xs := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → (groupBy key xs).flatten.Perm xs := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy, List.flatten_cons, List.cons_append]
        have hrec := ih (rest.filter fun y => !decide (key y = key x))
          (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
        exact ((hrec.append_left _).trans (aggSimp_filter_append_perm _ rest)).cons x
  exact aux xs.length xs (Nat.le_refl _)

private theorem aggSimp_flatten_length {β : Type} :
    ∀ gss : List (List β), gss.flatten.length = (gss.map List.length).sum
  | [] => rfl
  | g :: gs => by simp [List.flatten_cons, aggSimp_flatten_length gs]

private theorem aggSimp_flatten_map {β γ : Type} (f : β → γ) :
    ∀ gss : List (List β), (gss.map (List.map f)).flatten = gss.flatten.map f
  | [] => rfl
  | g :: gs => by simp only [List.map_cons, List.flatten_cons, List.map_append, aggSimp_flatten_map f gs]

private theorem aggMergeStackedSelect_sound (hl : AggDecompLaws α) (db : Tables α)
    (S : Stack α) (q : Select) :
    evalSelect db S (aggMergeStackedSelect S.length q) = evalSelect db S q := by
  unfold aggMergeStackedSelect
  split
  · rename_i d outerFn l cAlias outName innerItems iFroms iFilter k ks ord off lim
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hndBool⟩ := hcond
      have hnd : (innerItems.map Prod.snd).Nodup := aggSimpNodupStr_nodup hndBool
      cases hfind : innerItems.find? (fun p => p.2 == cAlias) with
      | none => rfl
      | some p =>
        rcases p with ⟨innerExpr, aliasName⟩
        have hmem : (innerExpr, aliasName) ∈ innerItems := List.mem_of_find?_eq_some hfind
        have halias : cAlias = aliasName := by
          have := List.find?_some hfind
          exact (beq_iff_eq.mp this).symm
        rcases halias with rfl
        let kept := (evalFroms db S iFroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) iFilter
        let gs := groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks)) kept
        have hinnerEval : evalSelect db S (.mk false innerItems iFroms iFilter (some (k :: ks)) [] 0 none) =
            gs.map fun g => evalItems db (S ++ [g.headD []]) g innerItems := by
          unfold evalSelect
          simp only [orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
            List.map_map, Function.comp_def]
          rfl
        have houterEval :
            evalSelect db S (.mk d [(.agg outerFn (.col S.length 0 cAlias), outName)]
              [.item (.derived (.mk false innerItems iFroms iFilter (some (k :: ks)) [] 0 none))]
              [] (some []) ord off lim) =
            window off lim (orderRows ord (if d then uniqueBy id
              [[(outName, aggCells outerFn (gs.map fun g => evalExpr db (S ++ [g.headD []]) g innerExpr))]]
            else
              [[(outName, aggCells outerFn (gs.map fun g => evalExpr db (S ++ [g.headD []]) g innerExpr))]])) := by
          unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
          simp only [evalFroms, evalItem, hinnerEval, holdsAll, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.nil_append, List.map_map, Function.comp_def,
            List.filter_eq_self.mpr (fun _ _ => rfl), List.map_cons, List.map_nil,
            evalItems, evalExpr, List.dropLast_concat]
          congr 4
          apply List.map_congr_left
          intro g _
          simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero]
          have hndRow : ((evalItems db (S ++ [g.headD []]) g innerItems).map Prod.fst).Nodup := by
            rw [evalItems_map_fst]; exact hnd
          have hmemRow : (cAlias, evalExpr db (S ++ [g.headD []]) g innerExpr) ∈
              evalItems db (S ++ [g.headD []]) g innerItems := by
            rw [evalItems_eq]
            exact List.mem_map.mpr ⟨(innerExpr, cAlias), hmem, rfl⟩
          exact lookupCell_nodup_mem hndRow hmemRow
        have hperm : gs.flatten.Perm kept := aggSimp_groupBy_flatten_perm _ kept
        cases outerFn <;> cases innerExpr <;> try rfl
        · -- SUM(COUNT(*)) -> COUNT(*)
          rw [houterEval]
          unfold evalSelect
          simp only [evalItems, evalExpr, List.map_cons, List.map_nil]
          have hsum : aggCells (α := α) .sum (gs.map fun g => some (Scalar.ofNat (α := α) g.length)) =
              some (Scalar.ofNat (α := α) kept.length) := by
            have h1 := hl.sum_count_nat (gs.map List.length)
            rw [List.map_map] at h1
            simp only [Function.comp_def] at h1
            rw [h1, ← aggSimp_flatten_length gs, hperm.length_eq]
          rw [hsum]
        · -- MIN(MIN(x)) -> MIN(x)
          rename_i fn x
          cases fn <;> try rfl
          rw [houterEval]
          unfold evalSelect
          simp only [evalItems, evalExpr, List.map_cons, List.map_nil, List.dropLast_concat]
          have hmin :
              aggCells .min (gs.map fun g => aggCells .min (g.map fun lv => evalExpr db (S ++ [lv]) [] x)) =
              aggCells .min (kept.map fun lv => evalExpr db (S ++ [lv]) [] x) := by
            have h1 := hl.min_flatten (gs.map (List.map fun lv => evalExpr db (S ++ [lv]) [] x))
            rw [List.map_map] at h1
            simp only [Function.comp_def] at h1
            rw [h1, aggSimp_flatten_map]
            exact hl.min_perm (hperm.map _)
          rw [hmin]
        · -- MAX(MAX(x)) -> MAX(x)
          rename_i fn x
          cases fn <;> try rfl
          rw [houterEval]
          unfold evalSelect
          simp only [evalItems, evalExpr, List.map_cons, List.map_nil, List.dropLast_concat]
          have hmax :
              aggCells .max (gs.map fun g => aggCells .max (g.map fun lv => evalExpr db (S ++ [lv]) [] x)) =
              aggCells .max (kept.map fun lv => evalExpr db (S ++ [lv]) [] x) := by
            have h1 := hl.max_flatten (gs.map (List.map fun lv => evalExpr db (S ++ [lv]) [] x))
            rw [List.map_map] at h1
            simp only [Function.comp_def] at h1
            rw [h1, aggSimp_flatten_map]
            exact hl.max_perm (hperm.map _)
          rw [hmax]
    · rfl
  · rfl

/-- **`aggMergeStacked_sound`**: collapsing stacked single-group aggregates over grouped
derived tables preserves `evalQuery db` under `AggDecompLaws α`. -/
theorem aggMergeStacked_sound (hl : AggDecompLaws α) (db : Tables α) (q : Query) :
    evalQuery db (aggMergeStacked q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggMergeStackedSelect_sound hl db) [] q

end MergeStackedSound

end CypherLean.Sql
