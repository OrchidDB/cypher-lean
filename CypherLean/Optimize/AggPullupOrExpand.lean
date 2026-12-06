import CypherLean.Sql.Traverse
import CypherLean.Optimize.ExprSimplify

/-!
# Disjunction Expansion, Set-Op Filter Pushdown, and Aggregate Pull-Up Passes

Three verified, semantics-preserving SQL IR optimization passes:

1. **`orExpand` (`pred.or-expansion` / `graph.or-leaf`):** Rewrites a disjunctive
   `WHERE p1 OR p2` into a disjoint `UNION ALL` of branch `p1` and branch
   `p2 AND (NOT p1 OR p1 IS NULL)`. Proved sound up to `List.Perm` (exact bag
   equality) unconditionally, with exact equality under `EXISTS` and `List.Perm`
   under `SELECT DISTINCT`.

2. **`setOpFilterPush` (`setop.merge`):** Pushes outer `WHERE` predicates
   referencing only the `UNION ALL` derived table (position 0) into both
   branches of `Select.unionAll`. Proved sound with exact list equality.

3. **`aggPullup` (`agg.pullup`):** Pulls `GROUP BY` above a PK-FK inner join
   `SELECT items FROM (SELECT k, agg FROM facts GROUP BY k) g, dim WHERE g.k = dim.pk`
   when `dim` is a node table with single-column primary key `[pk]` under
   `ValidDb m db`. Because each group key matches at most one row of `dim`,
   pulling `GROUP BY` above the join preserves exact query semantics.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Helpers -/

/-- Decidable `Nodup` check for lists of strings. -/
def isNodup : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && isNodup xs

theorem isNodup_imp_nodup : ∀ {xs : List String}, isNodup xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, isNodup_imp_nodup h.2⟩
    have hc : xs.contains x = true := List.elem_eq_true_of_mem hm
    rw [hc] at h
    cases h.1

section RowHelpers
variable {α : Type} [Scalar α] [DecidableEq α]

omit [Scalar α] [DecidableEq α] in
private theorem zip_names_evalItems_aux :
    ∀ (row : OutRow α), (row.map Prod.fst).zip (row.map Prod.snd) = row
  | [] => rfl
  | (_, _) :: rest => by simp [zip_names_evalItems_aux rest]

omit [Scalar α] [DecidableEq α] in
private theorem map_lookupCell_of_nodup :
    ∀ {names : List String} {row : OutRow α},
      names.Nodup → row.map Prod.fst = names →
      names.map (fun c => (c, lookupCell row c)) = row
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | n :: ns, (k, v) :: rest, hnd, hfst => by
    simp only [List.map_cons, List.cons.injEq] at hfst
    obtain ⟨rfl, hrest⟩ := hfst
    simp only [List.nodup_cons] at hnd
    rw [List.map_cons]
    congr 1
    · simp [lookupCell]
    · have htail : ns.map (fun c => (c, lookupCell ((k, v) :: rest) c)) =
          ns.map (fun c => (c, lookupCell rest c)) := by
        apply List.map_congr_left; intro c hc
        have hne : k ≠ c := fun heq => hnd.1 (heq ▸ hc)
        have hbeq : (k == c) = false := by simp [hne]
        simp [lookupCell, List.find?_cons, hbeq]
      rw [htail]
      exact map_lookupCell_of_nodup hnd.2 hrest

end RowHelpers

/-! ## Pass 1: Disjunction Expansion (`pred.or-expansion` / `graph.or-leaf`) -/

/-- Local `OR` expansion on an ungrouped, unordered, non-distinct `Select` whose
sole `WHERE` predicate is `.or p1 p2` of two distinct boolean-valued predicates. -/
def orExpandSelect : Select → Select
  | q@(.mk false items froms [.or p1 p2] none [] 0 none) =>
    if p1.isBoolValued && p2.isBoolValued && !exprSynEq p1 p2 then
      Select.unionAll (items.map Prod.snd)
        (.mk false items froms [p1] none [] 0 none)
        (.mk false items froms [p2, .or (.not p1) (.isNull p1)] none [] 0 none)
    else q
  | q => q

/-- `pred.or-expansion` / `graph.or-leaf`: expand top-level and `UNION ALL`-branch
disjunctive `WHERE` predicates into disjoint `UNION ALL` branches. -/
def orExpand : Query → Query
  | .unionAll names a b => .unionAll names (orExpand a) (orExpand b)
  | q => orExpandSelect q

private theorem orExpandSelect_outputNames (q : Select) :
    (orExpandSelect q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d <;> try rfl
    cases filter with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [orExpandSelect]
      | nil =>
        cases p <;> try simp [orExpandSelect]
        cases grp <;> try simp [orExpandSelect]
        cases ord <;> try simp [orExpandSelect]
        cases off <;> try simp [orExpandSelect]
        cases lim with
        | some _ => simp [orExpandSelect]
        | none =>
          simp only [orExpandSelect]
          split <;> rfl

theorem orExpand_outputNames : ∀ q : Query, (orExpand q).outputNames = q.outputNames
  | .unionAll .. => rfl
  | .mk .. => orExpandSelect_outputNames _

section OrExpandSound
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem isTrue_orCell_eq (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  unfold isTrue orCell boolCell truthOf
  cases a.bind Scalar.truth with
  | none =>
    cases b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases b.bind Scalar.truth with
    | none => simp [or3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]

private theorem isTrue_not_or_isNull_of_isBool {db : Tables α} {S : Stack α} {p : Expr}
    (hb : p.isBoolValued = true) :
    isTrue (evalExpr db S [] (.or (.not p) (.isNull p))) = !isTrue (evalExpr db S [] p) := by
  simp only [evalExpr, isTrue_orCell_eq, isTrue_ofBool]
  rcases evalExpr_isBoolValued db S [] p hb with hnone | ⟨b, hsome⟩
  · rw [hnone]
    simp [isTrue, truthOf, notCell, boolCell, not3]
  · rw [hsome]
    cases b <;> simp [isTrue, truthOf, notCell, boolCell, not3, Scalar.truth_ofBool]

private theorem perm_filter_or_partition {β : Type} (P1 P2 : β → Bool) :
    ∀ xs : List β,
      List.Perm (xs.filter P1 ++ xs.filter fun x => P2 x && !P1 x)
        (xs.filter fun x => P1 x || P2 x)
  | [] => .nil
  | x :: xs => by
    have ih := perm_filter_or_partition P1 P2 xs
    cases h1 : P1 x <;> cases h2 : P2 x <;> simp [List.filter_cons, h1, h2]
    · exact ih
    · exact List.perm_middle.trans (List.Perm.cons x ih)
    · exact ih
    · exact ih

private theorem evalSelect_orExpandSelect_perm (db : Tables α) (S : Stack α) (q : Select) :
    List.Perm (evalSelect db S (orExpandSelect q)) (evalSelect db S q) := by
  cases q with
  | unionAll _ _ _ => exact List.Perm.refl _
  | mk d items froms filter grp ord off lim =>
    cases d <;> try exact List.Perm.refl _
    cases filter with
    | nil => exact List.Perm.refl _
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [orExpandSelect]
      | nil =>
        cases p with
        | or p1 p2 =>
          cases grp <;> try simp [orExpandSelect]
          cases ord <;> try simp [orExpandSelect]
          cases off <;> try simp [orExpandSelect]
          cases lim with
          | some _ => simp [orExpandSelect]
          | none =>
            simp only [orExpandSelect]
            split
            · rename_i hcond
              have hb1 : p1.isBoolValued = true := hcond.1.1
              simp only [evalSelect, holdsAll, orderRows_nil, window, List.drop_zero,
                Bool.false_eq_true, ↓reduceIte, Bool.and_true]
              have hzip : ∀ rows : List (Level α),
                  (rows.map fun lv =>
                    (items.map Prod.snd).zip ((evalItems db (S ++ [lv]) [lv] items).map Prod.snd)) =
                  rows.map fun lv => evalItems db (S ++ [lv]) [lv] items := by
                intro rows
                apply List.map_congr_left; intro lv _
                rw [← evalItems_map_fst db (S ++ [lv]) [lv] items]
                exact zip_names_evalItems_aux _
              simp only [List.map_map, Function.comp_def]
              rw [hzip, hzip, ← List.map_append]
              have hfilt2 :
                  ((evalFroms db S froms [[]]).filter fun lv =>
                    isTrue (evalExpr db (S ++ [lv]) [] p2) &&
                    isTrue (evalExpr db (S ++ [lv]) [] (.or (.not p1) (.isNull p1)))) =
                  ((evalFroms db S froms [[]]).filter fun lv =>
                    isTrue (evalExpr db (S ++ [lv]) [] p2) &&
                    !isTrue (evalExpr db (S ++ [lv]) [] p1)) :=
                List.filter_congr fun lv _ => by rw [isTrue_not_or_isNull_of_isBool hb1]
              have hfiltOr :
                  ((evalFroms db S froms [[]]).filter fun lv =>
                    isTrue (evalExpr db (S ++ [lv]) [] (.or p1 p2))) =
                  ((evalFroms db S froms [[]]).filter fun lv =>
                    isTrue (evalExpr db (S ++ [lv]) [] p1) ||
                    isTrue (evalExpr db (S ++ [lv]) [] p2)) :=
                List.filter_congr fun lv _ => by simp only [evalExpr, isTrue_orCell_eq]
              rw [hfilt2, hfiltOr]
              exact List.Perm.map _ (perm_filter_or_partition _ _ _)
            · exact List.Perm.refl _
        | _ => exact List.Perm.refl _

theorem evalSelect_orExpand_perm (db : Tables α) (S : Stack α) :
    ∀ q : Select, List.Perm (evalSelect db S (orExpand q)) (evalSelect db S q)
  | .unionAll names a b => by
    simp only [orExpand, evalSelect]
    exact List.Perm.append
      (List.Perm.map _ (evalSelect_orExpand_perm db S a))
      (List.Perm.map _ (evalSelect_orExpand_perm db S b))
  | .mk .. => evalSelect_orExpandSelect_perm db S _

/-- Soundness of `pred.or-expansion`: exact bag equality (`List.Perm`), unconditionally. -/
theorem orExpand_perm (db : Tables α) (q : Query) :
    List.Perm (evalQuery db (orExpand q)) (evalQuery db q) :=
  evalSelect_orExpand_perm db [] q

/-- Under `EXISTS`, `orExpand` preserves exact boolean semantics. -/
theorem orExpand_exists_sound (db : Tables α) (q : Query) :
    evalExpr db [] [] (.exists (orExpand q)) = evalExpr db [] [] (.exists q) := by
  simp only [evalExpr]
  have hp := orExpand_perm db q
  have hlen := hp.length_eq
  cases h1 : evalQuery db (orExpand q) <;> cases h2 : evalQuery db q <;>
    simp_all [evalQuery]

private theorem perm_of_nodup_mem_iff {β : Type} [DecidableEq β] :
    ∀ {l1 l2 : List β}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → List.Perm l1 l2
  | [], l2, _, _, hmem => by
    cases l2 with
    | nil => exact .nil
    | cons y _ => exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | x :: xs, l2, hnd1, hnd2, hmem => by
    rw [List.nodup_cons] at hnd1
    have hx2 : x ∈ l2 := (hmem x).mp List.mem_cons_self
    have hperm2 : l2.Perm (x :: l2.erase x) := List.perm_cons_erase hx2
    have hnd2' : (l2.erase x).Nodup := hnd2.erase x
    have hsub : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun heq => hnd1.1 (heq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr ((hmem y).mp (List.mem_cons_of_mem _ hy))
      · intro hy
        have hne : y ≠ x := by
          intro heq; subst heq
          have h1 := List.nodup_cons.mp (hnd2.perm hperm2)
          exact h1.1 hy
        have hy2 : y ∈ l2 := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((hmem y).mpr hy2) with rfl | hy'
        · exact absurd rfl hne
        · exact hy'
    exact (List.Perm.cons x (perm_of_nodup_mem_iff hnd1.2 hnd2' hsub)).trans hperm2.symm

private theorem perm_uniqueBy_id {β : Type} [DecidableEq β] {l1 l2 : List β}
    (hp : List.Perm l1 l2) : List.Perm (uniqueBy id l1) (uniqueBy id l2) :=
  perm_of_nodup_mem_iff (uniqueBy_id_nodup l1) (uniqueBy_id_nodup l2) fun x => by
    rw [mem_uniqueBy_id, mem_uniqueBy_id]; exact hp.mem_iff

/-- Under `SELECT DISTINCT`, `orExpand` preserves the deduplicated result up to `List.Perm`. -/
theorem orExpandDistinct_sound (db : Tables α) (q : Query) :
    List.Perm (uniqueBy id (evalQuery db (orExpand q))) (uniqueBy id (evalQuery db q)) :=
  perm_uniqueBy_id (orExpand_perm db q)

end OrExpandSound

/-! ## Pass 2: Set-Operation Filter Pushdown (`setop.merge`) -/

/-- Whether every row emitted by `q` has column names matching `q.outputNames`. -/
def Select.hasUniformNames : Select → Bool
  | .mk .. => true
  | .unionAll names a b =>
    a.hasUniformNames && b.hasUniformNames &&
    a.outputNames.length == names.length && b.outputNames.length == names.length

/-- Local `setop.merge` rewrite: push outer `WHERE` predicates referencing only
position 0 at level `lvl` into both branches of a `UNION ALL` derived table. -/
def setOpFilterPushSelect (lvl : Nat) : Select → Select
  | q@(.mk d items (.item (.derived (.unionAll names a b)) :: restFroms) filter grp ord off lim) =>
    if isNodup names && a.hasUniformNames && b.hasUniformNames &&
       a.outputNames == names && b.outputNames == names then
      let isPushable (e : Expr) : Bool :=
        e.allCols (some lvl) (scopedPred lvl 1) (lvl + 1)
      let pushed := filter.filter isPushable
      let rest := filter.filter (fun e => !isPushable e)
      if pushed.isEmpty then q
      else
        let wrap (br : Select) : Select :=
          Select.mk false (names.map fun c => (.col lvl 0 c, c))
            [.item (.derived br)] pushed none [] 0 none
        Select.mk d items (.item (.derived (.unionAll names (wrap a) (wrap b))) :: restFroms)
          rest grp ord off lim
    else q
  | q => q

/-- `setop.merge`: bottom-up filter pushdown into `UNION ALL` derived tables. -/
def setOpFilterPush (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) setOpFilterPushSelect 0

private theorem setOpFilterPushSelect_outputNames (lvl : Nat) (q : Select) :
    (setOpFilterPushSelect lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases froms with
    | nil => rfl
    | cons f rest =>
      cases f with
      | leftJoin _ _ => rfl
      | item it =>
        cases it with
        | derived sub =>
          cases sub with
          | mk _ _ _ _ _ _ _ _ => rfl
          | unionAll names a b =>
            simp only [setOpFilterPushSelect]
            split
            · split <;> rfl
            · rfl
        | _ => rfl

theorem setOpFilterPush_outputNames (q : Query) :
    (setOpFilterPush q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ setOpFilterPushSelect_outputNames 0 q

section SetOpFilterPushSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem mem_window {β : Type} {off : Nat} {lim : Option Nat} {rows : List β} {x : β}
    (h : x ∈ window off lim rows) : x ∈ rows := by
  unfold window at h
  cases lim with
  | none => exact List.mem_of_mem_drop h
  | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem mem_evalSelect_map_fst (db : Tables α) (S : Stack α) :
    ∀ (q : Select), q.hasUniformNames = true →
      ∀ row ∈ evalSelect db S q, row.map Prod.fst = q.outputNames
  | .mk d items froms filter grp ord off lim, _, row, hmem => by
    rw [evalSelect.eq_def] at hmem
    dsimp only at hmem
    have h1 := mem_sortBy.mp (mem_window hmem)
    have h2 : row ∈ (match grp with
        | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])
        | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
            (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
        | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun (g : List (Level α)) => (g.headD [], g)).map
        fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items := by
      cases d with
      | false => exact h1
      | true => exact mem_uniqueBy_id.mp h1
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2
    exact evalItems_map_fst db (S ++ [p.1]) p.2 items
  | .unionAll names a b, hu, row, hmem => by
    simp only [Select.hasUniformNames, Bool.and_eq_true, beq_iff_eq] at hu
    simp only [evalSelect, List.mem_append, List.mem_map] at hmem
    have hzip_fst : ∀ (r : OutRow α), r.length = names.length →
        (names.zip (r.map Prod.snd)).map Prod.fst = names := by
      intro r hr
      rw [List.map_fst_zip (by simp [hr])]
    rcases hmem with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have hrfst := mem_evalSelect_map_fst db S a hu.1.1.1 r hr
      exact hzip_fst r (by have := congrArg List.length hrfst; simp at this; omega)
    · have hrfst := mem_evalSelect_map_fst db S b hu.1.1.2 r hr
      exact hzip_fst r (by have := congrArg List.length hrfst; simp at this; omega)

private theorem holdsAll_partition (db : Tables α) (S : Stack α) (p : Expr → Bool) :
    ∀ fs : List Expr,
      holdsAll db S fs = (holdsAll db S (fs.filter p) && holdsAll db S (fs.filter fun e => !p e))
  | [] => rfl
  | e :: rest => by
    simp only [holdsAll, List.filter_cons]
    cases hp : p e <;> simp [holdsAll, holdsAll_partition db S p rest, Bool.and_left_comm, Bool.and_assoc]

private theorem holdsAll_scoped_prefix (db : Tables α) (S : Stack α)
    (lv0 ext : Level α) (hlen : lv0.length = 1) (fs : List Expr)
    (hfs : ∀ e ∈ fs, e.allCols (some S.length) (scopedPred S.length 1) (S.length + 1) = true) :
    holdsAll db (S ++ [lv0 ++ ext]) fs = holdsAll db (S ++ [lv0]) fs := by
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    simp only [holdsAll]
    have he : evalExpr db (S ++ [lv0 ++ ext]) [] e = evalExpr db (S ++ [lv0]) [] e := by
      let R : Nat → Stack α → Stack α → Prop := fun d S1 S2 =>
        d = S1.length ∧ S1.length = S2.length ∧
        (∃ suf : Stack α, S1 = S ++ [lv0] ++ suf ∧ S2 = S ++ [lv0 ++ ext] ++ suf)
      have hpush : ∀ d S1 S2 lv, R d S1 S2 → R (nextDepth (some S.length) d) (S1 ++ [lv]) (S2 ++ [lv]) := by
        intro d S1 S2 lv ⟨hd, hlenS, suf, hS1, hS2⟩
        refine ⟨by simp [nextDepth, hd], by simp [hlenS], suf ++ [lv], ?_, ?_⟩
        · simp [hS1, List.append_assoc]
        · simp [hS2, List.append_assoc]
      have hstop : ∀ d S1 S2, R d S1 S2 → (some S.length == some d) = true → S1 = S2 := by
        intro d S1 S2 ⟨hd, _, suf, hS1, _⟩ hst
        simp only [beq_iff_eq, Option.some.injEq] at hst
        have hlen1 := congrArg List.length hS1
        simp at hlen1
        omega
      have hcol : ∀ d S1 S2 l pos c, R d S1 S2 → scopedPred S.length 1 l pos c = true →
          lookupCol S2 l pos c = lookupCol S1 l pos c := by
        intro d S1 S2 l pos c ⟨_, _, suf, hS1, hS2⟩ hp
        subst hS1 hS2
        by_cases hl : l = S.length
        · subst hl
          simp only [scopedPred, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hp
          have hpos : pos = 0 := by omega
          subst hpos
          unfold lookupCol
          rw [List.append_assoc, List.append_assoc,
            List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero]
          cases lv0 with
          | nil => simp at hlen
          | cons r0 _ => simp
        · unfold lookupCol
          rw [getElem?_mid_ne S suf (lv0 ++ ext) lv0 l hl]
      exact evalExpr_allCols_congr hpush hstop hcol
        (d := S.length + 1) (S1 := S ++ [lv0]) (S2 := S ++ [lv0 ++ ext])
        ⟨by simp, by simp, [], by simp, by simp⟩ .nil e (hfs e List.mem_cons_self)
    rw [he, ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))]

private theorem evalSelect_wrapBranch (db : Tables α) (S : Stack α)
    (names : List String) (pushed : List Expr) (br : Select)
    (hnd : names.Nodup) (hu : br.hasUniformNames = true) (hnames : br.outputNames = names) :
    (evalSelect db S (Select.mk false (names.map fun c => (.col S.length 0 c, c))
      [.item (.derived br)] pushed none [] 0 none)).map (fun row => names.zip (row.map Prod.snd)) =
    (evalSelect db S br).filter (fun row => holdsAll db (S ++ [[lookupCell row]]) pushed) := by
  simp only [evalSelect, evalFroms, evalItem, orderRows_nil, window, List.drop_zero,
    Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.map_map]
  rw [List.filter_map, List.map_map]
  have hfn : ∀ row ∈ (evalSelect db S br).filter (fun row => holdsAll db (S ++ [[lookupCell row]]) pushed),
      names.zip ((evalItems db (S ++ [[lookupCell row]]) [[lookupCell row]]
        (names.map fun c => (.col S.length 0 c, c))).map Prod.snd) = row := by
    intro row hmem
    have hbr := (List.mem_filter.mp hmem).1
    have hfst : row.map Prod.fst = names := hnames ▸ mem_evalSelect_map_fst db S br hu row hbr
    rw [evalItems_eq, List.map_map]
    have heq : (names.map fun c => (c, evalExpr db (S ++ [[lookupCell row]]) [[lookupCell row]] (.col S.length 0 c))) = row := by
      have : (names.map fun c => (c, evalExpr db (S ++ [[lookupCell row]]) [[lookupCell row]] (.col S.length 0 c))) =
          names.map fun c => (c, lookupCell row c) := by
        apply List.map_congr_left; intro c _
        simp [evalExpr, lookupCol]
      rw [this]
      exact map_lookupCell_of_nodup hnd hfst
    have hzip : names.zip (List.map (Prod.snd ∘ fun x => (x.2, evalExpr db (S ++ [[lookupCell row]]) [[lookupCell row]] x.1))
        (List.map (fun c => (Expr.col S.length 0 c, c)) names)) =
        (row.map Prod.fst).zip (row.map Prod.snd) := by
      rw [hfst]
      congr 1
      have h2 := congrArg (List.map Prod.snd) heq
      simpa [List.map_map, Function.comp] using h2
    rw [hzip, zip_names_evalItems_aux]
  rw [← List.map_id ((evalSelect db S br).filter fun row => holdsAll db (S ++ [[lookupCell row]]) pushed)]
  apply List.map_congr_left
  intro row hmem
  simpa [Function.comp] using hfn row hmem

private theorem evalSelect_setOpFilterPushSelect (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (setOpFilterPushSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases froms with
    | nil => rfl
    | cons f restFroms =>
      cases f with
      | leftJoin _ _ => rfl
      | item it =>
        cases it with
        | derived sub =>
          cases sub with
          | mk _ _ _ _ _ _ _ _ => rfl
          | unionAll names a b =>
            simp only [setOpFilterPushSelect]
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨⟨hnd_b, hua⟩, hub⟩, hna⟩, hnb⟩ := hcond
              have hnd := isNodup_imp_nodup hnd_b
              split
              · rfl
              · let isPushable : Expr → Bool := fun e => e.allCols (some S.length) (scopedPred S.length 1) (S.length + 1)
                let pushed := filter.filter isPushable
                let rest := filter.filter fun e => !isPushable e
                refine evalSelect_mk_congr db S S d items items _ _ rest filter grp grp ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
                have hwrapA := evalSelect_wrapBranch db S names pushed a hnd hua hna
                have hwrapB := evalSelect_wrapBranch db S names pushed b hnd hub hnb
                have hunion :
                    evalSelect db S (.unionAll names
                      (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived a)] pushed none [] 0 none)
                      (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived b)] pushed none [] 0 none)) =
                    (evalSelect db S (.unionAll names a b)).filter fun row =>
                      holdsAll db (S ++ [[lookupCell row]]) pushed := by
                  have hlhs :
                      evalSelect db S (.unionAll names
                        (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived a)] pushed none [] 0 none)
                        (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived b)] pushed none [] 0 none)) =
                      (evalSelect db S (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived a)] pushed none [] 0 none)).map (fun row => names.zip (row.map Prod.snd)) ++
                      (evalSelect db S (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived b)] pushed none [] 0 none)).map (fun row => names.zip (row.map Prod.snd)) := by
                    simp only [evalSelect]
                  have hrhs :
                      evalSelect db S (.unionAll names a b) =
                      (evalSelect db S a).map (fun row => names.zip (row.map Prod.snd)) ++
                      (evalSelect db S b).map (fun row => names.zip (row.map Prod.snd)) := by
                    simp only [evalSelect]
                  rw [hlhs, hrhs, hwrapA, hwrapB]
                  have hmap_self : ∀ {l : List (OutRow α)},
                      (∀ r ∈ l, names.zip (r.map Prod.snd) = r) →
                      l.map (fun r => names.zip (r.map Prod.snd)) = l := by
                    intro l hl; induction l with
                    | nil => rfl
                    | cons r rs ih =>
                      simp [hl r List.mem_cons_self, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
                  have hza : (evalSelect db S a).map (fun row => names.zip (row.map Prod.snd)) = evalSelect db S a :=
                    hmap_self fun row hr => by
                      have hfst := hna ▸ mem_evalSelect_map_fst db S a hua row hr
                      rw [← hfst, zip_names_evalItems_aux]
                  have hzb : (evalSelect db S b).map (fun row => names.zip (row.map Prod.snd)) = evalSelect db S b :=
                    hmap_self fun row hr => by
                      have hfst := hnb ▸ mem_evalSelect_map_fst db S b hub row hr
                      rw [← hfst, zip_names_evalItems_aux]
                  rw [hza, hzb, List.filter_append]
                simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, List.nil_append]
                rw [show (evalSelect db S (.unionAll names
                    (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived a)] pushed none [] 0 none)
                    (Select.mk false (names.map fun c => (.col S.length 0 c, c)) [.item (.derived b)] pushed none [] 0 none))) =
                    (evalSelect db S (.unionAll names a b)).filter (fun row => holdsAll db (S ++ [[lookupCell row]]) pushed) from hunion]
                rw [evalFroms_flatMap db S restFroms, evalFroms_flatMap db S restFroms]
                rw [List.filter_flatMap, List.filter_flatMap, List.map_map, List.map_map,
                    List.flatMap_map, List.flatMap_map]
                rw [flatMap_filter']
                apply flatMap_congr_left; intro row _
                dsimp only [Function.comp]
                have hpushed : ∀ lv ∈ evalFroms db S restFroms [[lookupCell row]],
                    holdsAll db (S ++ [lv]) pushed = holdsAll db (S ++ [[lookupCell row]]) pushed := by
                  intro lv hlv
                  obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S restFroms [lookupCell row] lv hlv
                  exact holdsAll_scoped_prefix db S [lookupCell row] ext rfl pushed
                    (fun e he => (List.mem_filter.mp he).2)
                cases hp : holdsAll db (S ++ [[lookupCell row]]) pushed with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  symm
                  rw [List.filter_eq_nil_iff]
                  intro lv hlv
                  rw [holdsAll_partition db (S ++ [lv]) isPushable filter, hpushed lv hlv, hp]
                  simp
                | true =>
                  simp only [↓reduceIte]
                  apply List.filter_congr; intro lv hlv
                  rw [holdsAll_partition db (S ++ [lv]) isPushable filter, hpushed lv hlv, hp, Bool.true_and]
            · rfl
        | _ => rfl

/-- Soundness of `setop.merge`: exact list equality, unconditionally. -/
theorem setOpFilterPush_sound (db : Tables α) (q : Query) :
    evalQuery db (setOpFilterPush q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (evalSelect_setOpFilterPushSelect db) [] q

end SetOpFilterPushSound

/-! ## Pass 3: Aggregate Pull-Up Over PK-FK Join (`agg.pullup`) -/

/-- Extract the dimension PK column name from a PK-FK join predicate
`g.kName = dim.pk` or `dim.pk = g.kName`. -/
def matchPkFkJoin (kName : String) : Expr → Option String
  | .cmp .eq (.col 0 0 c) (.col 0 1 pk) => if c == kName then some pk else none
  | .cmp .eq (.col 0 1 pk) (.col 0 0 c) => if c == kName then some pk else none
  | _ => none

/-- Whether an expression is a pullable aggregate (`COUNT(*)` or `agg fn arg`
with `arg` pure scalar scoped to level 0, positions `< w`). -/
def isPullableAgg (w : Nat) : Expr → Bool
  | .countStar => true
  | .agg _ arg => arg.flatAll .reject (fun l pos _ => l == 0 && pos < w)
  | _ => false

/-- Rewrite an outer projection expression over `(g, dim)` into an expression
over `(facts..., dim)` after pulling `GROUP BY` above the join. -/
def rewriteAggPullup (w : Nat) (kExpr : Expr) (kName : String)
    (aggItems : List (Expr × String)) : Expr → Expr :=
  Expr.flatMapCols fun l pos c =>
    if l == 0 && pos == 0 then
      if c == kName then kExpr
      else match aggItems.find? (·.2 == c) with
        | some (ae, _) => ae
        | none => .col l pos c
    else if l == 0 && pos == 1 then
      .col 0 w c
    else .col l pos c

/-- Local `agg.pullup` rewrite on a top-level (or derived) `Select` joining a
single-key grouped subquery with a node table on its single-column primary key. -/
def aggPullupSelect (m : Mapping) : Select → Select
  | q@(.mk d outerItems
      [.item (.derived (.mk false ((kExpr, kName) :: aggItems) factsFroms factsFilter (some [kExpr']) [] 0 none)),
       .item (.table dimTable)]
      [joinPred] none ord off lim) =>
    match matchPkFkJoin kName joinPred with
    | none => q
    | some pk =>
      let w := width factsFroms
      let innerNames := kName :: aggItems.map Prod.snd
      let okDim := m.nodes.any fun nm => nm.table == dimTable && nm.key == [pk]
      let okKey := exprSynEq kExpr kExpr' &&
        kExpr.flatAll .reject (fun l pos _ => l == 0 && pos < w)
      let okFactsFilter := exprsScoped 0 w 0 factsFilter
      let okAggs := aggItems.all fun (ae, _) => isPullableAgg w ae
      let okNames := isNodup innerNames
      let okOuter := outerItems.all fun (e, _) =>
        e.flatAll .reject (fun l pos c =>
          l == 0 && ((pos == 0 && (c == kName || aggItems.any (·.2 == c))) || pos == 1))
      if okDim && okKey && okFactsFilter && okAggs && okNames && okOuter then
        Select.mk d
          (outerItems.map fun (e, nm) => (rewriteAggPullup w kExpr kName aggItems e, nm))
          (factsFroms ++ [.item (.table dimTable)])
          (factsFilter ++ [.cmp .eq kExpr (.col 0 w pk)])
          (some [kExpr]) ord off lim
      else q
  | q => q

/-- `agg.pullup`: pull `GROUP BY` above PK-FK inner joins throughout top-level
and derived subqueries. -/
def aggPullup (m : Mapping) (q : Query) : Query :=
  q.transformDerived (aggPullupSelect m)

private theorem aggPullupSelect_outputNames (m : Mapping) (q : Select) :
    (aggPullupSelect m q).outputNames = q.outputNames := by
  unfold aggPullupSelect
  split
  · split
    · rfl
    · dsimp only
      split
      · simp [Select.outputNames]
      · rfl
  · rfl

theorem aggPullup_outputNames (m : Mapping) (q : Query) :
    (aggPullup m q).outputNames = q.outputNames :=
  Select.transformDerived_outputNames _ (aggPullupSelect_outputNames m) q

section AggPullupSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem evalExpr_flatMapCols_fixedGrp {db : Tables α} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hcol : ∀ l pos c, p l pos c = true →
      evalExpr db S2 grp2 (f l pos c) = lookupCol S1 l pos c) :
    ∀ e : Expr, e.flatAll .reject p = true →
      evalExpr db S2 grp2 (e.flatMapCols f) = evalExpr db S1 grp1 e
  | .col l pos c, hp => hcol l pos c hp
  | .lit _, _ => rfl
  | .countStar, hp | .agg _ _, hp | .exists _, hp | .sub _, hp => by simp [Expr.flatAll] at hp
  | .cmp _ a b, hp | .arith _ a b, hp | .and a b, hp | .or a b, hp | .strPred _ a b, hp => by
    simp only [Expr.flatAll, Bool.and_eq_true] at hp
    simp only [Expr.flatMapCols, evalExpr]
    rw [evalExpr_flatMapCols_fixedGrp hcol a hp.1, evalExpr_flatMapCols_fixedGrp hcol b hp.2]
  | .not a, hp | .isNull a, hp | .isNotNull a, hp | .size a, hp | .abs a, hp => by
    simp only [Expr.flatAll] at hp
    simp only [Expr.flatMapCols, evalExpr]
    rw [evalExpr_flatMapCols_fixedGrp hcol a hp]
  | .caseWhen arms d, hp => by
    simp only [Expr.flatAll, Bool.and_eq_true] at hp
    simp only [Expr.flatMapCols, evalExpr]
    rw [evalArms_flatMapCols_fixedGrp hcol arms hp.1, evalExpr_flatMapCols_fixedGrp hcol d hp.2]
  | .array xs, hp | .fn _ xs, hp => by
    simp only [Expr.flatAll] at hp
    simp only [Expr.flatMapCols, evalExpr]
    rw [evalValues_flatMapCols_fixedGrp hcol xs hp]

private theorem evalArms_flatMapCols_fixedGrp {db : Tables α} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hcol : ∀ l pos c, p l pos c = true →
      evalExpr db S2 grp2 (f l pos c) = lookupCol S1 l pos c) :
    ∀ arms : List (Expr × Expr), armsFlatAll .reject p arms = true →
      evalArms db S2 grp2 (armsFlatMapCols f arms) = evalArms db S1 grp1 arms
  | [], _ => rfl
  | (c, v) :: rest, hp => by
    simp only [armsFlatAll, Bool.and_eq_true] at hp
    simp only [armsFlatMapCols, evalArms]
    rw [evalExpr_flatMapCols_fixedGrp hcol c hp.1.1,
        evalExpr_flatMapCols_fixedGrp hcol v hp.1.2,
        evalArms_flatMapCols_fixedGrp hcol rest hp.2]

private theorem evalValues_flatMapCols_fixedGrp {db : Tables α} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hcol : ∀ l pos c, p l pos c = true →
      evalExpr db S2 grp2 (f l pos c) = lookupCol S1 l pos c) :
    ∀ xs : List Expr, exprsFlatAll .reject p xs = true →
      evalValues db S2 grp2 (exprsFlatMapCols f xs) = evalValues db S1 grp1 xs
  | [], _ => rfl
  | e :: rest, hp => by
    simp only [exprsFlatAll, Bool.and_eq_true] at hp
    simp only [exprsFlatMapCols, evalValues]
    rw [evalExpr_flatMapCols_fixedGrp hcol e hp.1,
        evalValues_flatMapCols_fixedGrp hcol rest hp.2]
end

private theorem evalExpr_flat_append_row (db : Tables α) (lv : Level α) (r : Row α)
    (grp1 grp2 : List (Level α)) (e : Expr)
    (he : e.flatAll .reject (fun l pos _ => l == 0 && pos < lv.length) = true) :
    evalExpr db [lv ++ [r]] grp2 e = evalExpr db [lv] grp1 e := by
  simpa only [e.flatMapCols_id] using
    evalExpr_flatMapCols_fixedGrp (db := db)
      (p := fun l pos _ => l == 0 && pos < lv.length)
      (f := Expr.col) (S1 := [lv]) (S2 := [lv ++ [r]]) (grp1 := grp1) (grp2 := grp2)
      (fun l pos c hp => by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨rfl, hlt⟩ := hp
        simp [evalExpr, lookupCol, List.getElem?_append_left hlt])
      e he

private theorem holdsAll_scoped_append_row (db : Tables α) (lv : Level α) (r : Row α)
    (fs : List Expr) (hfs : exprsScoped 0 lv.length 0 fs = true) :
    holdsAll db [lv ++ [r]] fs = holdsAll db [lv] fs := by
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    simp only [exprsScoped, exprsAllCols, Bool.and_eq_true] at hfs
    simp only [holdsAll]
    have he : evalExpr db [lv ++ [r]] [] e = evalExpr db [lv] [] e := by
      let R : Nat → Stack α → Stack α → Prop := fun d S1 S2 =>
        d = S1.length ∧ S1.length = S2.length ∧
        (∃ suf : Stack α, S1 = [lv] ++ suf ∧ S2 = [lv ++ [r]] ++ suf)
      have hpush : ∀ d S1 S2 x, R d S1 S2 → R (nextDepth (some 0) d) (S1 ++ [x]) (S2 ++ [x]) := by
        intro d S1 S2 x ⟨hd, hlenS, suf, hS1, hS2⟩
        refine ⟨by simp [nextDepth, hd], by simp [hlenS], suf ++ [x], ?_, ?_⟩
        · simp [hS1, List.append_assoc]
        · simp [hS2, List.append_assoc]
      have hstop : ∀ d S1 S2, R d S1 S2 → (some 0 == some d) = true → S1 = S2 := by
        intro d S1 S2 ⟨hd, _, suf, hS1, _⟩ hst
        simp only [beq_iff_eq, Option.some.injEq] at hst
        have hlen1 := congrArg List.length hS1
        simp at hlen1
        omega
      have hcol : ∀ d S1 S2 l pos c, R d S1 S2 → scopedPred 0 lv.length l pos c = true →
          lookupCol S2 l pos c = lookupCol S1 l pos c := by
        intro d S1 S2 l pos c ⟨_, _, suf, hS1, hS2⟩ hp
        subst hS1 hS2
        by_cases hl : l = 0
        · subst hl
          simp only [scopedPred, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hp
          simp [lookupCol, List.getElem?_append_left hp]
        · unfold lookupCol
          have hm := getElem?_mid_ne ([] : Stack α) suf (lv ++ [r]) lv l hl
          simp only [List.nil_append] at hm
          rw [hm]
      exact evalExpr_allCols_congr hpush hstop hcol
        (d := 1) (S1 := [lv]) (S2 := [lv ++ [r]])
        ⟨rfl, rfl, [], rfl, rfl⟩ .nil e hfs.1
    rw [he, ih hfs.2]

private theorem pk_filter_at_most_one {dims : List (Row α)} {pk : String}
    (hpw : dims.Pairwise fun r s => [r pk] ≠ [s pk]) (v : Option α) :
    (dims.filter fun r => isTrue (cmpCell .eq v (r pk))) = [] ∨
    ∃ r, (dims.filter fun r => isTrue (cmpCell .eq v (r pk))) = [r] := by
  have hpw' : (dims.filter fun r => isTrue (cmpCell .eq v (r pk))).Pairwise
      (fun r s => [r pk] ≠ [s pk]) :=
    hpw.filter _
  cases h : dims.filter (fun r => isTrue (cmpCell .eq v (r pk))) with
  | nil => exact .inl rfl
  | cons r1 rest =>
    cases rest with
    | nil => exact .inr ⟨r1, rfl⟩
    | cons r2 tail =>
      exfalso
      rw [h, List.pairwise_cons] at hpw'
      have hne : [r1 pk] ≠ [r2 pk] := hpw'.1 r2 List.mem_cons_self
      have hm1 : r1 ∈ dims.filter (fun r => isTrue (cmpCell .eq v (r pk))) := by rw [h]; simp
      have hm2 : r2 ∈ dims.filter (fun r => isTrue (cmpCell .eq v (r pk))) := by rw [h]; simp
      have h1 := (isTrue_cmpCell_eq_iff v (r1 pk)).mp (List.mem_filter.mp hm1).2
      have h2 := (isTrue_cmpCell_eq_iff v (r2 pk)).mp (List.mem_filter.mp hm2).2
      obtain ⟨x1, hx1, hr1⟩ := h1
      obtain ⟨x2, hx2, hr2⟩ := h2
      rw [hx1] at hx2
      cases Option.some.inj hx2
      exact hne (by rw [hr1, hr2])

private theorem matchPkFkJoin_eval {db : Tables α} {kName pk : String} {joinPred : Expr}
    (hm : matchPkFkJoin kName joinPred = some pk) (gRow r : Row α) :
    isTrue (evalExpr db [[gRow, r]] [] joinPred) = isTrue (cmpCell .eq (gRow kName) (r pk)) := by
  unfold matchPkFkJoin at hm
  split at hm
  · split at hm
    · rename_i c _ heq
      simp only [beq_iff_eq] at heq
      cases hm; subst heq
      simp [evalExpr, lookupCol]
    · cases hm
  · split at hm
    · rename_i c _ heq
      simp only [beq_iff_eq] at heq
      cases hm; subst heq
      simp [evalExpr, lookupCol, cmpCell_eq_comm]
    · cases hm
  · cases hm

private theorem groupBy_all_same_key {β κ : Type} [DecidableEq κ] (key : β → κ) (xs : List β) :
    ∀ g ∈ groupBy key xs, ∀ x ∈ g, key x = key (g.headD x) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g ∈ groupBy key xs, ∀ x ∈ g, key x = key (g.headD x) := by
    intro n; induction n with
    | zero =>
      intro xs hl g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl g hg x hx
      cases xs with
      | nil => simp [groupBy] at hg
      | cons a rest =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hr
        · simp only [List.headD_cons]
          rcases List.mem_cons.mp hx with rfl | hfilt
          · rfl
          · exact of_decide_eq_true (List.mem_filter.mp hfilt).2
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr x hx
  exact aux xs.length xs (Nat.le_refl _)

private theorem evalSelect_aggPullupSelect (m : Mapping) (db : Tables α) (hv : ValidDb m db)
    (q : Select) :
    evalSelect db [] (aggPullupSelect m q) = evalSelect db [] q := by
  unfold aggPullupSelect
  split
  · rename_i d outerItems kExpr kName aggItems factsFroms factsFilter kExpr' dimTable joinPred ord off lim
    cases hjoin : matchPkFkJoin kName joinPred with
    | none => rfl
    | some pk =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨⟨⟨hokDim, ⟨hkSyn, hkFlat⟩⟩, hokFactsFilter⟩, hokAggs⟩, hokNames⟩, hokOuter⟩ := hcond
        have hkEq : kExpr = kExpr' := exprSynEq_eq kExpr kExpr' hkSyn
        subst hkEq
        have hnd : (kName :: aggItems.map Prod.snd).Nodup := isNodup_imp_nodup hokNames
        -- Extract PK uniqueness of `dimTable` from `ValidDb m db`
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hokDim
        obtain ⟨nm, hnm_mem, hnm_tbl, hnm_key⟩ := hokDim
        have hdim_pw : (db dimTable).Pairwise fun r s => [r pk] ≠ [s pk] := by
          have h := (hv.1 nm hnm_mem).2
          rw [hnm_tbl, hnm_key] at h
          exact h
        let w := width factsFroms
        let facts := (evalFroms db [] factsFroms [[]]).filter fun lv => holdsAll db [lv] factsFilter
        let keyOf : Level α → Option α := fun lv => evalExpr db [lv] [] kExpr
        let matchDim : Option α → List (Row α) := fun v =>
          (db dimTable).filter fun r => isTrue (cmpCell .eq v (r pk))
        have hfacts_len : ∀ lv ∈ facts, lv.length = w := by
          intro lv hlv
          have hf := (List.mem_filter.mp hlv).1
          simpa using evalFroms_width_eq db [] factsFroms 0 [[]] (by simp) lv hf
        have hmatch_le1 : ∀ v : Option α, matchDim v = [] ∨ ∃ r, matchDim v = [r] :=
          fun v => pk_filter_at_most_one hdim_pw v
        let hasMatch : Level α → Bool := fun lv => !(matchDim (keyOf lv)).isEmpty
        let extendDim : Level α → Level α := fun lv =>
          match matchDim (keyOf lv) with
          | (r : Row α) :: _ => lv ++ [r]
          | [] => lv
        -- Step 1: Characterize `kept'` of the pulled-up query
        have hkept_pull :
            (evalFroms db [] (factsFroms ++ [.item (.table dimTable)]) [[]]).filter
              (fun lv => holdsAll db [lv] (factsFilter ++ [.cmp .eq kExpr (.col 0 w pk)])) =
            (facts.filter hasMatch).map extendDim := by
          rw [evalFroms_append]
          simp only [evalFroms, evalItem, List.nil_append]
          rw [List.filter_flatMap]
          have hstep1 :
              (evalFroms db [] factsFroms [[]]).flatMap
                (fun lv => ((db dimTable).map fun r => lv ++ [r]).filter
                  (fun lv' => holdsAll db [lv'] (factsFilter ++ [.cmp .eq kExpr (.col 0 w pk)]))) =
              facts.flatMap fun lv => (matchDim (keyOf lv)).map fun r => lv ++ [r] := by
            rw [flatMap_filter']
            apply flatMap_congr_left; intro lv hlv
            have hlv_len : lv.length = w := by
              simpa using evalFroms_width_eq db [] factsFroms 0 [[]] (by simp) lv hlv
            rw [List.filter_map]
            have hff_eq : ∀ r : Row α,
                holdsAll db [lv ++ [r]] (factsFilter ++ [.cmp .eq kExpr (.col 0 w pk)]) =
                (holdsAll db [lv] factsFilter && isTrue (cmpCell .eq (keyOf lv) (r pk))) := by
              intro r
              rw [holdsAll_append, holdsAll_single]
              rw [holdsAll_scoped_append_row db lv r factsFilter (hlv_len ▸ hokFactsFilter)]
              congr 1
              simp only [evalExpr, lookupCol, List.getElem?_cons_zero]
              rw [evalExpr_flat_append_row db lv r [] [] kExpr (hlv_len ▸ hkFlat)]
              rw [← hlv_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            cases hff : holdsAll db [lv] factsFilter with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hnil : ((db dimTable).filter ((fun lv' => holdsAll db [lv'] (factsFilter ++ [.cmp .eq kExpr (.col 0 w pk)])) ∘ fun r => lv ++ [r])) = [] := by
                rw [List.filter_eq_nil_iff]
                intro r _; dsimp only [Function.comp]; rw [hff_eq r, hff]; simp
              rw [hnil]; rfl
            | true =>
              simp only [↓reduceIte]
              congr 1
              apply List.filter_congr; intro r _
              dsimp only [Function.comp]
              rw [hff_eq r, hff, Bool.true_and]
          have hmap_fm : ∀ (l : List (Level α)) (f : Level α → Level α),
              l.map f = l.flatMap fun x => [f x] := by
            intro l f; induction l with | nil => rfl | cons x xs ih => simp [ih]
          rw [hstep1, hmap_fm, flatMap_filter' facts hasMatch]
          apply flatMap_congr_left; intro lv _
          rcases hmatch_le1 (keyOf lv) with hnil | ⟨r, hsing⟩
          · simp [hasMatch, hnil]
          · simp [hasMatch, extendDim, hsing]
        -- Step 2: Characterize `groups'` of the pulled-up query
        have hgroups_pull :
            groupBy (fun lv => evalKeys db [lv] [kExpr]) ((facts.filter hasMatch).map extendDim) =
            ((groupBy (fun lv => [keyOf lv]) facts).filter
              (fun g => match g with | [] => false | x :: _ => hasMatch x)).map
              (List.map extendDim) := by
          rw [groupBy_map]
          have hcongr :
              groupBy (fun x => evalKeys db [extendDim x] [kExpr]) (facts.filter hasMatch) =
              groupBy (fun x => [keyOf x]) (facts.filter hasMatch) := by
            apply groupBy_congr_fun; intro lv hlv
            have hlv_f := (List.mem_filter.mp hlv).1
            have hlv_len := hfacts_len lv hlv_f
            simp only [evalKeys, List.nil_append, extendDim]
            cases hmd : matchDim (keyOf lv) with
            | nil => rfl
            | cons r _ =>
              rw [evalExpr_flat_append_row db lv r [] [] kExpr (hlv_len ▸ hkFlat)]
          rw [hcongr]
          have hkey_det : ∀ x ∈ facts, ∀ y ∈ facts, [keyOf x] = [keyOf y] → hasMatch x = hasMatch y := by
            intro x _ y _ hxy
            cases List.cons.inj hxy with
            | intro hk _ => simp [hasMatch, hk]
          rw [groupBy_filter_of_key_det (fun lv => [keyOf lv]) hasMatch facts hkey_det]
          apply congrArg (List.map (List.map extendDim))
          apply List.filter_congr; intro g _; cases g <;> rfl
        -- Step 3: Characterize `kept` of the original query
        let innerItems := (kExpr, kName) :: aggItems
        have hkept_orig :
            (evalFroms db []
              [.item (.derived (.mk false innerItems factsFroms factsFilter (some [kExpr]) [] 0 none)),
               .item (.table dimTable)] [[]]).filter
              (fun lv => holdsAll db [lv] [joinPred]) =
            ((groupBy (fun lv => [keyOf lv]) facts).filter
              (fun g => match g with | [] => false | x :: _ => hasMatch x)).map
              (fun g =>
                let gRow := evalItems db [g.headD []] g innerItems
                let r := (matchDim (keyOf (g.headD []))).headD nullRow
                [lookupCell gRow, r]) := by
          simp only [evalFroms, evalItem, evalSelect, holdsAll, orderRows_nil, window,
            List.drop_zero, Bool.false_eq_true, ↓reduceIte, Bool.and_true, List.nil_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
          have hkeys_eq : (fun lv => evalKeys db [lv] [kExpr]) = (fun lv => [keyOf lv]) := rfl
          have hmap_fm2 : ∀ (l : List (List (Level α))) (f : List (Level α) → Level α),
              l.map f = l.flatMap fun x => [f x] := by
            intro l f; induction l with | nil => rfl | cons x xs ih => simp [ih]
          rw [hkeys_eq, List.flatMap_map, List.filter_flatMap, hmap_fm2, flatMap_filter']
          apply flatMap_congr_left; intro g hg
          have hg_ne : g ≠ [] := groupBy_nonempty _ _ g hg
          cases hg_eq : g with
          | nil => exact absurd hg_eq hg_ne
          | cons x rest =>
            simp only [Function.comp_def, List.headD_cons, List.filter_map, List.cons_append, List.nil_append]
            let gRow := evalItems db [x] (x :: rest) innerItems
            have hgRow_k : lookupCell gRow kName = keyOf x := by
              simp only [gRow, innerItems, evalItems, lookupCell, List.find?_cons, beq_self_eq_true, ↓reduceIte, keyOf]
              simpa only [kExpr.flatMapCols_id] using
                evalExpr_flatMapCols_fixedGrp (db := db)
                  (p := fun l pos _ => l == 0 && pos < w) (f := Expr.col)
                  (S1 := [x]) (S2 := [x]) (grp1 := []) (grp2 := x :: rest)
                  (fun _ _ _ _ => rfl) kExpr hkFlat
            have hfilt_eq :
                ((db dimTable).filter (fun r => isTrue (evalExpr db [[lookupCell gRow, r]] [] joinPred))) =
                matchDim (keyOf x) := by
              apply List.filter_congr; intro r _
              rw [matchPkFkJoin_eval hjoin (lookupCell gRow) r, hgRow_k]
            rw [hfilt_eq]
            rcases hmatch_le1 (keyOf x) with hnil | ⟨r, hsing⟩
            · simp [hasMatch, hnil]
            · simp [hasMatch, hsing, gRow]
        -- Step 4: Compare `evalSelect` on both sides
        unfold evalSelect
        simp only [List.nil_append]
        rw [hkept_pull, hkept_orig]
        apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
        simp only [hgroups_pull, List.map_map, Function.comp_def]
        apply List.map_congr_left; intro g hg
        have hg_mem : g ∈ groupBy (fun lv => [keyOf lv]) facts := (List.mem_filter.mp hg).1
        have hg_has := (List.mem_filter.mp hg).2
        have hg_ne : g ≠ [] := groupBy_nonempty _ _ g hg_mem
        cases hg_eq : g with
        | nil => exact absurd hg_eq hg_ne
        | cons x rest =>
          subst hg_eq
          simp only [Function.comp, List.map_cons, List.headD_cons] at hg_has ⊢
          rcases hmatch_le1 (keyOf x) with hnil | ⟨r, hsing⟩
          · simp [hasMatch, hnil] at hg_has
          · have hxt : extendDim x = x ++ [r] := by simp [extendDim, hsing]
            have hgx_len : x.length = w :=
              hfacts_len x (groupBy_mem_subset _ _ _ hg_mem x List.mem_cons_self)
            have hheadD : (matchDim (keyOf x)).headD nullRow = r := by simp [hsing]
            rw [hxt, hheadD]
            let gRow := evalItems db [x] (x :: rest) innerItems
            have hgRow_nd : (gRow.map Prod.fst).Nodup := by
              rw [evalItems_map_fst]
              exact hnd
            rw [evalItems_eq, evalItems_eq, List.map_map]
            apply List.map_congr_left; intro item hitem
            simp only [Function.comp]
            congr 1
            have hitem_ok : item.1.flatAll .reject (fun l pos c =>
                l == 0 && ((pos == 0 && (c == kName || aggItems.any (·.2 == c))) || pos == 1)) = true :=
              List.all_eq_true.mp hokOuter item hitem
            have hmap_ext : (x :: rest).map extendDim = (x :: rest).map (· ++ [r]) := by
              apply List.map_congr_left; intro y hy
              have hyk : [keyOf y] = [keyOf x] := by
                have := groupBy_all_same_key (fun lv => [keyOf lv]) facts (x :: rest) hg_mem y hy
                simpa using this
              cases List.cons.inj hyk with
              | intro hyk' _ => simp [extendDim, hyk', hsing]
            rw [← hxt, ← List.map_cons, hmap_ext, hxt]
            -- Apply `evalExpr_flatMapCols_fixedGrp` to `rewriteAggPullup`
            unfold rewriteAggPullup
            refine evalExpr_flatMapCols_fixedGrp (db := db)
              (p := fun l pos c => l == 0 && ((pos == 0 && (c == kName || aggItems.any (·.2 == c))) || pos == 1))
              (S1 := [[lookupCell gRow, r]]) (S2 := [x ++ [r]])
              (grp1 := [[lookupCell gRow, r]]) (grp2 := (x :: rest).map (· ++ [r]))
              ?_ item.1 hitem_ok
            intro l pos c hp
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
            obtain ⟨rfl, ⟨rfl, hcol⟩ | rfl⟩ := hp
            · -- Position 0: column from grouped subquery `g`
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
              rcases hcol with rfl | hagg
              · -- Key column `kName`
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [evalExpr_flat_append_row db x r (x :: rest) ((x :: rest).map (· ++ [r])) kExpr (hgx_len ▸ hkFlat)]
                simp [lookupCol, gRow, innerItems, evalItems, lookupCell]
              · -- Aggregate column `c` from `aggItems`
                by_cases hck : c = kName
                · subst hck
                  simp only [beq_self_eq_true, ↓reduceIte]
                  rw [evalExpr_flat_append_row db x r (x :: rest) ((x :: rest).map (· ++ [r])) kExpr (hgx_len ▸ hkFlat)]
                  simp [lookupCol, gRow, innerItems, evalItems, lookupCell]
                · have hckf : (c == kName) = false := by simp [hck]
                  simp only [hckf, Bool.false_eq_true, ↓reduceIte]
                  simp only [List.any_eq_true, beq_iff_eq] at hagg
                  obtain ⟨p, hp_mem, hp_nm⟩ := hagg
                  cases hf : aggItems.find? (·.2 == c) with
                  | none =>
                    have := List.find?_eq_none.mp hf p hp_mem
                    simp [hp_nm] at this
                  | some qitem =>
                    cases qitem with
                    | mk qae qnm =>
                      dsimp only
                      have hq_mem := List.mem_of_find?_eq_some hf
                      have hq_nm : qnm = c := by simpa using List.find?_some hf
                      have hq_agg : isPullableAgg w qae = true := List.all_eq_true.mp hokAggs (qae, qnm) hq_mem
                      have hlookup : lookupCol [[lookupCell gRow, r]] 0 0 c = evalExpr db [x] (x :: rest) qae := by
                        simp only [lookupCol, List.getElem?_cons_zero]
                        apply lookupCell_nodup_mem hgRow_nd
                        dsimp only [gRow]
                        rw [evalItems_eq]
                        apply List.mem_map.mpr
                        refine ⟨(qae, qnm), List.mem_cons_of_mem _ hq_mem, by simp [hq_nm]⟩
                      rw [hlookup]
                      cases qae with
                      | countStar =>
                        simp [evalExpr]
                      | agg fn arg =>
                        simp only [isPullableAgg] at hq_agg
                        simp only [evalExpr, List.dropLast, List.nil_append, List.map_map, Function.comp_def]
                        congr 1
                        apply List.map_congr_left; intro y hy
                        have hy_len : y.length = w :=
                          hfacts_len y (groupBy_mem_subset _ _ _ hg_mem y hy)
                        exact evalExpr_flat_append_row db y r [] [] arg (hy_len ▸ hq_agg)
                      | _ => cases hq_agg
            · -- Position 1: column from dimension table `dim`
              have h10 : (1 == 0) = false := rfl
              simp only [beq_self_eq_true, Bool.true_and, h10, Bool.false_eq_true, ↓reduceIte,
                evalExpr, lookupCol, List.getElem?_cons_zero, List.getElem?_cons_succ]
              dsimp only [w] at hgx_len
              rw [← hgx_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      · rfl
  · rfl

/-- Soundness of `agg.pullup` under `ValidDb m db`: exact list equality. -/
theorem aggPullup_sound (m : Mapping) (db : Tables α) (hv : ValidDb m db) (q : Query) :
    evalQuery db (aggPullup m q) = evalQuery db q :=
  evalSelect_transformDerived (evalSelect_aggPullupSelect m db hv) q

end AggPullupSound

end CypherLean.Sql
