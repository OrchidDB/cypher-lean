import CypherLean.Optimize.CountDecorrelate

/-!
# Verified Decorrelation of Pattern Comprehensions & Scalar Aggregate Subqueries

Decorrelates correlated scalar aggregate subqueries in the `SELECT` list — including
Cypher pattern comprehensions (`[(p)-[:R]->(x) | expr]`, lowered to
`Expr.sub (SELECT collectList(expr) FROM F WHERE ... GROUP BY ())`) as well as
correlated `COUNT(*)`, `COUNT(x)`, and `COUNT(DISTINCT x)` scalar subqueries — into
a single grouped `LEFT JOIN` with the aggregate's empty-group identity:

```sql
SELECT p.name, CASE WHEN g.__agg IS NULL THEN ARRAY[]::TEXT[] ELSE g.__agg END AS friends
FROM people AS p
LEFT OUTER JOIN (
  SELECT e.src AS __ck0, COALESCE(ARRAY_AGG(t.name), '{}') AS __agg
  FROM links AS e INNER JOIN people AS t ON e.dst = t.id
  GROUP BY e.src
) AS g ON p.id = g.__ck0
```

Main theorems:
- `subqueryDecorrelate_sound`: exact `evalQuery db` preservation (rows, multiplicities, order).
- `subqueryDecorrelate_outputNames`: declared output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-- Empty-group value expression for a decorrelatable aggregate expression,
requiring its argument (if any) to not reference outer level 0. -/
def emptyAggExpr : Expr → Option Expr
  | .countStar => some (.lit (.int 0))
  | .agg .count a => if a.noLevel 0 then some (.lit (.int 0)) else none
  | .agg .countDistinct a => if a.noLevel 0 then some (.lit (.int 0)) else none
  | .agg .collectList a => if a.noLevel 0 then some (.array []) else none
  | _ => none

/-- The grouped derived table before shifting down from level 1 to level 0. -/
def groupedAggPre (aggExpr : Expr) (F : List From) (locals : List Expr) (corr : List Corr) : Select :=
  .mk false (keyItems corr ++ [(aggExpr, "__agg")]) F locals (some (corr.map Corr.innerE)) [] 0 none

/-- The grouped uncorrelated derived table for a scalar aggregate subquery. -/
def groupedAgg (aggExpr : Expr) (F : List From) (locals : List Expr) (corr : List Corr) : Select :=
  (groupedAggPre aggExpr F locals corr).shiftDown 0

/-- Match a decorrelatable correlated scalar aggregate subquery item at index `idx`. -/
def findSubqueryAggItem (p : Nat) : List (Expr × String) →
    Option (List (Expr × String) × String × Expr × Expr × List From × List Expr × List Corr × List (Expr × String))
  | [] => none
  | (e, alias) :: rest =>
    let hit := match e with
      | .sub (.mk false [(aggExpr, _)] F conds (some []) [] 0 none) =>
        match emptyAggExpr aggExpr with
        | some emptyE =>
          if fromsNoLevel 0 F then
            match splitConds p conds with
            | some (locals, corr@(_ :: _)) =>
              some ([], alias, aggExpr, emptyE, F, locals, corr, rest)
            | _ => none
          else none
        | none => none
      | _ => none
    match hit with
    | some res => some res
    | none =>
      (findSubqueryAggItem p rest).map fun (pre, al, ae, ee, F, locs, corr, post) =>
        ((e, alias) :: pre, al, ae, ee, F, locs, corr, post)

/-- One step of scalar-aggregate / pattern-comprehension decorrelation on a top-level `SELECT`. -/
def subqueryDecorrelateStep : Select → Option Select
  | .mk d items froms filter none ord off lim =>
    let p := width froms
    if itemsAllCols none (noColPred 0 p) 0 items && exprsNoCol 0 p filter then
      match findSubqueryAggItem p items with
      | some (pre, alias, aggExpr, emptyE, F, locals, corr, post) =>
        if (keyNames corr.length ++ ["__agg"]).Nodup then
          let g := groupedAgg aggExpr F locals corr
          let repl : Expr := .caseWhen [(.isNull (.col 0 p "__agg"), emptyE)] (.col 0 p "__agg")
          some (.mk d (pre ++ [(repl, alias)] ++ post)
            (froms ++ [.leftJoin [.derived g] (joinOn p corr)])
            filter none ord off lim)
        else none
      | none => none
    else none
  | _ => none

def subqueryDecorrelateIter : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match subqueryDecorrelateStep q with
    | some q' => subqueryDecorrelateIter n q'
    | none => q

/-- Decorrelate pattern comprehensions and correlated scalar aggregate subqueries. -/
def subqueryDecorrelate : Select → Select
  | q@(.mk _ items _ _ _ _ _ _) => subqueryDecorrelateIter items.length q
  | .unionAll names a b => .unionAll names (subqueryDecorrelate a) (subqueryDecorrelate b)

private theorem findSubqueryAggItem_spec {p : Nat} :
    ∀ {items pre post : List (Expr × String)} {alias : String} {aggExpr emptyE : Expr}
      {F : List From} {locals : List Expr} {corr : List Corr},
      findSubqueryAggItem p items = some (pre, alias, aggExpr, emptyE, F, locals, corr, post) →
      ∃ innerAlias conds,
        items = pre ++ [(.sub (.mk false [(aggExpr, innerAlias)] F conds (some []) [] 0 none), alias)] ++ post ∧
        emptyAggExpr aggExpr = some emptyE ∧
        fromsNoLevel 0 F = true ∧
        splitConds p conds = some (locals, corr) ∧
        corr ≠ []
  | [], _, _, _, _, _, _, _, _, h => by simp [findSubqueryAggItem] at h
  | (e, al) :: rest, pre, post, alias, aggExpr, emptyE, F, locals, corr, h => by
    simp only [findSubqueryAggItem] at h
    split at h
    · rename_i heq
      cases h
      cases e with
      | sub q =>
        cases q with
        | mk dq iq Fq cq gq oq offq limq =>
          cases dq with
          | true => simp at heq
          | false =>
            cases iq with
            | nil => simp at heq
            | cons p1 rest1 =>
              cases rest1 with
              | cons _ _ => simp at heq
              | nil =>
                cases gq with
                | none => simp at heq
                | some gs =>
                  cases gs with
                  | cons _ _ => simp at heq
                  | nil =>
                    cases oq with
                    | cons _ _ => simp at heq
                    | nil =>
                      cases offq with
                      | succ _ => simp at heq
                      | zero =>
                        cases limq with
                        | some _ => simp at heq
                        | none =>
                          dsimp only at heq
                          cases hemp : emptyAggExpr p1.1 with
                          | none => simp [hemp] at heq
                          | some ee =>
                            simp only [hemp] at heq
                            split at heq
                            · rename_i hF
                              cases hsc : splitConds p cq with
                              | none => simp [hsc] at heq
                              | some lc =>
                                rcases lc with ⟨locs, cs⟩
                                cases cs with
                                | nil => simp [hsc] at heq
                                | cons c cs' =>
                                  simp only [hsc, Option.some.injEq, Prod.mk.injEq] at heq
                                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
                                  exact ⟨p1.2, cq, by simp, hemp, hF, hsc, by simp⟩
                            · cases heq
        | unionAll _ _ _ => simp at heq
      | _ => simp at heq
    · obtain ⟨⟨pre', al', ae', ee', F', locs', corr', post'⟩, hrec, hmap⟩ := Option.map_eq_some'.mp h
      cases hmap
      obtain ⟨ia, cs, hits, hemp, hF, hsc, hne⟩ := findSubqueryAggItem_spec hrec
      exact ⟨ia, cs, by rw [hits]; simp, hemp, hF, hsc, hne⟩

private theorem subqueryDecorrelateStep_outputNames {q q' : Select}
    (h : subqueryDecorrelateStep q = some q') : q'.outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => simp [subqueryDecorrelateStep] at h
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => simp [subqueryDecorrelateStep] at h
    | none =>
      simp only [subqueryDecorrelateStep] at h
      split at h
      · cases hf : findSubqueryAggItem (width froms) items with
        | none => simp [hf] at h
        | some res =>
          rcases res with ⟨pre, alias, aggExpr, emptyE, F, locals, corr, post⟩
          simp only [hf] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨_, _, hits, _, _, _, _⟩ := findSubqueryAggItem_spec hf
            rw [hits]
            simp [Select.outputNames]
          · cases h
      · cases h

private theorem subqueryDecorrelateIter_outputNames :
    ∀ (n : Nat) (q : Select), (subqueryDecorrelateIter n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold subqueryDecorrelateIter
    cases h : subqueryDecorrelateStep q with
    | none => rfl
    | some q' => rw [subqueryDecorrelateIter_outputNames n q', subqueryDecorrelateStep_outputNames h]

theorem subqueryDecorrelate_outputNames : ∀ q : Select, (subqueryDecorrelate q).outputNames = q.outputNames
  | .mk _ items _ _ _ _ _ _ => subqueryDecorrelateIter_outputNames items.length _
  | .unionAll _ _ _ => rfl

/-! ## Soundness -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Every supported aggregate returns a non-NULL value on any group, and matches `emptyE` on `[]`. -/
private theorem emptyAggExpr_spec (db : Tables α) (S1 S2 : Stack α) {aggExpr emptyE : Expr}
    (h : emptyAggExpr aggExpr = some emptyE) :
    aggExpr.noLevel 0 = true ∧
    (∀ grp : List (Level α), (evalExpr db S1 grp aggExpr).isSome = true) ∧
    (∀ grp2 : List (Level α), evalExpr db S1 [] aggExpr = evalExpr db S2 grp2 emptyE) := by
  cases aggExpr with
  | countStar =>
    simp only [emptyAggExpr, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun _ => rfl, fun _ => ?_⟩
    simp [evalExpr, Scalar.ofLit_zero]
  | agg fn a =>
    cases fn with
    | count =>
      simp only [emptyAggExpr] at h
      split at h
      · rename_i hnl; cases h
        refine ⟨hnl, fun _ => rfl, fun _ => ?_⟩
        simp [evalExpr, aggCells, Scalar.ofLit_zero]
      · cases h
    | countDistinct =>
      simp only [emptyAggExpr] at h
      split at h
      · rename_i hnl; cases h
        refine ⟨hnl, fun _ => rfl, fun _ => ?_⟩
        simp [evalExpr, aggCells, uniqueBy, Scalar.ofLit_zero]
      · cases h
    | collectList =>
      simp only [emptyAggExpr] at h
      split at h
      · rename_i hnl; cases h
        refine ⟨hnl, fun _ => rfl, fun _ => ?_⟩
        simp [evalExpr, aggCells, evalValues]
      · cases h
    | _ => simp [emptyAggExpr] at h
  | _ => simp [emptyAggExpr] at h

/-- Framing: appending one row at position `p = lv.length` does not change expressions that
satisfy `noCol 0 p`. -/
private def AppendPosRel (p : Nat) (_ : Nat) (S1 S2 : Stack α) : Prop :=
  S1.length = S2.length ∧
  (∀ l, l ≠ 0 → S1[l]? = S2[l]?) ∧
  (∀ lv1, S1[0]? = some lv1 → ∃ lv2, S2[0]? = some lv2 ∧
    (lv1 = lv2 ∨ (lv1.length = p ∧ ∃ r, lv2 = lv1 ++ [r])))

private theorem appendPos_spec (db : Tables α) (p : Nat) :
    MapColsSpec db none (noColPred 0 p) Expr.col (AppendPosRel p) where
  push _ S1 S2 lv hR _ := by
    obtain ⟨hlen, hne, h0⟩ := hR
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro l hl
      by_cases hlt : l < S1.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]; exact hne l hl
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    · intro lv1 h1
      cases S1 with
      | nil =>
        cases S2 with
        | nil => simp at h1; subst h1; exact ⟨lv, by simp, .inl rfl⟩
        | cons _ _ => simp at hlen
      | cons a as =>
        cases S2 with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1
          obtain ⟨lv2, h2, hcase⟩ := h0 a rfl
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
          subst h2
          exact ⟨b, by simp, hcase⟩
  onStop _ _ _ _ hst := by simp at hst
  onCol _ S1 S2 _ _ l q c hR _ hok := by
    obtain ⟨hlen, hne, h0⟩ := hR
    simp only [noColPred, decide_eq_true_eq] at hok
    simp only [evalExpr, lookupCol]
    by_cases hl : l = 0
    · subst hl
      cases h1 : S1[0]? with
      | none =>
        have h2 : S2[0]? = none := List.getElem?_eq_none (by rw [← hlen]; exact List.getElem?_eq_none_iff.mp h1)
        simp [h2]
      | some lv1 =>
        obtain ⟨lv2, h2, hcase⟩ := h0 lv1 h1
        rw [h2]
        rcases hcase with rfl | ⟨hp, r, rfl⟩
        · rfl
        · dsimp only
          by_cases hlt : q < p
          · rw [List.getElem?_append_left (by omega)]
          · have hgt : p < q := by omega
            have h1n : lv1[q]? = none := List.getElem?_eq_none (by omega)
            have h2n : (lv1 ++ [r])[q]? = none := List.getElem?_eq_none (by simp; omega)
            rw [h1n, h2n]
    · rw [hne l hl]

private theorem holdsAll_append_row (db : Tables α) {p : Nat} {lv : Level α} (hp : lv.length = p)
    (r : Row α) {fs : List Expr} (hok : exprsNoCol 0 p fs = true) :
    holdsAll db [lv ++ [r]] fs = holdsAll db [lv] fs := by
  have hR : AppendPosRel p 0 [lv] [lv ++ [r]] :=
    ⟨rfl, fun l hl => by cases l with | zero => exact absurd rfl hl | succ _ => rfl,
     fun lv1 h1 => by simp at h1; subst h1; exact ⟨lv ++ [r], rfl, .inr ⟨hp, r, rfl⟩⟩⟩
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
  have hmap := evalValues_mapCols (appendPos_spec db p) hR .nil fs hok
  rw [exprsMapCols_id] at hmap
  rw [hmap]

private theorem evalItems_append_row (db : Tables α) {p : Nat} {lv : Level α} (hp : lv.length = p)
    (r : Row α) {its : List (Expr × String)} (hok : itemsAllCols none (noColPred 0 p) 0 its = true) :
    evalItems db [lv ++ [r]] [lv ++ [r]] its = evalItems db [lv] [lv] its := by
  have hR : AppendPosRel p 0 [lv] [lv ++ [r]] :=
    ⟨rfl, fun l hl => by cases l with | zero => exact absurd rfl hl | succ _ => rfl,
     fun lv1 h1 => by simp at h1; subst h1; exact ⟨lv ++ [r], rfl, .inr ⟨hp, r, rfl⟩⟩⟩
  have hmap := evalItems_mapCols (appendPos_spec db p) hR (.cons hR .nil) its hok
  rw [itemsMapCols_id] at hmap
  exact hmap

private theorem itemsNoLevel_keyItems_only : ∀ (corr : List Corr) (names : List String),
    itemsAllCols none (noLevelPred 0) 0 ((corr.zip names).map fun p => (p.1.innerE, p.2)) = true
  | [], _ => rfl
  | _ :: _, [] => rfl
  | t :: ts, _ :: ns => by
    simp only [List.zip_cons_cons, List.map_cons, itemsAllCols, Corr.innerE, Expr.allCols,
      noLevelPred, bne_self_eq_false, Bool.true_and]
    exact itemsNoLevel_keyItems_only ts ns

private theorem groupedAggPre_noLevel {aggExpr : Expr} {F : List From} {locals : List Expr} {corr : List Corr}
    (ha : aggExpr.noLevel 0 = true) (hF : fromsNoLevel 0 F = true) (hl : exprsNoLevel 0 locals = true) :
    (groupedAggPre aggExpr F locals corr).noLevel 0 = true := by
  have hki : itemsAllCols none (noLevelPred 0) 0 (keyItems corr ++ [(aggExpr, "__agg")]) = true := by
    have h1 := itemsNoLevel_keyItems_only corr (keyNames corr.length)
    have haux : ∀ (a b : List (Expr × String)),
        itemsAllCols none (noLevelPred 0) 0 a = true →
        itemsAllCols none (noLevelPred 0) 0 b = true →
        itemsAllCols none (noLevelPred 0) 0 (a ++ b) = true := by
      intro a b ha' hb'; induction a with
      | nil => exact hb'
      | cons x xs ih =>
        simp only [List.cons_append, itemsAllCols, Bool.and_eq_true] at ha' ⊢
        exact ⟨ha'.1, ih ha'.2⟩
    exact haux _ _ h1 (by simp [itemsAllCols, ha])
  simp [groupedAggPre, Select.noLevel, Select.allCols, hki, hF, hl, exprsNoLevel_innerE]

private theorem evalSelect_groupedAgg (db : Tables α) (lv : Level α) (aggExpr : Expr)
    (F : List From) (locals : List Expr) (corr : List Corr) (hcorr : corr ≠ [])
    (ha : aggExpr.noLevel 0 = true) (hF : fromsNoLevel 0 F = true) (hl : exprsNoLevel 0 locals = true) :
    evalSelect db [] (groupedAgg aggExpr F locals corr) =
      (groupBy (fun c => keyOf lv c corr)
          ((evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) locals)).map fun g =>
        ((corr.zip (keyNames corr.length)).map fun pr => (pr.2, lookupCol [lv, g.headD []] 1 pr.1.qi pr.1.ci)) ++
          [("__agg", evalExpr db [lv, g.headD []] g aggExpr)] := by
  unfold groupedAgg
  have h := evalSelect_shiftDown db (groupedAggPre aggExpr F locals corr) [] [] lv
    (groupedAggPre_noLevel ha hF hl)
  simp only [List.nil_append, List.length_nil] at h
  rw [← h]
  obtain ⟨t, ts, rfl⟩ : ∃ t ts, corr = t :: ts := by
    cases corr with
    | nil => exact absurd rfl hcorr
    | cons t ts => exact ⟨t, ts, rfl⟩
  have hkey : (fun c => evalKeys db ([lv] ++ [c]) ((t :: ts).map Corr.innerE)) = fun c => keyOf lv c (t :: ts) := by
    funext c; rw [evalKeys_innerE]; rfl
  simp only [groupedAggPre, keyItems, evalSelect, List.map_cons, window, orderRows_nil, List.drop_zero,
    Bool.false_eq_true, if_false]
  have hkey' : (fun c => evalKeys db ([lv] ++ [c]) (t.innerE :: ts.map Corr.innerE)) =
      fun c => keyOf lv c (t :: ts) := hkey
  rw [hkey', List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_def]
  rw [evalItems_append, evalItems_keyItems]
  simp [evalItems]

/-- Core single-row lemma: for any outer row `lv` of length `p`, the appended `LEFT JOIN`
produces exactly one row `lv ++ [rn]` whose `"__agg"` column matches `.sub subQ` after
replacing NULL with `emptyE`. -/
private theorem leftJoin_agg_row (db : Tables α) (lv : Level α) (innerAlias : String)
    (aggExpr emptyE : Expr) (F : List From) (conds locals : List Expr) (corr : List Corr)
    (hemp : emptyAggExpr aggExpr = some emptyE)
    (hF : fromsNoLevel 0 F = true)
    (hsplit : splitConds lv.length conds = some (locals, corr))
    (hcorr : corr ≠ [])
    (hnd : (keyNames corr.length ++ ["__agg"]).Nodup) :
    ∃ rn : Row α,
      (let ms := (crossItems db [] [.derived (groupedAgg aggExpr F locals corr)] [lv]).filter
          fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn lv.length corr));
       if ms.isEmpty then [lv ++ [Item.derived (groupedAgg aggExpr F locals corr)].map fun _ => nullRow] else ms) =
        [lv ++ [rn]] ∧
      evalExpr db [lv ++ [rn]] [lv ++ [rn]]
          (.caseWhen [(.isNull (.col 0 lv.length "__agg"), emptyE)] (.col 0 lv.length "__agg")) =
        evalExpr db [lv] [lv] (.sub (.mk false [(aggExpr, innerAlias)] F conds (some []) [] 0 none)) := by
  obtain ⟨ha_nl, ha_some, ha_empty⟩ := emptyAggExpr_spec db [lv, []] [lv ++ [nullRow]] hemp
  obtain ⟨hl, hq, hh⟩ := splitConds_spec (α := α) hsplit
  have hknd : (keyNames corr.length).Nodup := (List.pairwise_append.mp hnd).1
  have hkname : "__agg" ∉ keyNames corr.length := fun hm =>
    (List.pairwise_append.mp hnd).2.2 "__agg" hm "__agg" (List.mem_singleton_self _) rfl
  have hkl : (keyNames corr.length).length = corr.length := by simp [keyNames]
  let M : Level α → Bool := fun c =>
    corr.all (fun t => (lookupCol [lv] 0 t.qo t.co).isSome) && decide (keyOf lv c corr = ovOf lv corr)
  let kept := (evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) locals
  have hold : ((evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) conds) = kept.filter M := by
    rw [List.filter_filter]
    apply List.filter_congr; intro c _
    rw [hh db, Bool.and_comm]; congr 1
    have h1 : (fun t : Corr => isTrue (evalExpr db ([lv] ++ [c]) [] t.eqE)) =
        fun t => eqTrue (lookupCol [lv] 0 t.qo t.co) (lookupCol [lv, c] 1 t.qi t.ci) := by
      funext t; simp only [Corr.eqE, Corr.outerE, Corr.innerE, evalExpr, isTrue_cmp_eq]; rfl
    rw [h1, all_eqTrue]; rfl
  let rowOf : List (Level α) → OutRow α := fun g =>
    ((corr.zip (keyNames corr.length)).map fun pr => (pr.2, lookupCol [lv, g.headD []] 1 pr.1.qi pr.1.ci)) ++
      [("__agg", evalExpr db [lv, g.headD []] g aggExpr)]
  have hcross : crossItems db [] [.derived (groupedAgg aggExpr F locals corr)] [lv] =
      (groupBy (fun c => keyOf lv c corr) kept).map fun g => lv ++ [lookupCell (rowOf g)] := by
    simp only [crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalItem,
      evalSelect_groupedAgg db lv aggExpr F locals corr hcorr ha_nl hF hl, List.map_map]
    rfl
  have hpred : ∀ g : List (Level α),
      isTrue (evalExpr db ([] ++ [lv ++ [lookupCell (rowOf g)]]) [] (joinOn lv.length corr)) = M (g.headD []) := by
    intro g
    rw [List.nil_append, joinOn_eval db lv _ corr hq]
    have hz := zip_lookup (fun t x => eqTrue (lookupCol [lv] 0 t.qo t.co) x)
      (fun t => lookupCol [lv, g.headD []] 1 t.qi t.ci) [("__agg", evalExpr db [lv, g.headD []] g aggExpr)]
      corr (keyNames corr.length) [] (by simp) hknd hkl
    simp only [List.nil_append] at hz
    rw [hz, all_eqTrue]; rfl
  have hms : ((crossItems db [] [.derived (groupedAgg aggExpr F locals corr)] [lv]).filter
        fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn lv.length corr))) =
      ((groupBy (fun c => keyOf lv c corr) kept).filter fun g => M (g.headD [])).map
        fun g => lv ++ [lookupCell (rowOf g)] := by
    rw [hcross, List.filter_map]; congr 1
    apply List.filter_congr; intro g _; exact hpred g
  have hagg_lookup : ∀ g, lookupCell (rowOf g) "__agg" = evalExpr db [lv, g.headD []] g aggExpr := by
    intro g
    rw [lookupCell_append_eq _ _ "__agg"]
    · simp [lookupCell]
    · intro x hx hxn
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
      exact hkname (hxn ▸ (List.of_mem_zip hpr).2)
  have hsub_eval : evalExpr db [lv] [lv] (.sub (.mk false [(aggExpr, innerAlias)] F conds (some []) [] 0 none)) =
      evalExpr db [lv, (kept.filter M).headD []] (kept.filter M) aggExpr := by
    simp only [evalExpr, evalSelect, window, orderRows_nil, List.drop_zero, Bool.false_eq_true,
      if_false, List.map_cons, List.map_nil, evalItems, List.head?_cons, Option.bind_some, hold]
    rfl
  rw [hsub_eval]
  dsimp only
  rw [hms]
  by_cases hall : corr.all (fun t => (lookupCol [lv] 0 t.qo t.co).isSome) = true
  · let K := ovOf lv corr
    have hM : ∀ c, M c = decide (keyOf lv c corr = K) := by intro c; simp [M, hall, K]
    have hgk := groupBy_filter_key (fun c => keyOf lv c corr) K [] kept.length kept (Nat.le_refl _)
    have hfilt : (groupBy (fun c => keyOf lv c corr) kept).filter (fun g => M (g.headD [])) =
        (groupBy (fun c => keyOf lv c corr) kept).filter (fun g => decide (keyOf lv (g.headD []) corr = K)) :=
      List.filter_congr fun g _ => hM _
    have hkeptM : kept.filter M = kept.filter (fun c => decide (keyOf lv c corr = K)) :=
      List.filter_congr fun c _ => hM c
    rw [hfilt, hgk, hkeptM]
    by_cases hY : (kept.filter fun c => decide (keyOf lv c corr = K)).isEmpty = true
    · have hnil : kept.filter (fun c => decide (keyOf lv c corr = K)) = [] := List.isEmpty_iff.mp hY
      simp only [hY, ↓reduceIte, List.map_nil, List.isEmpty_nil, List.map_cons, hnil, List.headD_nil]
      refine ⟨nullRow, rfl, ?_⟩
      simp only [evalExpr, evalArms, caseCell, lookupCol, List.getElem?_cons_zero,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, nullRow, Option.isNone_none,
        isTrue_ofBool, ↓reduceIte]
      have hemp' := (emptyAggExpr_spec db [lv, []] [lv ++ [nullRow]] hemp).2.2 [lv ++ [nullRow]]
      exact hemp'.symm
    · simp only [hY, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.isEmpty_cons]
      let g := kept.filter fun c => decide (keyOf lv c corr = K)
      refine ⟨lookupCell (rowOf g), rfl, ?_⟩
      have hval_some := (emptyAggExpr_spec db [lv, g.headD []] [lv ++ [lookupCell (rowOf g)]] hemp).2.1 g
      cases hval : evalExpr db [lv, g.headD []] g aggExpr with
      | none =>
        change (evalExpr db [lv, g.headD []] g aggExpr).isSome = true at hval_some
        rw [hval] at hval_some; cases hval_some
      | some v =>
        simp only [evalExpr, evalArms, caseCell, lookupCol, List.getElem?_cons_zero,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hagg_lookup g, hval,
          Option.isNone_some, isTrue_ofBool, Bool.false_eq_true, ↓reduceIte]
  · have hM : ∀ c, M c = false := by intro c; simp [M, hall]
    have hfilt : (groupBy (fun c => keyOf lv c corr) kept).filter (fun g => M (g.headD [])) = [] :=
      List.filter_eq_nil_iff.mpr fun g _ => by simp [hM]
    have hkeptM : kept.filter M = [] := List.filter_eq_nil_iff.mpr fun c _ => by simp [hM]
    rw [hfilt, hkeptM]
    simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte, List.map_cons, List.headD_nil]
    refine ⟨nullRow, rfl, ?_⟩
    simp only [evalExpr, evalArms, caseCell, lookupCol, List.getElem?_cons_zero,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, nullRow, Option.isNone_none,
      isTrue_ofBool, ↓reduceIte]
    have hemp' := (emptyAggExpr_spec db [lv, []] [lv ++ [nullRow]] hemp).2.2 [lv ++ [nullRow]]
    exact hemp'.symm

private theorem itemsAllCols_append {stop : Option Nat} {p : Nat → Nat → String → Bool} {d : Nat}
    {a b : List (Expr × String)} :
    itemsAllCols stop p d (a ++ b) = (itemsAllCols stop p d a && itemsAllCols stop p d b) := by
  induction a with
  | nil => simp [itemsAllCols]
  | cons x xs ih => simp [itemsAllCols, ih, Bool.and_assoc]

/-- Core soundness of one step of `subqueryDecorrelate`. -/
theorem subqueryDecorrelateStep_sound (db : Tables α) {q q' : Select}
    (h : subqueryDecorrelateStep q = some q') :
    evalSelect db [] q' = evalSelect db [] q := by
  cases q with
  | unionAll _ _ _ => simp [subqueryDecorrelateStep] at h
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => simp [subqueryDecorrelateStep] at h
    | none =>
      simp only [subqueryDecorrelateStep] at h
      split at h
      · rename_i hnoc
        simp only [Bool.and_eq_true] at hnoc
        obtain ⟨hnoc_items, hnoc_filt⟩ := hnoc
        cases hf : findSubqueryAggItem (width froms) items with
        | none => simp [hf] at h
        | some res =>
          rcases res with ⟨pre, alias, aggExpr, emptyE, F, locals, corr, post⟩
          simp only [hf] at h
          split at h
          · rename_i hnd
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨innerAlias, conds, hits, hemp, hF, hsplit, hcorr⟩ := findSubqueryAggItem_spec hf
            rw [hits] at hnoc_items ⊢
            simp only [itemsAllCols_append, itemsAllCols, Bool.and_eq_true] at hnoc_items
            obtain ⟨⟨hnoc_pre, _⟩, hnoc_post⟩ := hnoc_items
            let p := width froms
            let g := groupedAgg aggExpr F locals corr
            let repl : Expr := .caseWhen [(.isNull (.col 0 p "__agg"), emptyE)] (.col 0 p "__agg")
            unfold evalSelect
            apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
            rw [evalFroms_append, List.map_map, List.map_map]
            have hpre_len : ∀ lv ∈ evalFroms db [] froms [[]], lv.length = p := by
              intro lv hlv
              obtain ⟨a, ha, ext, rfl, hext⟩ := evalFroms_prefix_acc db [] froms [[]] lv hlv
              simp only [List.mem_singleton] at ha; subst ha; simp [p, hext]
            have hgo : ∀ xs : List (Level α), (∀ lv ∈ xs, lv.length = p) →
                (((evalFroms db [] [.leftJoin [.derived g] (joinOn p corr)] xs).filter fun lv =>
                  holdsAll db ([] ++ [lv]) filter).map fun lv =>
                    evalItems db ([] ++ [lv]) [lv] (pre ++ [(repl, alias)] ++ post)) =
                ((xs.filter fun lv => holdsAll db ([] ++ [lv]) filter).map fun lv =>
                  evalItems db ([] ++ [lv]) [lv]
                    (pre ++ [(.sub (.mk false [(aggExpr, innerAlias)] F conds (some []) [] 0 none), alias)] ++ post)) := by
              intro xs hxs
              induction xs with
              | nil => simp [evalFroms]
              | cons lv rest ih =>
                have hlv_len : lv.length = p := hxs lv (List.mem_cons_self ..)
                have hih := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
                simp only [evalFroms, List.flatMap_cons] at hih ⊢
                rw [List.filter_append, List.map_append, hih]
                obtain ⟨rn, hlj, hagg_eq⟩ := leftJoin_agg_row db lv innerAlias aggExpr emptyE F conds locals corr
                  hemp hF (hlv_len.symm ▸ hsplit) hcorr hnd
                have hlj' : (if ((crossItems db [] [.derived g] [lv]).filter
                      fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn p corr))).isEmpty
                    then [lv ++ [Item.derived g].map fun _ => nullRow]
                    else (crossItems db [] [.derived g] [lv]).filter
                      fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn p corr))) = [lv ++ [rn]] := by
                  simpa only [hlv_len, g] using hlj
                rw [hlj']
                simp only [List.filter_cons, List.filter_nil, List.nil_append, List.map_cons, List.map_nil]
                have hfilt_eq : holdsAll db [lv ++ [rn]] filter = holdsAll db [lv] filter :=
                  holdsAll_append_row db hlv_len rn hnoc_filt
                rw [hfilt_eq]
                cases holdsAll db [lv] filter with
                | false => simp
                | true =>
                  simp only [↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                  congr 1
                  rw [evalItems_append, evalItems_append, evalItems_append, evalItems_append,
                      evalItems_append_row db hlv_len rn hnoc_pre,
                      evalItems_append_row db hlv_len rn hnoc_post]
                  congr 2
                  simp only [evalItems, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
                  simpa only [hlv_len, repl] using hagg_eq
            exact hgo (evalFroms db [] froms [[]]) hpre_len
          · cases h
      · cases h

private theorem subqueryDecorrelateIter_sound (db : Tables α) :
    ∀ (n : Nat) (q : Select), evalSelect db [] (subqueryDecorrelateIter n q) = evalSelect db [] q
  | 0, _ => rfl
  | n + 1, q => by
    unfold subqueryDecorrelateIter
    cases h : subqueryDecorrelateStep q with
    | none => rfl
    | some q' => rw [subqueryDecorrelateIter_sound db n q', subqueryDecorrelateStep_sound db h]

/-- **`subqueryDecorrelate_sound`**: decorrelating pattern comprehensions and correlated
scalar aggregate subqueries preserves `evalQuery db` row-for-row. -/
theorem subqueryDecorrelate_sound (db : Tables α) :
    ∀ (q : Query), evalQuery db (subqueryDecorrelate q) = evalQuery db q
  | .mk _ items _ _ _ _ _ _ => subqueryDecorrelateIter_sound db items.length _
  | .unionAll names a b => by
    simp only [subqueryDecorrelate, evalQuery, evalSelect]
    have ha := subqueryDecorrelate_sound db a
    have hb := subqueryDecorrelate_sound db b
    simp only [evalQuery] at ha hb
    rw [ha, hb]

end Soundness

end CypherLean.Sql

