import CypherLean.Optimize.Passes
import CypherLean.Optimize.ExistsSemijoin

/-!
# Recursive `EXISTS` as deduplicated reachability

`WHERE EXISTS { MATCH (a)-[:R*1..]->(c) WHERE c = b }` lowers to an `EXISTS`
subquery over one unbounded trail (`Item.recTrail`) whose `WHERE` reads only
the trail's target key. Such a subquery asks only whether a key is reachable.
Enumerating every edge-distinct trail is exponential in the worst case, while
deduplicated reachability (`Item.reach`, `WITH RECURSIVE ... UNION`) stops once
no new key appears.

`reachExists m` makes that replacement when:
- the trail starts at depth one, has no prior relationship history and no
  pushed-down key filters;
- the subquery is ungrouped, has offset zero and does not force `LIMIT 0`;
- its `WHERE` reads the trail row only through `"t." ++ c` for target key
  columns `c` (`exprsAllCols` with `onlyColsPred`);
- the edge table and its id columns are declared by an edge mapping, so on a
  `ValidDb` an edge id determines its row (`hIdNear_of_validDb`).

Main theorems:
- `exists_evalRecTrail_iff_evalReach`: for any property of the target key,
  some trail of length at least one satisfies it iff some reachable key does
  (from `exists_trail_iff_reachable`).
- `reachExists_sound`: `evalQuery db (reachExists m q) = evalQuery db q` on
  every `ValidDb m db`.
-/

namespace CypherLean.Sql

open CypherLean Optimize

set_option linter.unusedSectionVars false

/-! ## The pass -/

/-- `et` is the table of an edge mapping whose id columns are `eid`. -/
def edgeIdDeclared (m : Mapping) (et : String) (eid : List String) : Bool :=
  m.edges.any fun em => em.table == et && em.id == eid

/-- Replace an `EXISTS` subquery over one depth-one unbounded trail that reads
only the trail's target key with a first-witness subquery over `Item.reach`.
`lvl` is the query level of the subquery's own FROM items. -/
def reachExistsSub (m : Mapping) (lvl : Nat) (q : Select) : Select :=
  match q with
  | .mk _ _ [.item (.recTrail et near far eid tt tk _ minD sk _ prior kf)] filter none _ off lim =>
    if minD == 1 && prior.isEmpty && kf.isEmpty && off == 0 && lim != some 0 &&
        edgeIdDeclared m et eid &&
        exprsAllCols (some lvl) (onlyColsPred lvl 0 (tk.map ("t." ++ ·))) (lvl + 1) filter then
      .mk false [(.lit (.int 1), "one")] [.item (.reach et near far tt tk sk)] filter none [] 0 (some 1)
    else q
  | _ => q

/-- Rewrite the `EXISTS` subqueries of a predicate evaluated at a stack of length `lvl`. -/
def reachExistsExpr (m : Mapping) (lvl : Nat) : Expr → Expr
  | .exists q => .exists (reachExistsSub m lvl q)
  | .and a b => .and (reachExistsExpr m lvl a) (reachExistsExpr m lvl b)
  | .or a b => .or (reachExistsExpr m lvl a) (reachExistsExpr m lvl b)
  | .not a => .not (reachExistsExpr m lvl a)
  | e => e

/-- Rewrite the `WHERE` predicates of one `SELECT` at query level `lvl`. -/
def reachExistsSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (reachExistsExpr m (lvl + 1))) grp ord off lim
  | q => q

/-- **Recursive `EXISTS` reachability**, applied bottom-up through the whole query. -/
def reachExists (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (reachExistsSelect m) 0

theorem reachExists_outputNames (m : Mapping) (q : Query) :
    (reachExists m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ q => by cases q <;> rfl) 0 q

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ## Trails and reachability agree on every key property -/

private theorem tAppend_inj {x c : String} (h : ("t." ++ x == "t." ++ c) = true) : x = c := by
  have h' : "t." ++ x = "t." ++ c := by simpa using h
  have hd := congrArg String.data h'
  simp only [String.data_append, List.append_cancel_left_eq] at hd
  exact String.ext hd

private theorem reachRow_map (f : String → Option α) :
    ∀ (l : List String) (c : String), c ∈ l →
      (match (l.zip (l.map f)).find? (fun p => "t." ++ p.1 == "t." ++ c) with
        | some p => p.2
        | none => none) = f c
  | [], _, h => by cases h
  | x :: xs, c, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    cases hx : ("t." ++ x == "t." ++ c) with
    | true => rw [tAppend_inj hx]
    | false =>
      have hne : x ≠ c := fun heq => by subst heq; simp at hx
      have hc : c ∈ xs := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hne
        · exact h'
      exact reachRow_map f xs c hc

/-- A reached key reproduces the target key columns of a trail row. -/
theorem reachRow_taggedKey (tk : List String) (r : Row α) :
    ∀ c ∈ tk, reachRow tk (taggedKey tk r) ("t." ++ c) = r ("t." ++ c) :=
  fun c hc => reachRow_map (fun c => r ("t." ++ c)) tk c hc

/-- **Trail existence as reachability**: when an edge id determines its `near`
key, some trail of length at least one from `src` satisfies a property of its
target key iff some key in the deduplicated reachability set does. -/
theorem exists_evalRecTrail_iff_evalReach (edges targets : List (Row α))
    (near far eid tk : List String)
    (hIdNear : ∀ er₁ ∈ edges, ∀ er₂ ∈ edges,
      eid.map er₁ = eid.map er₂ → near.map er₁ = near.map er₂)
    (src : List (Option α)) (srcRow : OutRow α) (P : Row α → Bool)
    (hP : ∀ r₁ r₂ : Row α, (∀ c ∈ tk, r₁ ("t." ++ c) = r₂ ("t." ++ c)) → P r₁ = P r₂) :
    (evalRecTrail edges targets near far eid tk 1 src srcRow []).any P =
      (evalReach edges targets near far tk src).any P := by
  unfold evalRecTrail evalReach
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨r, ⟨k, hk, hr⟩, hPr⟩
      simp only [List.mem_range'_1] at hk
      cases k with
      | zero => omega
      | succ k' =>
        have hreach := (exists_trail_iff_reachable edges targets near far eid tk hIdNear src
          (taggedKey tk r)).mp ⟨k' + 1, r, by omega, hr, rfl⟩
        refine ⟨reachRow tk (taggedKey tk r), ⟨taggedKey tk r, hreach, rfl⟩, ?_⟩
        rw [hP _ r (reachRow_taggedKey tk r)]
        exact hPr
    · rintro ⟨_, ⟨key, hkey, rfl⟩, hPr⟩
      obtain ⟨k, r, hk1, hr, hkr⟩ :=
        (exists_trail_iff_reachable edges targets near far eid tk hIdNear src key).mpr hkey
      have hle : k ≤ edges.length := by
        refine Nat.le_of_not_lt fun hgt => ?_
        have hav : availEdges edges eid [] = edges.length := by
          unfold availEdges
          rw [List.filter_eq_self.mpr (fun _ _ => by simp)]
        rw [recTrailStep_gt_avail edges targets near far eid tk k src [] (by omega)] at hr
        cases hr
      refine ⟨r, ⟨k, by simp only [List.mem_range'_1]; omega, ?_⟩, ?_⟩
      · cases k with
        | zero => omega
        | succ k' => exact hr
      · subst hkr
        rw [← hP _ r (reachRow_taggedKey tk r)]
        exact hPr

/-- On a valid database, a declared edge id determines the edge's row, and so its `near` key. -/
theorem hIdNear_of_validDb {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {et : String} {eid : List String} (h : edgeIdDeclared m et eid = true) (near : List String) :
    ∀ er₁ ∈ db et, ∀ er₂ ∈ db et, eid.map er₁ = eid.map er₂ → near.map er₁ = near.map er₂ := by
  intro er₁ h₁ er₂ h₂ heq
  obtain ⟨em, hem, hdecl⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hdecl
  obtain ⟨rfl, rfl⟩ := hdecl
  rw [pairwise_unique (hv.2 em hem).2.1 h₁ h₂ (fun h' => h' heq) (fun h' => h' heq.symm)]

/-! ## Emptiness of single-item subqueries -/

private theorem isEmpty_single (db : Tables α) (S : Stack α) (items : List (Expr × String))
    (it : Item) (filter : List Expr) :
    (evalSelect db S (.mk false items [.item it] filter none [] 0 (some 1))).isEmpty =
      !(evalItem db S [] it).any fun r => holdsAll db (S ++ [[r]]) filter := by
  simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
    List.map_map]
  generalize evalItem db S [] it = rows
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, Function.comp_apply, List.any_cons]
    cases holdsAll db (S ++ [[r]]) filter
    · simpa using ih
    · simp

/-- `holdsAll` reads a single-row level only through the allowed columns. -/
private theorem holdsAll_agree (db : Tables α) (S : Stack α) (allowed : List String)
    (filter : List Expr)
    (hfilter : exprsAllCols (some S.length) (onlyColsPred S.length 0 allowed) (S.length + 1) filter = true)
    (r₁ r₂ : Row α) (hr : ∀ c ∈ allowed, r₁ c = r₂ c) :
    holdsAll db (S ++ [[r₁]]) filter = holdsAll db (S ++ [[r₂]]) filter := by
  have hlv : LevelAgreeAt 0 allowed [r₁] [r₂] :=
    ⟨rfl, fun p hp => by
      cases p with
      | zero => exact absurd rfl hp
      | succ p => rfl,
     fun r h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨r₂, rfl, hr⟩⟩
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
  have heq := evalValues_mapCols (stackAgreeAt_spec db S.length 0 allowed)
    (stackAgreeAt_snoc S hlv) .nil filter hfilter
  rw [exprsMapCols_id] at heq
  rw [heq]

/-- **Core rewrite:** the replaced subquery has a witness iff the original does. -/
theorem evalSelect_reachExistsSub_isEmpty {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (q : Select) :
    (evalSelect db S (reachExistsSub m S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  unfold reachExistsSub
  split
  · rename_i d items et near far eid tt tk tc minD sk sc prior kf filter ord off lim
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.isEmpty_iff] at hcond
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hlim⟩, hdecl⟩, hfilter⟩ := hcond
      rw [← evalSelect_isEmpty_simplifyExistsSub db S
        (.mk d items [.item (.recTrail et near far eid tt tk tc 1 sk sc [] [])] filter none ord 0 lim)]
      have hsimp : simplifyExistsSub
          (.mk d items [.item (.recTrail et near far eid tt tk tc 1 sk sc [] [])] filter none ord 0 lim) =
          .mk false items [.item (.recTrail et near far eid tt tk tc 1 sk sc [] [])] filter none [] 0 (some 1) := by
        cases lim with
        | none => rfl
        | some n => cases n with
          | zero => exact absurd rfl hlim
          | succ _ => rfl
      rw [hsimp, isEmpty_single, isEmpty_single]
      congr 1
      simp only [evalItem, evalValueLists, evalKeyFilters, evalRecTrailKeyFiltered,
        List.isEmpty_nil, ↓reduceIte]
      exact (exists_evalRecTrail_iff_evalReach (db et) (db tt) near far eid tk
        (hIdNear_of_validDb hv hdecl near) _ _ _
        (fun r₁ r₂ hr => holdsAll_agree db S _ filter hfilter r₁ r₂ (by
          intro c hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hr c' hc'))).symm
    · rfl
  · rfl

theorem evalExpr_reachExistsExpr {m : Mapping} {db : Tables α} (hv : ValidDb m db) (S : Stack α) :
    ∀ e : Expr, evalExpr db S [] (reachExistsExpr m S.length e) = evalExpr db S [] e
  | .exists q => by
    simp only [reachExistsExpr, evalExpr, evalSelect_reachExistsSub_isEmpty hv]
  | .and a b => by
    simp only [reachExistsExpr, evalExpr, evalExpr_reachExistsExpr hv S a,
      evalExpr_reachExistsExpr hv S b]
  | .or a b => by
    simp only [reachExistsExpr, evalExpr, evalExpr_reachExistsExpr hv S a,
      evalExpr_reachExistsExpr hv S b]
  | .not a => by
    simp only [reachExistsExpr, evalExpr, evalExpr_reachExistsExpr hv S a]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ => rfl

private theorem holdsAll_reachExists {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) : ∀ fs : List Expr,
      holdsAll db S (fs.map (reachExistsExpr m S.length)) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr_reachExistsExpr hv, holdsAll_reachExists hv S rest]

theorem evalSelect_reachExistsSelect {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) : ∀ q : Select, evalSelect db S (reachExistsSelect m S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [reachExistsSelect]
    unfold evalSelect
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (reachExistsExpr m (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen]
      exact holdsAll_reachExists hv (S ++ [lv]) filter
    rw [hfilt]
  | .unionAll _ _ _ => rfl

/-- **`reachExists_sound`**: answering recursive `EXISTS` subqueries by
deduplicated reachability preserves `evalQuery db` (rows, multiplicities and
order) on every valid database. -/
theorem reachExists_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (reachExists m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => evalSelect_reachExistsSelect hv S q) [] q

end Soundness

/-! ## Checked wrapper matching `Pipeline.lean` -/

/-- Reachability for recursive `EXISTS`, kept only when it passes `checkOutput m`. -/
def reachExistsChecked (m : Mapping) (q : Query) : Query :=
  checkedQuery m q (reachExists m q)

theorem reachExistsChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (q : Query) :
    evalQuery db (reachExistsChecked m q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (reachExists_sound hv q)

theorem reachExistsChecked_outputNames (m : Mapping) (q : Query) :
    (reachExistsChecked m q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (reachExists_outputNames m q)

theorem ResultContract_reachExistsChecked {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (reachExistsChecked m q) :=
  ResultContract_checkedQuery h

end CypherLean.Sql
