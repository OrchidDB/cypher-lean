import CypherLean.Optimize.BoolNullSimplify

/-!
# Range Interval Merging, Inequality Transitivity, Full Outer Join Simplification, and 3VL `NOT IN`

Four verified SQL optimization components in `namespace CypherLean.Sql`:

1. **`mergeOrRanges` / `mergeOrRangesQuery` (`expr.range-merge`):**
   Full `OR` interval-union merging over integer bounds (e.g.
   `(x > 1 AND x < 5) OR (x >= 4 AND x < 10) → x > 1 AND x < 10`,
   `x > 5 OR x > 3 → x > 3`, `x < 3 OR x < 5 → x < 5`) and normalized
   deduplication of `OR`-of-equalities (`x = c1 OR c2 = x OR x = c1 → x = c1 OR x = c2`).
   Proved sound under `IntRangeLaws α` (`mergeOrRanges_sound`, `mergeOrRangesQuery_sound`).

2. **`ineqTransitiveClosure` (`expr.transitive-pred`):**
   Inequality transitivity closure over `WHERE` conjuncts deriving implied bounds
   from `<` / `≤` / `>` / `≥` chains (`a < b ∧ b < c ⇒ a < c`,
   `a ≤ b ∧ b ≤ c ⇒ a ≤ c`, `a < b ∧ b ≤ c ⇒ a < c`, `a ≤ b ∧ b < c ⇒ a < c`,
   including column-to-literal bounds `a < 5` from `a < b ∧ b ≤ 5`) plus
   contradiction detection (`a < b ∧ b < a → FALSE`).
   Proved sound under `IntRangeLaws α` (`ineqTransitiveClosure_sound`).

3. **`evalFullOuterJoin` / `simplifyFullOuterJoin` (`join.full-to-left`):**
   Relational bag-semantics model of `FULL OUTER JOIN`, `LEFT OUTER JOIN`,
   `RIGHT OUTER JOIN`, and `INNER JOIN`, with unconditionally proved rewrites:
   - `fullToLeft_sound`: outer filter rejecting NULLs on left columns lowers
     `FULL OUTER JOIN` to `LEFT OUTER JOIN`.
   - `fullToRight_sound`: outer filter rejecting NULLs on right columns lowers
     `FULL OUTER JOIN` to `RIGHT OUTER JOIN`.
   - `fullToInner_sound`: outer filter rejecting NULLs on both sides lowers
     `FULL OUTER JOIN` to `INNER JOIN`.

4. **`evalNotIn` (`subq.any-all`):**
   Exact SQL 3-valued logic model of `NOT IN` / `<> ALL` with proofs of
   `notIn_empty_true`, `notIn_eq_notExists_of_nonNull`, `notIn_null_poison`,
   and `notIn_nullSafe_antiJoin`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Integer-Comparison Order Laws -/

/-- Order laws for `Scalar.compare` extending `RangeOrderLaws α` with comparability
uniformity across integer literals, antisymmetry (`compare_swap`), and strict
irreflexivity (`compare_irrefl`). -/
structure IntRangeLaws (α : Type) [Scalar α] : Prop where
  rangeOrder : RangeOrderLaws α
  compare_int_defined : ∀ (v : α) (i j : Int) (ki kj : α),
    Scalar.ofLit (.int i) = some ki → Scalar.ofLit (.int j) = some kj →
    (Scalar.compare v ki).isSome → (Scalar.compare v kj).isSome
  compare_swap : ∀ (x y : α) (o : Ordering),
    Scalar.compare x y = some o → Scalar.compare y x = some o.swap
  compare_irrefl : ∀ (x : α), Scalar.compare x x ≠ some .lt

/-! ## Shared 3VL Helpers -/

section T1e3VL
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem t1eTruthOf_boolCell (b : Option Bool) :
    truthOf (boolCell (α := α) b) = b := by
  cases b <;> simp [boolCell, truthOf, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem t1eTruthOf_ofBool (b : Bool) :
    truthOf (some (Scalar.ofBool b : α)) = some b := by
  simp [truthOf, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem t1eBoolCell_truthOf_of_isBool {x : Option α}
    (h : x = none ∨ ∃ b, x = some (Scalar.ofBool b)) :
    boolCell (truthOf x) = x := by
  rcases h with rfl | ⟨b, rfl⟩
  · rfl
  · simp [boolCell, truthOf, Scalar.truth_ofBool]

private theorem t1eOr3_comm (a b : Option Bool) : or3 a b = or3 b a := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem t1eOr3_assoc (a b c : Option Bool) : or3 (or3 a b) c = or3 a (or3 b c) := by
  cases a with
  | none => cases b with
    | none => cases c with | none => rfl | some z => cases z <;> rfl
    | some y => cases y <;> cases c with | none => rfl | some z => cases z <;> rfl
  | some x => cases x <;> cases b with
    | none => cases c with | none => rfl | some z => cases z <;> rfl
    | some y => cases y <;> cases c with | none => rfl | some z => cases z <;> rfl

private theorem t1eOr3_idem (a : Option Bool) : or3 a a = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem t1eOr3_false_left (a : Option Bool) : or3 (some false) a = a := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem t1eOr3_false_right (a : Option Bool) : or3 a (some false) = a := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem t1eNot3_or3 (a b : Option Bool) : not3 (or3 a b) = and3 (not3 a) (not3 b) := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

end T1e3VL

/-! ## 1. `expr.range-merge`: Full `OR` Interval-Union Merging -/

/-- Lower bound on an expression `x`: `none` = unbounded below,
`some (c, true)` = `x >= c`, `some (c, false)` = `x > c`. -/
private abbrev T1eLower := Option (Int × Bool)

/-- Upper bound on an expression `x`: `none` = unbounded above,
`some (c, true)` = `x <= c`, `some (c, false)` = `x < c`. -/
private abbrev T1eUpper := Option (Int × Bool)

/-- An integer range interval `(lo, hi)`. -/
private structure T1eInterval where
  lo : T1eLower
  hi : T1eUpper

private def T1eInterval.nonTrivial (iv : T1eInterval) : Bool :=
  iv.lo.isSome || iv.hi.isSome

private def T1eInterval.toExpr (x : Expr) (iv : T1eInterval) : Option Expr :=
  match iv.lo, iv.hi with
  | some (a, la), some (b, hb) =>
    some (.and (.cmp (if la then .ge else .gt) x (.lit (.int a)))
               (.cmp (if hb then .le else .lt) x (.lit (.int b))))
  | some (a, la), none =>
    some (.cmp (if la then .ge else .gt) x (.lit (.int a)))
  | none, some (b, hb) =>
    some (.cmp (if hb then .le else .lt) x (.lit (.int b)))
  | none, none => none

private def t1eParseSingleBound : Expr → Option (Expr × T1eInterval)
  | .cmp .gt x (.lit (.int c)) => some (x, ⟨some (c, false), none⟩)
  | .cmp .ge x (.lit (.int c)) => some (x, ⟨some (c, true), none⟩)
  | .cmp .lt x (.lit (.int c)) => some (x, ⟨none, some (c, false)⟩)
  | .cmp .le x (.lit (.int c)) => some (x, ⟨none, some (c, true)⟩)
  | _ => none

private def t1eParseInterval : Expr → Option (Expr × T1eInterval)
  | .and a b =>
    match t1eParseSingleBound a, t1eParseSingleBound b with
    | some (x1, ⟨some lo, none⟩), some (x2, ⟨none, some hi⟩) =>
      if exprSynEq x1 x2 then some (x1, ⟨some lo, some hi⟩) else none
    | some (x1, ⟨none, some hi⟩), some (x2, ⟨some lo, none⟩) =>
      if exprSynEq x1 x2 then some (x1, ⟨some lo, some hi⟩) else none
    | _, _ => none
  | e => t1eParseSingleBound e

private def t1eMinLo : T1eLower → T1eLower → T1eLower
  | none, _ => none
  | _, none => none
  | some (a1, la1), some (a2, la2) =>
    if a1 < a2 then some (a1, la1)
    else if a2 < a1 then some (a2, la2)
    else some (a1, la1 || la2)

private def t1eMaxHi : T1eUpper → T1eUpper → T1eUpper
  | none, _ => none
  | _, none => none
  | some (b1, hb1), some (b2, hb2) =>
    if b1 > b2 then some (b1, hb1)
    else if b2 > b1 then some (b2, hb2)
    else some (b1, hb1 || hb2)

private def t1eBoundsOverlap : T1eLower → T1eUpper → Bool
  | none, _ => true
  | _, none => true
  | some (a, la), some (b, hb) => decide (a < b ∨ (a = b ∧ (la || hb)))

private def t1eMergeIntervals (iv1 iv2 : T1eInterval) : Option T1eInterval :=
  if t1eBoundsOverlap iv1.lo iv2.hi && t1eBoundsOverlap iv2.lo iv1.hi then
    let merged : T1eInterval := ⟨t1eMinLo iv1.lo iv2.lo, t1eMaxHi iv1.hi iv2.hi⟩
    if merged.nonTrivial then some merged else none
  else none

private def t1eMergePair (e1 e2 : Expr) : Option Expr :=
  if exprSynEq e1 e2 && e1.isBoolValued then
    some e1
  else
    match t1eParseInterval e1, t1eParseInterval e2 with
    | some (x1, iv1), some (x2, iv2) =>
      if exprSynEq x1 x2 then
        (t1eMergeIntervals iv1 iv2).bind (·.toExpr x1)
      else none
    | _, _ => none

private def t1eNormDisjunct : Expr → Expr
  | .cmp .eq (.lit v) x => .cmp .eq x (.lit v)
  | e => e

private def t1eFlattenOr : Expr → List Expr
  | .or a b => t1eFlattenOr a ++ t1eFlattenOr b
  | e => [t1eNormDisjunct e]

private def t1eInsertDisjunct (d : Expr) : List Expr → List Expr
  | [] => [d]
  | x :: xs =>
    match t1eMergePair d x with
    | some m => t1eInsertDisjunct m xs
    | none => x :: t1eInsertDisjunct d xs

private def t1eMergeDisjuncts : List Expr → List Expr
  | [] => []
  | d :: ds => t1eInsertDisjunct d (t1eMergeDisjuncts ds)

private def t1eRebuildOr : List Expr → Expr
  | [] => .lit (.bool false)
  | [e] => e
  | e :: rest => .or e (t1eRebuildOr rest)

/-- `expr.range-merge`: merge overlapping/touching integer range intervals across `OR`
and normalize/deduplicate `OR`-of-equalities (`x = c1 OR c2 = x OR x = c1`). -/
def mergeOrRanges : Expr → Expr
  | .or a b =>
    let merged := t1eMergeDisjuncts (t1eFlattenOr (.or a b))
    match merged with
    | [] => .or a b
    | [single] => if single.isBoolValued then single else .or a b
    | x :: y :: rest => t1eRebuildOr (x :: y :: rest)
  | e => e

mutual
private def t1eMapExpr (f : Expr → Expr) : Expr → Expr
  | .col l p c => f (.col l p c)
  | .lit v => f (.lit v)
  | .countStar => f .countStar
  | .cmp op a b => f (.cmp op (t1eMapExpr f a) (t1eMapExpr f b))
  | .arith op a b => f (.arith op (t1eMapExpr f a) (t1eMapExpr f b))
  | .and a b => f (.and (t1eMapExpr f a) (t1eMapExpr f b))
  | .or a b => f (.or (t1eMapExpr f a) (t1eMapExpr f b))
  | .not a => f (.not (t1eMapExpr f a))
  | .isNull a => f (.isNull (t1eMapExpr f a))
  | .isNotNull a => f (.isNotNull (t1eMapExpr f a))
  | .caseWhen arms d => f (.caseWhen (t1eMapArms f arms) (t1eMapExpr f d))
  | .size a => f (.size (t1eMapExpr f a))
  | .abs a => f (.abs (t1eMapExpr f a))
  | .strPred op a b => f (.strPred op (t1eMapExpr f a) (t1eMapExpr f b))
  | .fn name xs => f (.fn name (t1eMapExprs f xs))
  | .agg fn a => f (.agg fn (t1eMapExpr f a))
  | .exists q => f (.exists (t1eMapSelect f q))
  | .sub q => f (.sub (t1eMapSelect f q))
  | .array xs => f (.array (t1eMapExprs f xs))

private def t1eMapArms (f : Expr → Expr) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (t1eMapExpr f c, t1eMapExpr f v) :: t1eMapArms f rest

private def t1eMapExprs (f : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: rest => t1eMapExpr f e :: t1eMapExprs f rest

private def t1eMapExprLists (f : Expr → Expr) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => t1eMapExprs f xs :: t1eMapExprLists f rest

private def t1eMapNamedExprs (f : Expr → Expr) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, t1eMapExpr f e) :: t1eMapNamedExprs f rest

private def t1eMapKeyFilters (f : Expr → Expr) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, t1eMapExpr f e) :: t1eMapKeyFilters f rest

private def t1eMapItems (f : Expr → Expr) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (t1eMapExpr f e, n) :: t1eMapItems f rest

private def t1eMapItem (f : Expr → Expr) : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived (t1eMapSelect f q)
  | .lateral q => .lateral (t1eMapSelect f q)
  | .unnest e => .unnest (t1eMapExpr f e)
  | .reach et near far tt tk sk => .reach et near far tt tk (t1eMapExprs f sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (t1eMapExprs f sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (t1eMapExprs f sk) (t1eMapNamedExprs f sc)
      (t1eMapExprLists f prior) (t1eMapKeyFilters f kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (t1eMapSelect f seed) et near far eid tt tk tc md (t1eMapKeyFilters f kf)

private def t1eMapItemList (f : Expr → Expr) : List Item → List Item
  | [] => []
  | i :: rest => t1eMapItem f i :: t1eMapItemList f rest

private def t1eMapFroms (f : Expr → Expr) : List From → List From
  | [] => []
  | .item i :: rest => .item (t1eMapItem f i) :: t1eMapFroms f rest
  | .leftJoin is on :: rest =>
    .leftJoin (t1eMapItemList f is) (t1eMapExpr f on) :: t1eMapFroms f rest

private def t1eMapOptExprs (f : Expr → Expr) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (t1eMapExprs f ks)

private def t1eMapSelect (f : Expr → Expr) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (t1eMapItems f items) (t1eMapFroms f froms) (t1eMapExprs f filter)
      (t1eMapOptExprs f grp) ord off lim
  | .unionAll names a b => .unionAll names (t1eMapSelect f a) (t1eMapSelect f b)
end

/-- `expr.range-merge` query pass: apply `mergeOrRanges` bottom-up across all expressions
in a `Query`. -/
def mergeOrRangesQuery (q : Query) : Query :=
  t1eMapSelect mergeOrRanges q

private theorem t1eMapItems_names (f : Expr → Expr) :
    ∀ its : List (Expr × String), (t1eMapItems f its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [t1eMapItems, t1eMapItems_names f rest]

private theorem t1eMapItemList_map_nullRow {α : Type} (f : Expr → Expr) :
    ∀ is : List Item,
      (t1eMapItemList f is).map (fun _ => nullRow (α := α)) = is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [t1eMapItemList, t1eMapItemList_map_nullRow f rest]

theorem mergeOrRangesQuery_outputNames : ∀ q : Query, (mergeOrRangesQuery q).outputNames = q.outputNames
  | .mk .. => by simp [mergeOrRangesQuery, t1eMapSelect, Select.outputNames, t1eMapItems_names]
  | .unionAll .. => by simp [mergeOrRangesQuery, t1eMapSelect, Select.outputNames]

section MergeOrRangesSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem t1eOfInt_some (i : Int) : ∃ k : α, Scalar.ofLit (.int i) = some k := by
  have hs := Scalar.ofLit_int_isSome (α := α) i
  cases h : Scalar.ofLit (α := α) (.int i) with
  | none => rw [h] at hs; simp at hs
  | some k => exact ⟨k, rfl⟩

/-- Evaluate a lower bound `(c, inclusive)` on a value `v : α` known comparable with integers. -/
private def t1eSatLo (v : α) : T1eLower → Bool
  | none => true
  | some (c, incl) =>
    match Scalar.ofLit (α := α) (.int c) with
    | none => false
    | some k =>
      match Scalar.compare v k with
      | some .gt => true
      | some .eq => incl
      | _ => false

/-- Evaluate an upper bound `(c, inclusive)` on a value `v : α` known comparable with integers. -/
private def t1eSatHi (v : α) : T1eUpper → Bool
  | none => true
  | some (c, incl) =>
    match Scalar.ofLit (α := α) (.int c) with
    | none => false
    | some k =>
      match Scalar.compare v k with
      | some .lt => true
      | some .eq => incl
      | _ => false

private def t1eSatIv (v : α) (iv : T1eInterval) : Bool :=
  t1eSatLo v iv.lo && t1eSatHi v iv.hi

private theorem t1eCompare_int_lt {hlaws : IntRangeLaws α} {i j : Int} {ki kj : α}
    (hi : Scalar.ofLit (.int i) = some ki) (hj : Scalar.ofLit (.int j) = some kj)
    (h : i < j) : Scalar.compare ki kj = some .lt := by
  rw [hlaws.rangeOrder.compare_int i j ki kj hi hj]
  have : compare i j = .lt := by simp [compare, compareOfLessAndEq, h]
  rw [this]

private theorem t1eCompare_int_gt {hlaws : IntRangeLaws α} {i j : Int} {ki kj : α}
    (hi : Scalar.ofLit (.int i) = some ki) (hj : Scalar.ofLit (.int j) = some kj)
    (h : i > j) : Scalar.compare ki kj = some .gt := by
  rw [hlaws.rangeOrder.compare_int i j ki kj hi hj]
  have h1 : ¬ i < j := by omega
  have h2 : ¬ i = j := by omega
  have : compare i j = .gt := by simp [compare, compareOfLessAndEq, h1, h2]
  rw [this]

private theorem t1eSatLo_mono {hlaws : IntRangeLaws α} {v : α} {a1 a2 : Int} {la1 la2 : Bool}
    (hord : a1 < a2 ∨ (a1 = a2 ∧ (la2 = true → la1 = true)))
    (hsat : t1eSatLo v (some (a2, la2)) = true) :
    t1eSatLo v (some (a1, la1)) = true := by
  obtain ⟨k1, hk1⟩ := t1eOfInt_some (α := α) a1
  obtain ⟨k2, hk2⟩ := t1eOfInt_some (α := α) a2
  simp only [t1eSatLo, hk2] at hsat
  simp only [t1eSatLo, hk1]
  rcases hord with hlt | ⟨rfl, himp⟩
  · have h21 : Scalar.compare k2 k1 = some .gt := t1eCompare_int_gt (hlaws := hlaws) hk2 hk1 hlt
    cases hc : Scalar.compare v k2 with
    | none => rw [hc] at hsat; cases hsat
    | some o =>
      rw [hc] at hsat
      cases o with
      | lt => cases hsat
      | eq =>
        have hgt := hlaws.rangeOrder.compare_gt_of_ge_gt v k2 k1 (.inr hc) h21
        rw [hgt]
      | gt =>
        have hgt := hlaws.rangeOrder.compare_gt_of_ge_gt v k2 k1 (.inl hc) h21
        rw [hgt]
  · rw [hk1] at hk2; cases hk2
    cases hc : Scalar.compare v k1 with
    | none => rw [hc] at hsat; cases hsat
    | some o =>
      rw [hc] at hsat
      cases o with
      | lt => cases hsat
      | eq => exact himp hsat
      | gt => rfl

private theorem t1eSatHi_mono {hlaws : IntRangeLaws α} {v : α} {b1 b2 : Int} {hb1 hb2 : Bool}
    (hord : b1 < b2 ∨ (b1 = b2 ∧ (hb1 = true → hb2 = true)))
    (hsat : t1eSatHi v (some (b1, hb1)) = true) :
    t1eSatHi v (some (b2, hb2)) = true := by
  obtain ⟨k1, hk1⟩ := t1eOfInt_some (α := α) b1
  obtain ⟨k2, hk2⟩ := t1eOfInt_some (α := α) b2
  simp only [t1eSatHi, hk1] at hsat
  simp only [t1eSatHi, hk2]
  rcases hord with hlt | ⟨rfl, himp⟩
  · have h12 : Scalar.compare k1 k2 = some .lt := t1eCompare_int_lt (hlaws := hlaws) hk1 hk2 hlt
    cases hc : Scalar.compare v k1 with
    | none => rw [hc] at hsat; cases hsat
    | some o =>
      rw [hc] at hsat
      cases o with
      | gt => cases hsat
      | eq =>
        have hlt' := hlaws.rangeOrder.compare_lt_of_le_lt v k1 k2 (.inr hc) h12
        rw [hlt']
      | lt =>
        have hlt' := hlaws.rangeOrder.compare_lt_of_le_lt v k1 k2 (.inl hc) h12
        rw [hlt']
  · rw [hk1] at hk2; cases hk2
    cases hc : Scalar.compare v k1 with
    | none => rw [hc] at hsat; cases hsat
    | some o =>
      rw [hc] at hsat
      cases o with
      | gt => cases hsat
      | eq => exact himp hsat
      | lt => rfl

private theorem t1eSatLo_minLo_left {hlaws : IntRangeLaws α} {v : α} (lo1 lo2 : T1eLower)
    (h : t1eSatLo v lo1 = true) : t1eSatLo v (t1eMinLo lo1 lo2) = true := by
  cases lo1 with
  | none => simp [t1eMinLo, t1eSatLo]
  | some p1 =>
    cases lo2 with
    | none => simp [t1eMinLo, t1eSatLo]
    | some p2 =>
      rcases p1 with ⟨a1, la1⟩; rcases p2 with ⟨a2, la2⟩
      simp only [t1eMinLo]
      split
      · exact h
      · split
        · rename_i _ h21
          exact t1eSatLo_mono (hlaws := hlaws) (.inl h21) h
        · rename_i h12 h21
          have heq : a1 = a2 := by omega
          subst heq
          exact t1eSatLo_mono (hlaws := hlaws) (.inr ⟨rfl, fun hl => by simp [hl]⟩) h

private theorem t1eSatLo_minLo_right {hlaws : IntRangeLaws α} {v : α} (lo1 lo2 : T1eLower)
    (h : t1eSatLo v lo2 = true) : t1eSatLo v (t1eMinLo lo1 lo2) = true := by
  cases lo1 with
  | none => simp [t1eMinLo, t1eSatLo]
  | some p1 =>
    cases lo2 with
    | none => simp [t1eMinLo, t1eSatLo]
    | some p2 =>
      rcases p1 with ⟨a1, la1⟩; rcases p2 with ⟨a2, la2⟩
      simp only [t1eMinLo]
      split
      · rename_i h12
        exact t1eSatLo_mono (hlaws := hlaws) (.inl h12) h
      · split
        · exact h
        · rename_i h12 h21
          have heq : a1 = a2 := by omega
          subst heq
          exact t1eSatLo_mono (hlaws := hlaws) (.inr ⟨rfl, fun hl => by simp [hl]⟩) h

private theorem t1eSatHi_maxHi_left {hlaws : IntRangeLaws α} {v : α} (hi1 hi2 : T1eUpper)
    (h : t1eSatHi v hi1 = true) : t1eSatHi v (t1eMaxHi hi1 hi2) = true := by
  cases hi1 with
  | none => simp [t1eMaxHi, t1eSatHi]
  | some p1 =>
    cases hi2 with
    | none => simp [t1eMaxHi, t1eSatHi]
    | some p2 =>
      rcases p1 with ⟨b1, hb1⟩; rcases p2 with ⟨b2, hb2⟩
      simp only [t1eMaxHi]
      split
      · exact h
      · split
        · rename_i _ h21
          exact t1eSatHi_mono (hlaws := hlaws) (.inl h21) h
        · rename_i h12 h21
          have heq : b1 = b2 := by omega
          subst heq
          exact t1eSatHi_mono (hlaws := hlaws) (.inr ⟨rfl, fun hh => by simp [hh]⟩) h

private theorem t1eSatHi_maxHi_right {hlaws : IntRangeLaws α} {v : α} (hi1 hi2 : T1eUpper)
    (h : t1eSatHi v hi2 = true) : t1eSatHi v (t1eMaxHi hi1 hi2) = true := by
  cases hi1 with
  | none => simp [t1eMaxHi, t1eSatHi]
  | some p1 =>
    cases hi2 with
    | none => simp [t1eMaxHi, t1eSatHi]
    | some p2 =>
      rcases p1 with ⟨b1, hb1⟩; rcases p2 with ⟨b2, hb2⟩
      simp only [t1eMaxHi]
      split
      · rename_i h12
        exact t1eSatHi_mono (hlaws := hlaws) (.inl h12) h
      · split
        · exact h
        · rename_i h12 h21
          have heq : b1 = b2 := by omega
          subst heq
          exact t1eSatHi_mono (hlaws := hlaws) (.inr ⟨rfl, fun hh => by simp [hh]⟩) h

private theorem t1eSatLo_minLo_elim {v : α} (lo1 lo2 : T1eLower)
    (h : t1eSatLo v (t1eMinLo lo1 lo2) = true) :
    t1eSatLo v lo1 = true ∨ t1eSatLo v lo2 = true := by
  cases lo1 with
  | none => exact .inl rfl
  | some p1 =>
    cases lo2 with
    | none => exact .inr rfl
    | some p2 =>
      rcases p1 with ⟨a1, la1⟩; rcases p2 with ⟨a2, la2⟩
      simp only [t1eMinLo] at h
      split at h
      · exact .inl h
      · split at h
        · exact .inr h
        · rename_i h12 h21
          have heq : a1 = a2 := by omega
          subst heq
          obtain ⟨k, hk⟩ := t1eOfInt_some (α := α) a1
          simp only [t1eSatLo, hk] at h ⊢
          cases hc : Scalar.compare v k with
          | none => rw [hc] at h; cases h
          | some o =>
            rw [hc] at h
            cases o with
            | lt => cases h
            | gt => exact .inl rfl
            | eq =>
              simp only [Bool.or_eq_true] at h
              exact h

private theorem t1eSatHi_maxHi_elim {v : α} (hi1 hi2 : T1eUpper)
    (h : t1eSatHi v (t1eMaxHi hi1 hi2) = true) :
    t1eSatHi v hi1 = true ∨ t1eSatHi v hi2 = true := by
  cases hi1 with
  | none => exact .inl rfl
  | some p1 =>
    cases hi2 with
    | none => exact .inr rfl
    | some p2 =>
      rcases p1 with ⟨b1, hb1⟩; rcases p2 with ⟨b2, hb2⟩
      simp only [t1eMaxHi] at h
      split at h
      · exact .inl h
      · split at h
        · exact .inr h
        · rename_i h12 h21
          have heq : b1 = b2 := by omega
          subst heq
          obtain ⟨k, hk⟩ := t1eOfInt_some (α := α) b1
          simp only [t1eSatHi, hk] at h ⊢
          cases hc : Scalar.compare v k with
          | none => rw [hc] at h; cases h
          | some o =>
            rw [hc] at h
            cases o with
            | gt => cases h
            | lt => exact .inl rfl
            | eq =>
              simp only [Bool.or_eq_true] at h
              exact h

private theorem t1eNotSatLo_imp_satHi {hlaws : IntRangeLaws α} {v : α}
    (hdef : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome)
    (lo : T1eLower) (hi : T1eUpper)
    (hov : t1eBoundsOverlap lo hi = true)
    (hnot : t1eSatLo v lo = false) :
    t1eSatHi v hi = true := by
  cases lo with
  | none => simp [t1eSatLo] at hnot
  | some p1 =>
    cases hi with
    | none => rfl
    | some p2 =>
      rcases p1 with ⟨a, la⟩; rcases p2 with ⟨b, hb⟩
      simp only [t1eBoundsOverlap, decide_eq_true_eq] at hov
      obtain ⟨ka, hka⟩ := t1eOfInt_some (α := α) a
      obtain ⟨kb, hkb⟩ := t1eOfInt_some (α := α) b
      have hda := hdef a ka hka
      simp only [t1eSatLo, hka] at hnot
      simp only [t1eSatHi, hkb]
      cases hca : Scalar.compare v ka with
      | none => rw [hca] at hda; simp at hda
      | some oa =>
        rw [hca] at hnot
        rcases hov with hlt | ⟨rfl, hbool⟩
        · have hab : Scalar.compare ka kb = some .lt := t1eCompare_int_lt (hlaws := hlaws) hka hkb hlt
          cases oa with
          | gt => cases hnot
          | lt =>
            have hvkb := hlaws.rangeOrder.compare_lt_of_lt_le v ka kb hca (.inl hab)
            rw [hvkb]
          | eq =>
            have hvkb := hlaws.rangeOrder.compare_lt_of_le_lt v ka kb (.inr hca) hab
            rw [hvkb]
        · rw [hka] at hkb; cases hkb
          rw [hca]
          cases oa with
          | gt => cases hnot
          | lt => rfl
          | eq =>
            cases la <;> cases hb <;> simp at hnot hbool ⊢

private theorem t1eNotSatHi_imp_satLo {hlaws : IntRangeLaws α} {v : α}
    (hdef : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome)
    (lo : T1eLower) (hi : T1eUpper)
    (hov : t1eBoundsOverlap lo hi = true)
    (hnot : t1eSatHi v hi = false) :
    t1eSatLo v lo = true := by
  cases hi with
  | none => simp [t1eSatHi] at hnot
  | some p2 =>
    cases lo with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨a, la⟩; rcases p2 with ⟨b, hb⟩
      simp only [t1eBoundsOverlap, decide_eq_true_eq] at hov
      obtain ⟨ka, hka⟩ := t1eOfInt_some (α := α) a
      obtain ⟨kb, hkb⟩ := t1eOfInt_some (α := α) b
      have hdb := hdef b kb hkb
      simp only [t1eSatHi, hkb] at hnot
      simp only [t1eSatLo, hka]
      cases hcb : Scalar.compare v kb with
      | none => rw [hcb] at hdb; simp at hdb
      | some ob =>
        rw [hcb] at hnot
        rcases hov with hlt | ⟨rfl, hbool⟩
        · have hba : Scalar.compare kb ka = some .gt := t1eCompare_int_gt (hlaws := hlaws) hkb hka hlt
          cases ob with
          | lt => cases hnot
          | gt =>
            have hvka := hlaws.rangeOrder.compare_gt_of_gt_ge v kb ka hcb (.inl hba)
            rw [hvka]
          | eq =>
            have hvka := hlaws.rangeOrder.compare_gt_of_ge_gt v kb ka (.inr hcb) hba
            rw [hvka]
        · rw [hka] at hkb; cases hkb
          rw [hcb]
          cases ob with
          | lt => cases hnot
          | gt => rfl
          | eq =>
            cases la <;> cases hb <;> simp at hnot hbool ⊢

private theorem t1eSatIv_merge {hlaws : IntRangeLaws α} {v : α}
    (hdef : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome)
    {iv1 iv2 merged : T1eInterval}
    (hm : t1eMergeIntervals iv1 iv2 = some merged) :
    t1eSatIv v merged = (t1eSatIv v iv1 || t1eSatIv v iv2) := by
  unfold t1eMergeIntervals at hm
  split at hm
  · rename_i hov
    simp only [Bool.and_eq_true] at hov
    dsimp only at hm
    split at hm
    · cases hm
      apply Bool.eq_iff_iff.mpr
      simp only [t1eSatIv, Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · intro ⟨hlo, hhi⟩
        cases hlo1 : t1eSatLo v iv1.lo with
        | false =>
          right
          have hlo2 : t1eSatLo v iv2.lo = true := by
            rcases t1eSatLo_minLo_elim iv1.lo iv2.lo hlo with h1 | h2
            · rw [hlo1] at h1; cases h1
            · exact h2
          exact ⟨hlo2, t1eNotSatLo_imp_satHi (hlaws := hlaws) hdef iv1.lo iv2.hi hov.1 hlo1⟩
        | true =>
          cases hhi1 : t1eSatHi v iv1.hi with
          | true => exact .inl ⟨rfl, rfl⟩
          | false =>
            right
            have hhi2 : t1eSatHi v iv2.hi = true := by
              rcases t1eSatHi_maxHi_elim iv1.hi iv2.hi hhi with h1 | h2
              · rw [hhi1] at h1; cases h1
              · exact h2
            exact ⟨t1eNotSatHi_imp_satLo (hlaws := hlaws) hdef iv2.lo iv1.hi hov.2 hhi1, hhi2⟩
      · rintro (⟨hlo1, hhi1⟩ | ⟨hlo2, hhi2⟩)
        · exact ⟨t1eSatLo_minLo_left (hlaws := hlaws) _ _ hlo1,
                 t1eSatHi_maxHi_left (hlaws := hlaws) _ _ hhi1⟩
        · exact ⟨t1eSatLo_minLo_right (hlaws := hlaws) _ _ hlo2,
                 t1eSatHi_maxHi_right (hlaws := hlaws) _ _ hhi2⟩
    · cases hm
  · cases hm

private theorem t1eEvalCmpLo (v : α) (c : Int) (incl : Bool)
    (hdef : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome) :
    cmpCell (if incl then .ge else .gt) (some v) (Scalar.ofLit (.int c)) =
      some (Scalar.ofBool (t1eSatLo v (some (c, incl)))) := by
  obtain ⟨k, hk⟩ := t1eOfInt_some (α := α) c
  have hd := hdef c k hk
  simp only [hk, cmpCell, t1eSatLo]
  cases hc : Scalar.compare v k with
  | none => rw [hc] at hd; simp at hd
  | some o =>
    cases incl <;> cases o <;> simp [cmpVal, hc] <;> rfl

private theorem t1eEvalCmpHi (v : α) (c : Int) (incl : Bool)
    (hdef : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome) :
    cmpCell (if incl then .le else .lt) (some v) (Scalar.ofLit (.int c)) =
      some (Scalar.ofBool (t1eSatHi v (some (c, incl)))) := by
  obtain ⟨k, hk⟩ := t1eOfInt_some (α := α) c
  have hd := hdef c k hk
  simp only [hk, cmpCell, t1eSatHi]
  cases hc : Scalar.compare v k with
  | none => rw [hc] at hd; simp at hd
  | some o =>
    cases incl <;> cases o <;> simp [cmpVal, hc] <;> rfl

private theorem t1eEvalCmpLo_none (v : α) (c : Int) (incl : Bool)
    (hnone : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → Scalar.compare v k = none) :
    cmpCell (if incl then .ge else .gt) (some v) (Scalar.ofLit (.int c)) = none := by
  obtain ⟨k, hk⟩ := t1eOfInt_some (α := α) c
  have hc := hnone c k hk
  cases incl <;> simp [hk, cmpCell, cmpVal, hc]

private theorem t1eEvalCmpHi_none (v : α) (c : Int) (incl : Bool)
    (hnone : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → Scalar.compare v k = none) :
    cmpCell (if incl then .le else .lt) (some v) (Scalar.ofLit (.int c)) = none := by
  obtain ⟨k, hk⟩ := t1eOfInt_some (α := α) c
  have hc := hnone c k hk
  cases incl <;> simp [hk, cmpCell, cmpVal, hc]

private theorem t1eEvalSingleBound
    (db : Tables α) (S : Stack α) (grp : List (Level α))
    {e x : Expr} {iv : T1eInterval}
    (hp : t1eParseSingleBound e = some (x, iv)) :
    (evalExpr db S grp x = none → evalExpr db S grp e = none) ∧
    (∀ v : α, evalExpr db S grp x = some v →
      (∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → Scalar.compare v k = none) →
      evalExpr db S grp e = none) ∧
    (∀ v : α, evalExpr db S grp x = some v →
      (∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome) →
      evalExpr db S grp e = some (Scalar.ofBool (t1eSatIv v iv))) := by
  cases e with
  | cmp op a b =>
    cases b with
    | lit litv =>
      cases litv with
      | int c =>
        cases op with
        | gt =>
          simp only [t1eParseSingleBound, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          refine ⟨fun hx => by simp [evalExpr, hx, cmpCell],
            fun v hx hnone => by
              simp only [evalExpr, hx]
              exact t1eEvalCmpLo_none v c false hnone,
            fun v hx hdef => by
              simp only [evalExpr, hx, t1eSatIv, t1eSatHi, Bool.and_true]
              exact t1eEvalCmpLo v c false hdef⟩
        | ge =>
          simp only [t1eParseSingleBound, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          refine ⟨fun hx => by simp [evalExpr, hx, cmpCell],
            fun v hx hnone => by
              simp only [evalExpr, hx]
              exact t1eEvalCmpLo_none v c true hnone,
            fun v hx hdef => by
              simp only [evalExpr, hx, t1eSatIv, t1eSatHi, Bool.and_true]
              exact t1eEvalCmpLo v c true hdef⟩
        | lt =>
          simp only [t1eParseSingleBound, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          refine ⟨fun hx => by simp [evalExpr, hx, cmpCell],
            fun v hx hnone => by
              simp only [evalExpr, hx]
              exact t1eEvalCmpHi_none v c false hnone,
            fun v hx hdef => by
              simp only [evalExpr, hx, t1eSatIv, t1eSatLo, Bool.true_and]
              exact t1eEvalCmpHi v c false hdef⟩
        | le =>
          simp only [t1eParseSingleBound, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          refine ⟨fun hx => by simp [evalExpr, hx, cmpCell],
            fun v hx hnone => by
              simp only [evalExpr, hx]
              exact t1eEvalCmpHi_none v c true hnone,
            fun v hx hdef => by
              simp only [evalExpr, hx, t1eSatIv, t1eSatLo, Bool.true_and]
              exact t1eEvalCmpHi v c true hdef⟩
        | eq | ne => simp [t1eParseSingleBound] at hp
      | _ => simp [t1eParseSingleBound] at hp
    | _ => simp [t1eParseSingleBound] at hp
  | _ => simp [t1eParseSingleBound] at hp

private theorem t1eEvalParseInterval
    (db : Tables α) (S : Stack α) (grp : List (Level α))
    {e x : Expr} {iv : T1eInterval}
    (hp : t1eParseInterval e = some (x, iv)) :
    (evalExpr db S grp x = none → evalExpr db S grp e = none) ∧
    (∀ v : α, evalExpr db S grp x = some v →
      (∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → Scalar.compare v k = none) →
      evalExpr db S grp e = none) ∧
    (∀ v : α, evalExpr db S grp x = some v →
      (∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome) →
      evalExpr db S grp e = some (Scalar.ofBool (t1eSatIv v iv))) := by
  cases e with
  | and a b =>
    simp only [t1eParseInterval] at hp
    cases ha : t1eParseSingleBound a with
    | none => simp [ha] at hp
    | some p1 =>
      cases hb : t1eParseSingleBound b with
      | none =>
        rcases p1 with ⟨x1, ⟨lo1, hi1⟩⟩
        cases lo1 <;> cases hi1 <;> simp [ha, hb] at hp
      | some p2 =>
        rw [ha, hb] at hp
        rcases p1 with ⟨x1, ⟨lo1, hi1⟩⟩
        rcases p2 with ⟨x2, ⟨lo2, hi2⟩⟩
        have hea := t1eEvalSingleBound db S grp ha
        have heb := t1eEvalSingleBound db S grp hb
        cases lo1 <;> cases hi1 <;> cases lo2 <;> cases hi2 <;> try cases hp
        · -- a is hi, b is lo
          dsimp only at hp
          split at hp
          · rename_i heq
            have hx := exprSynEq_eq x1 x2 heq
            subst hx
            cases hp
            refine ⟨fun hx => by
              simp [evalExpr, hea.1 hx, heb.1 hx, andCell, boolCell, truthOf, and3],
              fun v hx hnone => by
                simp [evalExpr, hea.2.1 v hx hnone, heb.2.1 v hx hnone,
                  andCell, boolCell, truthOf, and3],
              fun v hx hdef => by
                have hloN : t1eSatLo v none = true := rfl
                have hhiN : t1eSatHi v none = true := rfl
                simp only [evalExpr, hea.2.2 v hx hdef, heb.2.2 v hx hdef,
                  andCell, t1eTruthOf_ofBool, t1eSatIv, hloN, hhiN,
                  Bool.true_and, Bool.and_true]
                cases t1eSatLo v _ <;> cases t1eSatHi v _ <;> simp [and3, boolCell]⟩
          · cases hp
        · -- a is lo, b is hi
          dsimp only at hp
          split at hp
          · rename_i heq
            have hx := exprSynEq_eq x1 x2 heq
            subst hx
            cases hp
            refine ⟨fun hx => by
              simp [evalExpr, hea.1 hx, heb.1 hx, andCell, boolCell, truthOf, and3],
              fun v hx hnone => by
                simp [evalExpr, hea.2.1 v hx hnone, heb.2.1 v hx hnone,
                  andCell, boolCell, truthOf, and3],
              fun v hx hdef => by
                have hloN : t1eSatLo v none = true := rfl
                have hhiN : t1eSatHi v none = true := rfl
                simp only [evalExpr, hea.2.2 v hx hdef, heb.2.2 v hx hdef,
                  andCell, t1eTruthOf_ofBool, t1eSatIv, hloN, hhiN,
                  Bool.true_and, Bool.and_true]
                cases t1eSatLo v _ <;> cases t1eSatHi v _ <;> simp [and3, boolCell]⟩
          · cases hp
  | _ => exact t1eEvalSingleBound db S grp hp

private theorem t1eEvalToExpr
    (db : Tables α) (S : Stack α) (grp : List (Level α))
    {x m : Expr} {iv : T1eInterval}
    (ht : iv.toExpr x = some m) :
    (evalExpr db S grp x = none → evalExpr db S grp m = none) ∧
    (∀ v : α, evalExpr db S grp x = some v →
      (∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → Scalar.compare v k = none) →
      evalExpr db S grp m = none) ∧
    (∀ v : α, evalExpr db S grp x = some v →
      (∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome) →
      evalExpr db S grp m = some (Scalar.ofBool (t1eSatIv v iv))) := by
  rcases iv with ⟨lo, hi⟩
  cases lo with
  | none =>
    cases hi with
    | none => simp [T1eInterval.toExpr] at ht
    | some p2 =>
      rcases p2 with ⟨b, hb⟩
      simp only [T1eInterval.toExpr, Option.some.injEq] at ht
      subst ht
      refine ⟨fun hx => by simp [evalExpr, hx, cmpCell],
        fun v hx hnone => by
          simp only [evalExpr, hx]
          exact t1eEvalCmpHi_none v b hb hnone,
        fun v hx hdef => by
          simp only [evalExpr, hx, t1eSatIv, t1eSatLo, Bool.true_and]
          exact t1eEvalCmpHi v b hb hdef⟩
  | some p1 =>
    rcases p1 with ⟨a, la⟩
    cases hi with
    | none =>
      simp only [T1eInterval.toExpr, Option.some.injEq] at ht
      subst ht
      refine ⟨fun hx => by simp [evalExpr, hx, cmpCell],
        fun v hx hnone => by
          simp only [evalExpr, hx]
          exact t1eEvalCmpLo_none v a la hnone,
        fun v hx hdef => by
          simp only [evalExpr, hx, t1eSatIv, t1eSatHi, Bool.and_true]
          exact t1eEvalCmpLo v a la hdef⟩
    | some p2 =>
      rcases p2 with ⟨b, hb⟩
      simp only [T1eInterval.toExpr, Option.some.injEq] at ht
      subst ht
      refine ⟨fun hx => by simp [evalExpr, hx, cmpCell, andCell, boolCell, truthOf, and3],
        fun v hx hnone => by
          simp [evalExpr, hx, t1eEvalCmpLo_none v a la hnone, t1eEvalCmpHi_none v b hb hnone,
            andCell, boolCell, truthOf, and3],
        fun v hx hdef => by
          simp only [evalExpr, hx, t1eEvalCmpLo v a la hdef, t1eEvalCmpHi v b hb hdef,
            andCell, t1eTruthOf_ofBool, t1eSatIv]
          cases t1eSatLo v (some (a, la)) <;> cases t1eSatHi v (some (b, hb)) <;> simp [and3, boolCell]⟩

private theorem t1eEval_mergePair (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α))
    {e1 e2 m : Expr} (hm : t1eMergePair e1 e2 = some m) :
    evalExpr db S grp m = evalExpr db S grp (.or e1 e2) := by
  unfold t1eMergePair at hm
  split at hm
  · rename_i h
    simp only [Bool.and_eq_true] at h
    cases hm
    rw [exprSynEq_eq e1 e2 h.1]
    simp only [evalExpr, orCell, t1eOr3_idem]
    exact (t1eBoolCell_truthOf_of_isBool
      (evalExpr_isBoolValued db S grp e2 (by rw [← exprSynEq_eq e1 e2 h.1]; exact h.2))).symm
  · cases hp1 : t1eParseInterval e1 with
    | none => rw [hp1] at hm; cases hm
    | some p1 =>
      cases hp2 : t1eParseInterval e2 with
      | none => rw [hp1, hp2] at hm; cases hm
      | some p2 =>
        rw [hp1, hp2] at hm
        rcases p1 with ⟨x1, iv1⟩; rcases p2 with ⟨x2, iv2⟩
        dsimp only at hm
        split at hm
        · rename_i heq
          have hx := exprSynEq_eq x1 x2 heq
          subst hx
          cases hmi : t1eMergeIntervals iv1 iv2 with
          | none => rw [hmi] at hm; cases hm
          | some merged =>
            rw [hmi] at hm
            dsimp only [Option.bind] at hm
            have he1 := t1eEvalParseInterval db S grp hp1
            have he2 := t1eEvalParseInterval db S grp hp2
            have hem := t1eEvalToExpr db S grp hm
            cases hv : evalExpr db S grp x1 with
            | none =>
              simp [hem.1 hv, evalExpr, he1.1 hv, he2.1 hv, orCell, boolCell, truthOf, or3]
            | some v =>
              obtain ⟨k0, hk0⟩ := t1eOfInt_some (α := α) 0
              cases hc0 : Scalar.compare v k0 with
              | none =>
                have hnone : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → Scalar.compare v k = none := by
                  intro i k hk
                  cases hci : Scalar.compare v k with
                  | none => rfl
                  | some o =>
                    have hdef0 := hlaws.compare_int_defined v i 0 k k0 hk hk0 (by simp [hci])
                    rw [hc0] at hdef0; simp at hdef0
                simp [hem.2.1 v hv hnone, evalExpr, he1.2.1 v hv hnone, he2.2.1 v hv hnone,
                  orCell, boolCell, truthOf, or3]
              | some o0 =>
                have hdef : ∀ (i : Int) (k : α), Scalar.ofLit (.int i) = some k → (Scalar.compare v k).isSome :=
                  fun i k hk => hlaws.compare_int_defined v 0 i k0 k hk0 hk (by simp [hc0])
                rw [hem.2.2 v hv hdef, t1eSatIv_merge (hlaws := hlaws) hdef hmi]
                simp only [evalExpr, he1.2.2 v hv hdef, he2.2.2 v hv hdef, orCell, t1eTruthOf_ofBool]
                cases t1eSatIv v iv1 <;> cases t1eSatIv v iv2 <;> simp [or3, boolCell]
        · cases hm

private def t1eEvalOrList (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    List Expr → Option Bool
  | [] => some false
  | e :: rest => or3 (truthOf (evalExpr db S grp e)) (t1eEvalOrList db S grp rest)

private theorem t1eEvalOrList_append (db : Tables α) (S : Stack α) (grp : List (Level α))
    (xs ys : List Expr) :
    t1eEvalOrList db S grp (xs ++ ys) =
      or3 (t1eEvalOrList db S grp xs) (t1eEvalOrList db S grp ys) := by
  induction xs with
  | nil => simp [t1eEvalOrList, t1eOr3_false_left]
  | cons x xs ih =>
    simp only [List.cons_append, t1eEvalOrList, ih, t1eOr3_assoc]

private theorem t1eEvalExpr_normDisjunct (db : Tables α) (S : Stack α) (grp : List (Level α))
    (e : Expr) :
    evalExpr db S grp (t1eNormDisjunct e) = evalExpr db S grp e := by
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | lit v => simp [t1eNormDisjunct, evalExpr, cmpCell_eq_comm]
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem t1eEvalOrList_flattenOr (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, t1eEvalOrList db S grp (t1eFlattenOr e) = truthOf (evalExpr db S grp e)
  | .or a b => by
    simp only [t1eFlattenOr, t1eEvalOrList_append,
      t1eEvalOrList_flattenOr db S grp a, t1eEvalOrList_flattenOr db S grp b,
      evalExpr, orCell, t1eTruthOf_boolCell]
  | .col .. | .lit _ | .cmp .. | .arith .. | .and .. | .not _ | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar | .agg ..
  | .exists _ | .sub _ | .array _ => by
    simp [t1eFlattenOr, t1eEvalOrList, t1eEvalExpr_normDisjunct, t1eOr3_false_right]

private theorem t1eEvalOrList_insertDisjunct (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (xs : List Expr) (d : Expr),
      t1eEvalOrList db S grp (t1eInsertDisjunct d xs) =
        or3 (truthOf (evalExpr db S grp d)) (t1eEvalOrList db S grp xs)
  | [], d => by simp [t1eInsertDisjunct, t1eEvalOrList]
  | x :: xs, d => by
    simp only [t1eInsertDisjunct]
    cases hm : t1eMergePair d x with
    | none =>
      simp only [t1eEvalOrList, t1eEvalOrList_insertDisjunct hlaws db S grp xs d]
      rw [← t1eOr3_assoc, t1eOr3_comm (truthOf (evalExpr db S grp x)), t1eOr3_assoc]
    | some m =>
      rw [t1eEvalOrList_insertDisjunct hlaws db S grp xs m]
      have hme := t1eEval_mergePair hlaws db S grp hm
      simp only [hme, evalExpr, orCell, t1eTruthOf_boolCell, t1eEvalOrList, t1eOr3_assoc]

private theorem t1eEvalOrList_mergeDisjuncts (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ ds : List Expr,
      t1eEvalOrList db S grp (t1eMergeDisjuncts ds) = t1eEvalOrList db S grp ds
  | [] => rfl
  | d :: ds => by
    simp only [t1eMergeDisjuncts, t1eEvalOrList_insertDisjunct hlaws db S grp _ d,
      t1eEvalOrList_mergeDisjuncts hlaws db S grp ds, t1eEvalOrList]

private theorem t1eEvalExpr_rebuildOr_cons2 (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (x y : Expr) (rest : List Expr),
      evalExpr db S grp (t1eRebuildOr (x :: y :: rest)) =
        boolCell (t1eEvalOrList db S grp (x :: y :: rest))
  | x, y, [] => by
    simp [t1eRebuildOr, evalExpr, orCell, t1eEvalOrList, t1eOr3_false_right]
  | x, y, z :: rest => by
    change evalExpr db S grp (.or x (t1eRebuildOr (y :: z :: rest))) = _
    rw [evalExpr, t1eEvalExpr_rebuildOr_cons2 db S grp y z rest]
    simp [orCell, t1eTruthOf_boolCell, t1eEvalOrList]

/-- **`mergeOrRanges_sound`**: `mergeOrRanges` preserves exact 3-valued `evalExpr` semantics
under `IntRangeLaws α`. -/
theorem mergeOrRanges_sound (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (e : Expr) :
    evalExpr db S grp (mergeOrRanges e) = evalExpr db S grp e := by
  cases e with
  | or a b =>
    simp only [mergeOrRanges]
    have hlist :
        t1eEvalOrList db S grp (t1eMergeDisjuncts (t1eFlattenOr (.or a b))) =
          truthOf (evalExpr db S grp (.or a b)) := by
      rw [t1eEvalOrList_mergeDisjuncts hlaws, t1eEvalOrList_flattenOr]
    cases hm : t1eMergeDisjuncts (t1eFlattenOr (.or a b)) with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil =>
        dsimp only
        split
        · rename_i hb
          rw [hm] at hlist
          simp only [t1eEvalOrList, t1eOr3_false_right] at hlist
          have h1 := t1eBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp x hb)
          rw [← h1, hlist]
          simp [evalExpr, orCell, t1eTruthOf_boolCell]
        · rfl
      | cons y rest =>
        dsimp only
        rw [t1eEvalExpr_rebuildOr_cons2, ← hm, hlist]
        simp [evalExpr, orCell, t1eTruthOf_boolCell]
  | _ => rfl

mutual
private theorem evalExpr_t1eMapExpr {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (t1eMapExpr f e) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => by simp only [t1eMapExpr, hf]
  | .cmp op a b => by
    simp only [t1eMapExpr, hf, evalExpr,
      evalExpr_t1eMapExpr hf S grp a, evalExpr_t1eMapExpr hf S grp b]
  | .arith op a b => by
    simp only [t1eMapExpr, hf, evalExpr,
      evalExpr_t1eMapExpr hf S grp a, evalExpr_t1eMapExpr hf S grp b]
  | .and a b => by
    simp only [t1eMapExpr, hf, evalExpr,
      evalExpr_t1eMapExpr hf S grp a, evalExpr_t1eMapExpr hf S grp b]
  | .or a b => by
    simp only [t1eMapExpr, hf, evalExpr,
      evalExpr_t1eMapExpr hf S grp a, evalExpr_t1eMapExpr hf S grp b]
  | .not a => by
    simp only [t1eMapExpr, hf, evalExpr, evalExpr_t1eMapExpr hf S grp a]
  | .isNull a => by
    simp only [t1eMapExpr, hf, evalExpr, evalExpr_t1eMapExpr hf S grp a]
  | .isNotNull a => by
    simp only [t1eMapExpr, hf, evalExpr, evalExpr_t1eMapExpr hf S grp a]
  | .caseWhen arms d => by
    simp only [t1eMapExpr, hf, evalExpr, evalExpr_t1eMapExpr hf S grp d,
      evalArms_t1eMapArms hf S grp arms]
  | .size a => by
    simp only [t1eMapExpr, hf, evalExpr, evalExpr_t1eMapExpr hf S grp a]
  | .abs a => by
    simp only [t1eMapExpr, hf, evalExpr, evalExpr_t1eMapExpr hf S grp a]
  | .strPred op a b => by
    simp only [t1eMapExpr, hf, evalExpr,
      evalExpr_t1eMapExpr hf S grp a, evalExpr_t1eMapExpr hf S grp b]
  | .fn name xs => by
    simp only [t1eMapExpr, hf, evalExpr, evalValues_t1eMapExprs hf S grp xs]
  | .agg fn a => by
    simp only [t1eMapExpr, hf, evalExpr]
    congr 1
    apply List.map_congr_left; intro lv _
    exact evalExpr_t1eMapExpr hf (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [t1eMapExpr, hf, evalExpr, evalSelect_t1eMapSelect hf S q]
  | .sub q => by
    simp only [t1eMapExpr, hf, evalExpr, evalSelect_t1eMapSelect hf S q]
  | .array xs => by
    simp only [t1eMapExpr, hf, evalExpr, evalValues_t1eMapExprs hf S grp xs]

private theorem evalArms_t1eMapArms {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (t1eMapArms f arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [t1eMapArms, evalArms,
      evalExpr_t1eMapExpr hf S grp c, evalExpr_t1eMapExpr hf S grp v,
      evalArms_t1eMapArms hf S grp rest]

private theorem evalValues_t1eMapExprs {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (t1eMapExprs f xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [t1eMapExprs, evalValues,
      evalExpr_t1eMapExpr hf S grp e, evalValues_t1eMapExprs hf S grp rest]

private theorem holdsAll_t1eMapExprs {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (t1eMapExprs f fs) = holdsAll db S fs
  | [] => rfl
  | e :: rest => by
    simp only [t1eMapExprs, holdsAll,
      evalExpr_t1eMapExpr hf S [] e, holdsAll_t1eMapExprs hf S rest]

private theorem evalValueLists_t1eMapExprLists {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (t1eMapExprLists f xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [t1eMapExprLists, evalValueLists,
      evalValues_t1eMapExprs hf S grp xs, evalValueLists_t1eMapExprLists hf S grp rest]

private theorem evalNamedExprs_t1eMapNamedExprs {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (t1eMapNamedExprs f xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [t1eMapNamedExprs, evalNamedExprs,
      evalExpr_t1eMapExpr hf S grp e, evalNamedExprs_t1eMapNamedExprs hf S grp rest]

private theorem evalKeyFilters_t1eMapKeyFilters {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (t1eMapKeyFilters f kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [t1eMapKeyFilters, evalKeyFilters,
      evalExpr_t1eMapExpr hf S grp e, evalKeyFilters_t1eMapKeyFilters hf S grp rest]

private theorem evalItems_t1eMapItems {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String),
      evalItems db S grp (t1eMapItems f its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [t1eMapItems, evalItems,
      evalExpr_t1eMapExpr hf S grp e, evalItems_t1eMapItems hf S grp rest]

private theorem evalItem_t1eMapItem {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (t1eMapItem f it) = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [t1eMapItem, evalItem, evalSelect_t1eMapSelect hf S q]
  | .lateral q => by simp only [t1eMapItem, evalItem, evalSelect_t1eMapSelect hf (S ++ [cur]) q]
  | .unnest e => by simp only [t1eMapItem, evalItem, evalExpr_t1eMapExpr hf (S ++ [cur]) [] e]
  | .reach _ _ _ _ _ sk => by
    simp only [t1eMapItem, evalItem, evalValues_t1eMapExprs hf (S ++ [cur]) [] sk]
  | .minDepthReach _ _ _ _ _ sk => by
    simp only [t1eMapItem, evalItem, evalValues_t1eMapExprs hf (S ++ [cur]) [] sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [t1eMapItem, evalItem,
      evalValues_t1eMapExprs hf (S ++ [cur]) [] sk,
      evalNamedExprs_t1eMapNamedExprs hf (S ++ [cur]) [] sc,
      evalValueLists_t1eMapExprLists hf (S ++ [cur]) [] prior,
      evalKeyFilters_t1eMapKeyFilters hf (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [t1eMapItem, evalItem,
      evalSelect_t1eMapSelect hf S seed,
      evalKeyFilters_t1eMapKeyFilters hf S [] kf]

private theorem crossItems_t1eMapItemList {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (t1eMapItemList f is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [t1eMapItemList, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (t1eMapItem f i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_t1eMapItem hf S lv i]
    rw [hstep]
    exact crossItems_t1eMapItemList hf S rest _

private theorem evalFroms_t1eMapFroms {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (t1eMapFroms f fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [t1eMapFroms, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (t1eMapItem f i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_t1eMapItem hf S lv i]
    rw [hstep]
    exact evalFroms_t1eMapFroms hf S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [t1eMapFroms, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (t1eMapItemList f is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (t1eMapExpr f on))
          if ms.isEmpty then [lv ++ (t1eMapItemList f is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_t1eMapItemList hf S is [lv], t1eMapItemList_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (t1eMapExpr f on))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by rw [evalExpr_t1eMapExpr hf]
      rw [hfilt]
    rw [hstep]
    exact evalFroms_t1eMapFroms hf S rest _

private theorem evalSelect_t1eMapSelect {db : Tables α} {f : Expr → Expr}
    (hf : ∀ S grp e, evalExpr db S grp (f e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ q : Select, evalSelect db S (t1eMapSelect f q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    rw [t1eMapSelect]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_t1eMapFroms hf S froms [[]]]
      exact List.filter_congr fun cur _ => holdsAll_t1eMapExprs hf (S ++ [cur]) filter
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [t1eMapOptExprs, t1eMapExprs]
          have hkeys : (fun cur => evalKeys db (S ++ [cur])
                (t1eMapExpr f k :: t1eMapExprs f ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_t1eMapExprs hf (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_t1eMapItems hf (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [t1eMapSelect, evalSelect,
      evalSelect_t1eMapSelect hf S a, evalSelect_t1eMapSelect hf S b]
end

/-- **`mergeOrRangesQuery_sound`**: `mergeOrRangesQuery` preserves `evalQuery db`
under `IntRangeLaws α`. -/
theorem mergeOrRangesQuery_sound (hlaws : IntRangeLaws α) (db : Tables α) (q : Query) :
    evalQuery db (mergeOrRangesQuery q) = evalQuery db q :=
  evalSelect_t1eMapSelect (fun S grp e => mergeOrRanges_sound hlaws db S grp e) [] q

end MergeOrRangesSound

/-! ## 2. `expr.transitive-pred`: Inequality Transitivity Closure -/

private structure T1eIneqEdge where
  lhs : Expr
  strict : Bool
  rhs : Expr

private def t1eExtractEdge : Expr → Option T1eIneqEdge
  | .cmp .lt a b => some ⟨a, true, b⟩
  | .cmp .le a b => some ⟨a, false, b⟩
  | .cmp .gt a b => some ⟨b, true, a⟩
  | .cmp .ge a b => some ⟨b, false, a⟩
  | _ => none

private def t1eEdgeToExpr (e : T1eIneqEdge) : Expr :=
  .cmp (if e.strict then .lt else .le) e.lhs e.rhs

private def t1eEdgeSynEq (e1 e2 : T1eIneqEdge) : Bool :=
  e1.strict == e2.strict && exprSynEq e1.lhs e2.lhs && exprSynEq e1.rhs e2.rhs

private def t1eHasEdge (es : List T1eIneqEdge) (e : T1eIneqEdge) : Bool :=
  es.any (t1eEdgeSynEq e)

private def t1eDedupEdges : List T1eIneqEdge → List T1eIneqEdge → List T1eIneqEdge
  | [], acc => acc
  | e :: rest, acc =>
    if t1eHasEdge acc e then t1eDedupEdges rest acc
    else t1eDedupEdges rest (acc ++ [e])

private def t1eTransStep (es : List T1eIneqEdge) : List T1eIneqEdge :=
  let derived := es.flatMap fun e1 =>
    es.filterMap fun e2 =>
      if exprSynEq e1.rhs e2.lhs then
        some ⟨e1.lhs, e1.strict || e2.strict, e2.rhs⟩
      else none
  t1eDedupEdges derived es

private def t1eClosureAux : Nat → List T1eIneqEdge → List T1eIneqEdge
  | 0, es => es
  | n + 1, es =>
    let next := t1eTransStep es
    if next.length == es.length then es
    else t1eClosureAux n next

private def t1eIsContradiction (e : T1eIneqEdge) : Bool :=
  e.strict && exprSynEq e.lhs e.rhs

private def t1eTransitiveFilter (filter : List Expr) : List Expr :=
  let base := filter.filterMap t1eExtractEdge
  let closed := t1eClosureAux base.length base
  if closed.any t1eIsContradiction then
    [.lit (.bool false)]
  else
    let novel := closed.filter fun e => !t1eHasEdge base e
    filter ++ novel.map t1eEdgeToExpr

private def t1eTransitiveSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (t1eTransitiveFilter filter) grp ord off lim
  | .unionAll names a b => .unionAll names a b

/-- `expr.transitive-pred`: inequality transitivity closure across `WHERE` clauses,
deriving implied `<` / `≤` bounds (including column-to-literal bounds) and collapsing
contradictory inequality cycles (`a < b ∧ b < a`) to `FALSE`. -/
def ineqTransitiveClosure (q : Query) : Query :=
  q.transformBottomUp (fun _ i => i) (fun _ s => t1eTransitiveSelect s) 0

private theorem t1eTransitiveSelect_outputNames :
    ∀ s : Select, (t1eTransitiveSelect s).outputNames = s.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem ineqTransitiveClosure_outputNames (q : Query) :
    (ineqTransitiveClosure q).outputNames = q.outputNames := by
  cases q with
  | mk d items froms filter grp ord off lim =>
    simp only [ineqTransitiveClosure, Select.transformBottomUp, t1eTransitiveSelect, Select.outputNames]
    induction items with
    | nil => rfl
    | cons it rest ih =>
      rcases it with ⟨e, n⟩
      simp [itemsTransformBottomUp, ih]
  | unionAll names a b =>
    simp [ineqTransitiveClosure, Select.transformBottomUp, t1eTransitiveSelect, Select.outputNames]

section IneqTransitiveSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem t1eEdgeHolds_iff (db : Tables α) (S : Stack α) (e : T1eIneqEdge) :
    isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true ↔
      ∃ va vb : α, evalExpr db S [] e.lhs = some va ∧ evalExpr db S [] e.rhs = some vb ∧
        if e.strict then Scalar.compare va vb = some .lt
        else (Scalar.compare va vb = some .lt ∨ Scalar.compare va vb = some .eq) := by
  simp only [t1eEdgeToExpr, evalExpr]
  cases ha : evalExpr db S [] e.lhs with
  | none => simp [cmpCell, isTrue, truthOf]
  | some va =>
    cases hb : evalExpr db S [] e.rhs with
    | none => simp [cmpCell, isTrue, truthOf]
    | some vb =>
      cases hst : e.strict with
      | true =>
        simp only [cmpCell, cmpVal, ↓reduceIte]
        cases hc : Scalar.compare va vb with
        | none => simp [isTrue, truthOf, hc]
        | some o => cases o <;> simp [isTrue, truthOf, Scalar.truth_ofBool, hc]
      | false =>
        simp only [cmpCell, cmpVal, Bool.false_eq_true, ↓reduceIte]
        cases hc : Scalar.compare va vb with
        | none => simp [isTrue, truthOf, hc]
        | some o => cases o <;> simp [isTrue, truthOf, Scalar.truth_ofBool, hc]

private theorem t1eExtractEdge_sound (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) {f : Expr} {e : T1eIneqEdge}
    (hx : t1eExtractEdge f = some e)
    (hf : isTrue (evalExpr db S [] f) = true) :
    isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true := by
  cases f with
  | cmp op a b =>
    cases op with
    | lt =>
      simp only [t1eExtractEdge, Option.some.injEq] at hx
      subst hx; exact hf
    | le =>
      simp only [t1eExtractEdge, Option.some.injEq] at hx
      subst hx; exact hf
    | gt =>
      simp only [t1eExtractEdge, Option.some.injEq] at hx
      subst hx
      rw [t1eEdgeHolds_iff]
      simp only [evalExpr] at hf
      cases ha : evalExpr db S [] a with
      | none => rw [ha] at hf; simp [cmpCell, isTrue, truthOf] at hf
      | some va =>
        cases hb : evalExpr db S [] b with
        | none => rw [ha, hb] at hf; simp [cmpCell, isTrue, truthOf] at hf
        | some vb =>
          rw [ha, hb] at hf
          simp only [cmpCell, cmpVal] at hf
          cases hc : Scalar.compare va vb with
          | none => rw [hc] at hf; simp [isTrue, truthOf] at hf
          | some o =>
            rw [hc] at hf
            cases o with
            | lt | eq => simp [isTrue, truthOf, Scalar.truth_ofBool] at hf
            | gt =>
              exact ⟨vb, va, rfl, rfl, hlaws.compare_swap va vb .gt hc⟩
    | ge =>
      simp only [t1eExtractEdge, Option.some.injEq] at hx
      subst hx
      rw [t1eEdgeHolds_iff]
      simp only [evalExpr] at hf
      cases ha : evalExpr db S [] a with
      | none => rw [ha] at hf; simp [cmpCell, isTrue, truthOf] at hf
      | some va =>
        cases hb : evalExpr db S [] b with
        | none => rw [ha, hb] at hf; simp [cmpCell, isTrue, truthOf] at hf
        | some vb =>
          rw [ha, hb] at hf
          simp only [cmpCell, cmpVal] at hf
          cases hc : Scalar.compare va vb with
          | none => rw [hc] at hf; simp [isTrue, truthOf] at hf
          | some o =>
            rw [hc] at hf
            cases o with
            | lt => simp [isTrue, truthOf, Scalar.truth_ofBool] at hf
            | eq => exact ⟨vb, va, rfl, rfl, .inr (hlaws.compare_swap va vb .eq hc)⟩
            | gt => exact ⟨vb, va, rfl, rfl, .inl (hlaws.compare_swap va vb .gt hc)⟩
    | eq | ne => simp [t1eExtractEdge] at hx
  | _ => simp [t1eExtractEdge] at hx

private theorem t1eEdge_trans (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) {e1 e2 : T1eIneqEdge}
    (h1 : isTrue (evalExpr db S [] (t1eEdgeToExpr e1)) = true)
    (h2 : isTrue (evalExpr db S [] (t1eEdgeToExpr e2)) = true)
    (hmid : e1.rhs = e2.lhs) :
    isTrue (evalExpr db S [] (t1eEdgeToExpr ⟨e1.lhs, e1.strict || e2.strict, e2.rhs⟩)) = true := by
  rw [t1eEdgeHolds_iff] at h1 h2 ⊢
  obtain ⟨va, vb, hva, hvb, hc1⟩ := h1
  obtain ⟨vb', vc, hvb', hvc, hc2⟩ := h2
  rw [hmid, hvb'] at hvb
  cases hvb
  refine ⟨va, vc, hva, hvc, ?_⟩
  cases hs1 : e1.strict <;> cases hs2 : e2.strict <;> simp only [hs1, hs2, Bool.or_true, Bool.true_or,
    Bool.false_or, ↓reduceIte, Bool.false_eq_true] at hc1 hc2 ⊢
  · exact hlaws.rangeOrder.compare_le_of_le_le va vb vc hc1 hc2
  · exact hlaws.rangeOrder.compare_lt_of_le_lt va vb vc hc1 hc2
  · exact hlaws.rangeOrder.compare_lt_of_lt_le va vb vc hc1 hc2
  · exact hlaws.rangeOrder.compare_lt_of_lt_le va vb vc hc1 (.inl hc2)

private theorem t1eDedupEdges_sound {P : T1eIneqEdge → Prop} :
    ∀ (xs acc : List T1eIneqEdge),
      (∀ e ∈ xs, P e) → (∀ e ∈ acc, P e) →
      ∀ e ∈ t1eDedupEdges xs acc, P e
  | [], acc, _, hacc, e, he => hacc e he
  | x :: xs, acc, hxs, hacc, e, he => by
    simp only [t1eDedupEdges] at he
    split at he
    · exact t1eDedupEdges_sound xs acc (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hacc e he
    · refine t1eDedupEdges_sound xs (acc ++ [x])
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) ?_ e he
      intro y hy
      rcases List.mem_append.mp hy with h1 | h2
      · exact hacc y h1
      · simp at h2; subst h2; exact hxs y (List.mem_cons_self ..)

private theorem t1eTransStep_sound (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) {es : List T1eIneqEdge}
    (hes : ∀ e ∈ es, isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true) :
    ∀ e ∈ t1eTransStep es, isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true := by
  unfold t1eTransStep
  refine t1eDedupEdges_sound _ es ?_ hes
  intro e he
  obtain ⟨e1, he1, he'⟩ := List.mem_flatMap.mp he
  obtain ⟨e2, he2, hcond⟩ := List.mem_filterMap.mp he'
  split at hcond
  · rename_i hsyn
    cases hcond
    exact t1eEdge_trans hlaws db S (hes e1 he1) (hes e2 he2) (exprSynEq_eq _ _ hsyn)
  · cases hcond

private theorem t1eClosureAux_sound (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ (n : Nat) (es : List T1eIneqEdge),
      (∀ e ∈ es, isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true) →
      ∀ e ∈ t1eClosureAux n es, isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true
  | 0, _, hes, e, he => hes e he
  | n + 1, es, hes, e, he => by
    simp only [t1eClosureAux] at he
    split at he
    · exact hes e he
    · exact t1eClosureAux_sound hlaws db S n (t1eTransStep es)
        (t1eTransStep_sound hlaws db S hes) e he

private theorem t1eContradiction_false (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) {e : T1eIneqEdge}
    (hc : t1eIsContradiction e = true)
    (hh : isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true) : False := by
  simp only [t1eIsContradiction, Bool.and_eq_true] at hc
  have heq := exprSynEq_eq e.lhs e.rhs hc.2
  rw [t1eEdgeHolds_iff] at hh
  obtain ⟨va, vb, hva, hvb, hcmp⟩ := hh
  rw [hc.1] at hcmp
  simp only [↓reduceIte] at hcmp
  rw [← heq, hva] at hvb
  cases hvb
  exact hlaws.compare_irrefl va hcmp

private theorem holdsAll_t1eTransitiveFilter (hlaws : IntRangeLaws α)
    (db : Tables α) (S : Stack α) (filter : List Expr) :
    holdsAll db S (t1eTransitiveFilter filter) = holdsAll db S filter := by
  unfold t1eTransitiveFilter
  dsimp only
  cases hf : holdsAll db S filter with
  | false =>
    split
    · simp [holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
    · simp [holdsAll_append, hf]
  | true =>
    have hall : ∀ e ∈ filter, isTrue (evalExpr db S [] e) = true := by
      rw [holdsAll_all, List.all_eq_true] at hf; exact hf
    have hbase : ∀ e ∈ filter.filterMap t1eExtractEdge,
        isTrue (evalExpr db S [] (t1eEdgeToExpr e)) = true := by
      intro e he
      obtain ⟨f, hfmem, hex⟩ := List.mem_filterMap.mp he
      exact t1eExtractEdge_sound hlaws db S hex (hall f hfmem)
    have hclosed := t1eClosureAux_sound hlaws db S
      (filter.filterMap t1eExtractEdge).length (filter.filterMap t1eExtractEdge) hbase
    split
    · rename_i hcon
      obtain ⟨e, hemem, hecon⟩ := List.any_eq_true.mp hcon
      exact False.elim (t1eContradiction_false hlaws db S hecon (hclosed e hemem))
    · rw [holdsAll_append, hf, Bool.true_and, holdsAll_all, List.all_eq_true]
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hclosed e (List.mem_filter.mp he).1

private theorem t1eTransitiveSelect_sound (hlaws : IntRangeLaws α) (db : Tables α)
    (S : Stack α) (s : Select) :
    evalSelect db S (t1eTransitiveSelect s) = evalSelect db S s := by
  cases s with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
    exact List.filter_congr fun lv _ => holdsAll_t1eTransitiveFilter hlaws db (S ++ [lv]) filter

/-- **`ineqTransitiveClosure_sound`**: `ineqTransitiveClosure` preserves `evalQuery db`
under `IntRangeLaws α`. -/
theorem ineqTransitiveClosure_sound (hlaws : IntRangeLaws α) (db : Tables α) (q : Query) :
    evalQuery db (ineqTransitiveClosure q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S s => t1eTransitiveSelect_sound hlaws db S s) [] q

end IneqTransitiveSound

/-! ## 3. `join.full-to-left`: `FULL OUTER JOIN → LEFT / RIGHT / INNER` -/

/-- Join kind for outer-join simplification. -/
inductive JoinKind where
  | inner
  | left
  | right
  | full
  deriving DecidableEq, Repr

/-- Bag-semantics `INNER JOIN` of `left` and `right` on `onPred`. -/
def evalInnerJoin (left right : List (Row α)) (onPred : Row α → Row α → Bool) :
    List (Row α × Row α) :=
  left.flatMap fun l => (right.filter fun r => onPred l r).map fun r => (l, r)

/-- Bag-semantics `LEFT OUTER JOIN`: unmatched `left` rows are padded with `nullRow` on the right. -/
def evalLeftOuterJoin (left right : List (Row α)) (onPred : Row α → Row α → Bool) :
    List (Row α × Row α) :=
  left.flatMap fun l =>
    let ms := (right.filter fun r => onPred l r).map fun r => (l, r)
    if ms.isEmpty then [(l, nullRow)] else ms

/-- Bag-semantics `RIGHT OUTER JOIN`: matched pairs plus unmatched `right` rows padded with
`nullRow` on the left. -/
def evalRightOuterJoin (left right : List (Row α)) (onPred : Row α → Row α → Bool) :
    List (Row α × Row α) :=
  evalInnerJoin left right onPred ++
    (right.filter fun r => !(left.any fun l => onPred l r)).map fun r => (nullRow, r)

/-- Bag-semantics `FULL OUTER JOIN`: `LEFT OUTER JOIN` rows plus unmatched `right` rows
padded with `nullRow` on the left. -/
def evalFullOuterJoin (left right : List (Row α)) (onPred : Row α → Row α → Bool) :
    List (Row α × Row α) :=
  evalLeftOuterJoin left right onPred ++
    (right.filter fun r => !(left.any fun l => onPred l r)).map fun r => (nullRow, r)

/-- Dispatch join evaluation by `JoinKind`. -/
def evalJoin : JoinKind → List (Row α) → List (Row α) → (Row α → Row α → Bool) → List (Row α × Row α)
  | .inner => evalInnerJoin
  | .left => evalLeftOuterJoin
  | .right => evalRightOuterJoin
  | .full => evalFullOuterJoin

/-- Simplify a `FULL OUTER JOIN` given whether the outer `WHERE` filter rejects NULLs on the
left side (`rejectsLeftNull`) and/or right side (`rejectsRightNull`):
- Rejects both → `INNER JOIN`
- Rejects left NULLs (eliminating `(nullRow, r)`) → `LEFT OUTER JOIN`
- Rejects right NULLs (eliminating `(l, nullRow)`) → `RIGHT OUTER JOIN`
- Rejects neither → `FULL OUTER JOIN` -/
def simplifyFullOuterJoin (rejectsLeftNull rejectsRightNull : Bool) : JoinKind :=
  match rejectsLeftNull, rejectsRightNull with
  | true, true => .inner
  | true, false => .left
  | false, true => .right
  | false, false => .full

section FullOuterJoinSound

private theorem t1eFilter_leftOuter_eq_inner (left right : List (Row α))
    (onPred : Row α → Row α → Bool) (outerFilter : Row α × Row α → Bool)
    (hright : ∀ l : Row α, outerFilter (l, nullRow) = false) :
    (evalLeftOuterJoin left right onPred).filter outerFilter =
      (evalInnerJoin left right onPred).filter outerFilter := by
  simp only [evalLeftOuterJoin, evalInnerJoin, List.filter_flatMap]
  congr 1; funext l
  cases hm : (right.filter fun r => onPred l r).map (fun r => (l, r)) with
  | nil => simp [hright]
  | cons p ps => simp

private theorem t1eFilter_unmatchedRight_nil (left right : List (Row α))
    (onPred : Row α → Row α → Bool) (outerFilter : Row α × Row α → Bool)
    (hleft : ∀ r : Row α, outerFilter (nullRow, r) = false) :
    ((right.filter fun r => !(left.any fun l => onPred l r)).map fun r => (nullRow, r)).filter
      outerFilter = [] := by
  induction right with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.filter_cons, hleft]
      exact ih
    · exact ih

/-- **`fullToLeft_sound`**: when the outer filter rejects NULL-padded left rows
(`∀ r, outerFilter (nullRow, r) = false`), `FULL OUTER JOIN` simplifies to `LEFT OUTER JOIN`. -/
theorem fullToLeft_sound (left right : List (Row α))
    (onPred : Row α → Row α → Bool) (outerFilter : Row α × Row α → Bool)
    (hleft : ∀ r : Row α, outerFilter (nullRow, r) = false) :
    (evalFullOuterJoin left right onPred).filter outerFilter =
      (evalLeftOuterJoin left right onPred).filter outerFilter := by
  simp only [evalFullOuterJoin, List.filter_append,
    t1eFilter_unmatchedRight_nil left right onPred outerFilter hleft, List.append_nil]

/-- **`fullToRight_sound`**: when the outer filter rejects NULL-padded right rows
(`∀ l, outerFilter (l, nullRow) = false`), `FULL OUTER JOIN` simplifies to `RIGHT OUTER JOIN`. -/
theorem fullToRight_sound (left right : List (Row α))
    (onPred : Row α → Row α → Bool) (outerFilter : Row α × Row α → Bool)
    (hright : ∀ l : Row α, outerFilter (l, nullRow) = false) :
    (evalFullOuterJoin left right onPred).filter outerFilter =
      (evalRightOuterJoin left right onPred).filter outerFilter := by
  simp only [evalFullOuterJoin, evalRightOuterJoin, List.filter_append,
    t1eFilter_leftOuter_eq_inner left right onPred outerFilter hright]

/-- **`fullToInner_sound`**: when the outer filter rejects both NULL-padded left rows and
NULL-padded right rows, `FULL OUTER JOIN` simplifies to `INNER JOIN`. -/
theorem fullToInner_sound (left right : List (Row α))
    (onPred : Row α → Row α → Bool) (outerFilter : Row α × Row α → Bool)
    (hleft : ∀ r : Row α, outerFilter (nullRow, r) = false)
    (hright : ∀ l : Row α, outerFilter (l, nullRow) = false) :
    (evalFullOuterJoin left right onPred).filter outerFilter =
      (evalInnerJoin left right onPred).filter outerFilter := by
  rw [fullToLeft_sound left right onPred outerFilter hleft,
      t1eFilter_leftOuter_eq_inner left right onPred outerFilter hright]

/-- **`simplifyFullOuterJoin_sound`**: unified soundness theorem for `simplifyFullOuterJoin`. -/
theorem simplifyFullOuterJoin_sound (left right : List (Row α))
    (onPred : Row α → Row α → Bool) (outerFilter : Row α × Row α → Bool)
    (rejectsLeftNull rejectsRightNull : Bool)
    (hleft : rejectsLeftNull = true → ∀ r : Row α, outerFilter (nullRow, r) = false)
    (hright : rejectsRightNull = true → ∀ l : Row α, outerFilter (l, nullRow) = false) :
    (evalJoin (simplifyFullOuterJoin rejectsLeftNull rejectsRightNull) left right onPred).filter
        outerFilter =
      (evalFullOuterJoin left right onPred).filter outerFilter := by
  cases rejectsLeftNull <;> cases rejectsRightNull
  · rfl
  · exact (fullToRight_sound left right onPred outerFilter (hright rfl)).symm
  · exact (fullToLeft_sound left right onPred outerFilter (hleft rfl)).symm
  · exact (fullToInner_sound left right onPred outerFilter (hleft rfl) (hright rfl)).symm

end FullOuterJoinSound

/-! ## 4. `subq.any-all`: `NOT IN` / `<> ALL` 3-Valued NULL Semantics -/

section SubqNotIn
variable {α : Type} [DecidableEq α]

/-- Exact SQL 3-valued `x IN ys` (`x = ANY ys`):
- `ys = []` → `some false`
- if `x = some vx` and `some vx ∈ ys` → `some true`
- else if `x = none` or `none ∈ ys` → `none`
- else → `some false` -/
def evalIn (x : Option α) : List (Option α) → Option Bool
  | [] => some false
  | y :: ys =>
    let eq := match x, y with
      | some vx, some vy => some (decide (vx = vy))
      | _, _ => none
    or3 eq (evalIn x ys)

/-- Exact SQL 3-valued `x NOT IN ys` (`x <> ALL ys`):
- `ys = []` → `some true`
- if `x = some vx` and `some vx ∈ ys` → `some false`
- else if `x = none` or `none ∈ ys` → `none`
- else → `some true` -/
def evalNotIn (x : Option α) : List (Option α) → Option Bool
  | [] => some true
  | y :: ys =>
    let neq := match x, y with
      | some vx, some vy => some (decide (vx ≠ vy))
      | _, _ => none
    and3 neq (evalNotIn x ys)

/-- **`notIn_empty_true`**: `x NOT IN ()` is always `TRUE` (even when `x` is `NULL`). -/
theorem notIn_empty_true (x : Option α) : evalNotIn x [] = some true := rfl

/-- **`notIn_eq_not_in`**: `x NOT IN ys` is the exact 3VL negation of `x IN ys`. -/
theorem notIn_eq_not_in (x : Option α) :
    ∀ ys : List (Option α), evalNotIn x ys = not3 (evalIn x ys)
  | [] => rfl
  | y :: ys => by
    simp only [evalNotIn, evalIn, t1eNot3_or3, notIn_eq_not_in x ys]
    congr 1
    cases x <;> cases y <;> simp [not3]

private theorem t1eAnd3_eq_some_true {a b : Option Bool} :
    and3 a b = some true ↔ a = some true ∧ b = some true := by
  cases a with
  | none => cases b with | none => simp [and3] | some y => cases y <;> simp [and3]
  | some x => cases x <;> cases b with | none => simp [and3] | some y => cases y <;> simp [and3]

private theorem t1eEvalNotIn_nonEmpty_true (x : Option α) :
    ∀ (y : Option α) (ys : List (Option α)),
      evalNotIn x (y :: ys) = some true ↔
        x ≠ none ∧ (∀ z ∈ y :: ys, z ≠ none ∧ z ≠ x)
  | y, [] => by
    simp only [evalNotIn, t1eAnd3_eq_some_true, and_true, List.mem_singleton, forall_eq]
    cases x with
    | none => simp
    | some vx =>
      cases y with
      | none => simp
      | some vy =>
        simp only [Option.some.injEq, decide_eq_true_eq, ne_eq, reduceCtorEq, not_false_eq_true,
          true_and]
        exact ⟨fun h heq => h heq.symm, fun h heq => h heq.symm⟩
  | y, z :: zs => by
    cases x with
    | none => simp [evalNotIn, t1eAnd3_eq_some_true]
    | some vx =>
      cases y with
      | none => simp [evalNotIn, t1eAnd3_eq_some_true]
      | some vy =>
        rw [evalNotIn, t1eAnd3_eq_some_true, t1eEvalNotIn_nonEmpty_true (some vx) z zs]
        constructor
        · rintro ⟨hxy, _, hrest⟩
          refine ⟨Option.noConfusion, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · simp at hxy
            exact ⟨Option.noConfusion, fun heq => hxy (Option.some.inj heq).symm⟩
          · exact hrest w hw'
        · rintro ⟨_, hall⟩
          have hvy := hall (some vy) (List.mem_cons_self ..)
          refine ⟨?_, Option.noConfusion, fun w hw => hall w (List.mem_cons_of_mem _ hw)⟩
          simp
          exact fun heq => hvy.2 (congrArg some heq.symm)

/-- **`notIn_nullSafe_antiJoin`**: exact characterization of when `x NOT IN ys` evaluates to
`TRUE` in SQL 3-valued logic: either `ys` is empty, or `x` is non-NULL and every element of
`ys` is non-NULL and distinct from `x`. -/
theorem notIn_nullSafe_antiJoin (x : Option α) (ys : List (Option α)) :
    evalNotIn x ys = some true ↔
      (ys = [] ∨ (x ≠ none ∧ ∀ y ∈ ys, y ≠ none ∧ y ≠ x)) := by
  cases ys with
  | nil => simp [evalNotIn]
  | cons y rest =>
    simp only [reduceCtorEq, false_or]
    exact t1eEvalNotIn_nonEmpty_true x y rest

/-- **`notIn_eq_notExists_of_nonNull`**: when `x` and every element of `ys` are non-NULL,
`NOT IN` is equivalent to `¬ (x ∈ ys)`, justifying lowering `NOT IN` to `NOT EXISTS` / anti-join. -/
theorem notIn_eq_notExists_of_nonNull (x : Option α) (ys : List (Option α))
    (hx : x ≠ none) (hys : ∀ y ∈ ys, y ≠ none) :
    evalNotIn x ys = some true ↔ x ∉ ys := by
  rw [notIn_nullSafe_antiJoin]
  constructor
  · rintro (rfl | ⟨_, hall⟩) hmem
    · cases hmem
    · exact (hall x hmem).2 rfl
  · intro hnotmem
    right
    refine ⟨hx, fun y hy => ⟨hys y hy, fun heq => hnotmem (heq ▸ hy)⟩⟩

private theorem t1eEvalNotIn_none_mem {x : Option α} :
    ∀ {ys : List (Option α)}, x ∉ ys → none ∈ ys → evalNotIn x ys = none
  | [], _, hnone => by cases hnone
  | y :: ys, hnotmem, hnone => by
    simp only [evalNotIn]
    have hxy : y ≠ x := fun h => hnotmem (h ▸ List.mem_cons_self ..)
    have hnotmem' : x ∉ ys := fun h => hnotmem (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hnone with rfl | hnone'
    · -- y = none
      have hxne : x ≠ none := fun h => hxy h.symm
      cases hx : x with
      | none => exact absurd hx hxne
      | some vx =>
        -- `neq = none`; need `evalNotIn (some vx) ys ≠ some false`, which holds since `some vx ∉ ys`
        have hnotFalse : evalNotIn (some vx) ys ≠ some false := by
          rw [hx] at hnotmem'
          clear hnone hxy hx hnotmem hxne
          induction ys with
          | nil => simp [evalNotIn]
          | cons z zs ih =>
            simp only [evalNotIn]
            have hxz : z ≠ some vx := fun h => hnotmem' (h ▸ List.mem_cons_self ..)
            have hih := ih (fun h => hnotmem' (List.mem_cons_of_mem _ h))
            cases z with
            | none =>
              cases hr : evalNotIn (some vx) zs with
              | none => simp [and3]
              | some b => cases b with
                | true => simp [and3]
                | false => exact absurd hr hih
            | some vz =>
              have hne : vx ≠ vz := fun h => hxz (congrArg some h.symm)
              cases hr : evalNotIn (some vx) zs with
              | none => simp [hne, and3]
              | some b => cases b with
                | true => simp [hne, and3]
                | false => exact absurd hr hih
        cases hr : evalNotIn (some vx) ys with
        | none => rfl
        | some b =>
          cases b with
          | true => rfl
          | false => exact absurd hr hnotFalse
    · -- none ∈ ys
      have ih := t1eEvalNotIn_none_mem hnotmem' hnone'
      rw [ih]
      cases x with
      | none => rfl
      | some vx =>
        cases y with
        | none => rfl
        | some vy =>
          have hne : vx ≠ vy := fun h => hxy (congrArg some h.symm)
          simp [hne, and3]

/-- **`notIn_null_poison`**: when `NULL ∈ ys` and `x ∉ ys`, `evalNotIn x ys = none`
(never `some true`), formally proving why `NOT IN` cannot blindly lower to `NOT EXISTS`
without `NOT NULL` guarantees. -/
theorem notIn_null_poison (x : Option α) (ys : List (Option α))
    (hnull : none ∈ ys) (hnotmem : x ∉ ys) :
    evalNotIn x ys = none :=
  t1eEvalNotIn_none_mem hnotmem hnull

end SubqNotIn

end CypherLean.Sql
