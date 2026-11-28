import CypherLean.Proof.HopWitness

/-!
# Certifying a rewrite: swapping adjacent filters

`WHERE c₁` over `WHERE c₂` and the other way round give the same rows, with the
same multiplicities and in the same order. This holds for any input, duplicates
included, and any predicates. A row is kept when its predicate is TRUE; FALSE and
NULL both drop it. If either predicate lies outside the modeled fragment, both
sides are undefined.

* `eval_filter_swap`: the swap, in the Graph IR semantics.
* `eval_filter_and`: both equal one filter on `c₁ AND c₂` under three-valued AND.
* `filter_not_partition`: why three-valued logic matters: `WHERE c` and
  `WHERE NOT c` together miss exactly the rows where `c` is NULL.
* `eval_plug`: an equivalence of subplans carries through any surrounding plan.
* `certify_rewrite`: so, for every database satisfying the key discipline, the
  SQL the lowerer emits for the two plans returns identical results.
  `filter_swap_sql` applies it to the swap.
-/

namespace CypherLean

open GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

def keepG (f : Den α) (x : BRow α) : Bool := truthG (f x) == some true

/-! ## The swap -/

theorem eval_filter_swap (G : PGraph α) (c₁ c₂ : Expr) (input : Node) (r : BRow α) :
    eval G (.graphFilter c₁ (.graphFilter c₂ input)) r = eval G (.graphFilter c₂ (.graphFilter c₁ input)) r := by
  simp only [eval, Option.bind_eq_bind]
  cases h₁ : denote (α := α) c₁ <;> cases h₂ : denote (α := α) c₂ <;> cases eval G input r <;>
    simp [List.filter_filter, Bool.and_comm]

theorem eval_filter_and (G : PGraph α) (c₁ c₂ : Expr) (input : Node) (r : BRow α) :
    eval G (.graphFilter c₁ (.graphFilter c₂ input)) r = eval G (.graphFilter (.binary .and c₁ c₂) input) r := by
  simp only [eval, Option.bind_eq_bind]
  cases h₁ : denote (α := α) c₁ <;> cases h₂ : denote (α := α) c₂ <;>
    simp [denote, h₁, h₂, cmpOfBinary, arithOfBinary, Option.bind_eq_bind]
  rename_i f₁ f₂
  cases eval G input r with
  | none => rfl
  | some rows =>
    simp only [Option.some_bind, List.filter_filter]
    congr 2; funext x
    have := isTrue_andCell (cellOf (f₁ x)) (cellOf (f₂ x))
    simp only [isTrue, truthG, cellOf_ofCell] at this ⊢
    simp [this, Bool.and_comm]

/-! ## Three-valued logic: `c` and `NOT c` do not partition -/

theorem truthOf_notCell (x : Option α) : truthOf (notCell x) = not3 (truthOf x) := by
  unfold notCell boolCell
  generalize truthOf x = t
  cases t with
  | none => rfl
  | some b => simp [not3, truthOf, Scalar.truth_ofBool]

theorem partition_count (t : BRow α → Option Bool) :
    ∀ rows : List (BRow α),
      (rows.filter fun x => t x == some true).length + (rows.filter fun x => not3 (t x) == some true).length +
        (rows.filter fun x => t x == none).length = rows.length
  | [] => rfl
  | x :: xs => by
    have ih := partition_count t xs
    have n0 : not3 none = none := rfl
    have n1 : not3 (some false) = some true := rfl
    have n2 : not3 (some true) = some false := rfl
    rcases h : t x with _ | _ | _ <;> simp [List.filter_cons, h, n0, n1, n2] <;> omega

theorem filter_not_partition (G : PGraph α) (c : Expr) (input : Node) (r : BRow α) {f : Den α}
    (hf : denote c = some f) {rows : List (BRow α)} (hrows : eval G input r = some rows) :
    ∃ yes no, eval G (.graphFilter c input) r = some yes ∧ eval G (.graphFilter (.not c) input) r = some no ∧
      yes.length + no.length + (rows.filter fun x => truthG (f x) == none).length = rows.length := by
  refine ⟨_, _, by simp [eval, hf, hrows, Option.bind_eq_bind]; rfl,
    by simp [eval, denote, hf, hrows, Option.bind_eq_bind]; rfl, ?_⟩
  have := partition_count (fun x => truthG (f x)) rows
  simpa [truthG, cellOf_ofCell, truthOf_notCell] using this

/-! ## Equivalences carry through any surrounding plan -/

/-- A plan with one hole below its `GraphReturn`. -/
inductive NCtx where
  | hole
  | expand (s : ExpandSpec) (C : NCtx)
  | filter (c : Expr) (C : NCtx)
  | project (mode : ProjectMode) (items : List ProjectionItem) (ep : ProjectErrorPolicy) (C : NCtx)
  | applyL (kind : ApplyKind) (corr outs : List String) (om : OptionalMissing) (C : NCtx) (right : Node)
  | applyR (kind : ApplyKind) (corr outs : List String) (om : OptionalMissing) (left : Node) (C : NCtx)
  | distinct (keys : List String) (mode : DistinctMode) (bulk : DistinctBulk) (C : NCtx)
  | sort (keys : List SortKey) (C : NCtx)
  | slice (offset : Nat) (fetch tail : Option Nat) (C : NCtx)
  | aggregate (group : List ProjectionItem) (aggs : List AggCall) (fields : List String) (C : NCtx)
  | collect (value : Expr) (distinct : Bool) (order : List SortKey) (alias : String) (C : NCtx)
  | quantifier (kind : QuantifierKind) (item : String) (inputExpr pred : Expr) (output : String) (C : NCtx)

def NCtx.plug : NCtx → Node → Node
  | .hole, n => n
  | .expand s C, n => .graphExpand s (C.plug n)
  | .filter c C, n => .graphFilter c (C.plug n)
  | .project mode items ep C, n => .graphProject mode items ep (C.plug n)
  | .applyL kind corr outs om C right, n => .graphApply kind corr outs om (C.plug n) right
  | .applyR kind corr outs om left C, n => .graphApply kind corr outs om left (C.plug n)
  | .distinct keys mode bulk C, n => .graphDistinct keys mode bulk (C.plug n)
  | .sort keys C, n => .graphSort keys (C.plug n)
  | .slice off fetch tail C, n => .graphSlice off fetch tail (C.plug n)
  | .aggregate group aggs fields C, n => .graphAggregate group aggs fields (C.plug n)
  | .collect value d order al C, n => .graphCollect value d order al (C.plug n)
  | .quantifier kind item e pred output C, n => .graphQuantifier kind item e pred output (C.plug n)

/-- Two subplans with the same rows from every seed, on graph `G`. -/
def EvalEq (G : PGraph α) (n n' : Node) : Prop := ∀ r, eval G n r = eval G n' r

theorem eval_plug {G : PGraph α} {n n' : Node} (h : EvalEq G n n') : ∀ C : NCtx, EvalEq G (C.plug n) (C.plug n')
  | .hole => by intro r; simpa only [NCtx.plug] using h r
  | .expand s C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .filter c C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .project mode items ep C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .applyL kind corr outs om C right => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .applyR kind corr outs om left C => by intro r; simp only [NCtx.plug, eval, eval_plug h C _]
  | .distinct keys mode bulk C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .sort keys C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .slice off fetch tail C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .aggregate group aggs fields C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .collect value d order al C => by intro r; simp only [NCtx.plug, eval, eval_plug h C r]
  | .quantifier kind item e pred output C => by
    intro r; cases e <;> simp only [NCtx.plug, eval, eval_plug h C r]

def ctxPlan (policy : Policy) (fields : List String) (C : NCtx) (n : Node) : Plan :=
  ⟨policy, .graphReturn fields .rowSet (C.plug n)⟩

theorem run_plug {G : PGraph α} {n n' : Node} (h : EvalEq G n n') (policy : Policy) (fields : List String)
    (C : NCtx) : run G (ctxPlan policy fields C n) = run G (ctxPlan policy fields C n') := by
  simp only [run, ctxPlan, runQuery, runReturn, eval_plug h C emptyRow]

theorem map_outS_inj : ∀ {xs ys : List (Sql.OutRow α)}, xs.map outS = ys.map outS → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [outS_injective h.1, map_outS_inj h.2]

/-- A rewrite that preserves the Graph IR rows of a subplan on every mapped
graph is certified for SQL: wherever it sits in the plan, the SQL the lowerer
emits before and after returns identical results (same rows, multiplicities and
order) on every database satisfying the key discipline. -/
theorem certify_rewrite {m : Mapping} {n n' : Node} (heq : ∀ (db : Tables α), EvalEq (graphOf m db) n n')
    {policy : Policy} {fields : List String} {C : NCtx} {q q' : Sql.Query}
    (hq : lowerPlan m (ctxPlan policy fields C n) = .ok q) (hq' : lowerPlan m (ctxPlan policy fields C n') = .ok q')
    {db : Tables α} (hv : ValidDb m db) :
    Sql.evalQuery db q = Sql.evalQuery db q' := by
  have h := lowerPlan_correct hv _ q hq
  have h' := lowerPlan_correct hv _ q' hq'
  rw [run_plug (heq db) policy fields C, h'] at h
  exact map_outS_inj (Option.some.inj h).symm

theorem filter_swap_sql {m : Mapping} {c₁ c₂ : Expr} {input : Node} {policy : Policy} {fields : List String}
    {C : NCtx} {q q' : Sql.Query}
    (hq : lowerPlan m (ctxPlan policy fields C (.graphFilter c₁ (.graphFilter c₂ input))) = .ok q)
    (hq' : lowerPlan m (ctxPlan policy fields C (.graphFilter c₂ (.graphFilter c₁ input))) = .ok q')
    {db : Tables α} (hv : ValidDb m db) :
    Sql.evalQuery db q = Sql.evalQuery db q' :=
  certify_rewrite (fun db r => eval_filter_swap (graphOf m db) c₁ c₂ input r) hq hq' hv

theorem filter_and_sql {m : Mapping} {c₁ c₂ : Expr} {input : Node} {policy : Policy} {fields : List String}
    {C : NCtx} {q q' : Sql.Query}
    (hq : lowerPlan m (ctxPlan policy fields C (.graphFilter c₁ (.graphFilter c₂ input))) = .ok q)
    (hq' : lowerPlan m (ctxPlan policy fields C (.graphFilter (.binary .and c₁ c₂) input)) = .ok q')
    {db : Tables α} (hv : ValidDb m db) :
    Sql.evalQuery db q = Sql.evalQuery db q' :=
  certify_rewrite (fun db r => eval_filter_and (graphOf m db) c₁ c₂ input r) hq hq' hv

end CypherLean
