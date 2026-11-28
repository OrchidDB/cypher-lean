import CypherLean.Proof.HopWitness

/-!
# OPTIONAL MATCH: the exact boundary

`MATCH … OPTIONAL MATCH (a)-[:T]->(b:B) [WHERE c] RETURN b.p` is an optional
apply whose right side is one hop from `a`, optionally filtered. For each
*occurrence* of a left row `l` (duplicates included), let `ws` be the hops from
`l.a` that survive `c`:

* `ws = []` gives exactly one row, with `b` NULL;
* otherwise each surviving hop gives one row, with `b` its target.

`opt_run` states this for the Graph IR semantics. `filter_moved` compares the
same predicate placed after the OPTIONAL MATCH (`WHERE` on the whole row).
If the predicate reads only `a` and `b` and is never true when `b` is NULL,
the outer placement keeps the surviving hops and drops the padded rows. The two
results are equal exactly when every left occurrence keeps a match. Each
occurrence without one adds one row to the inner placement.
`filter_moved_sql` moves the row-count difference to any SQL the lowerer
emits for the two plans.
-/

namespace CypherLean

open GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

/-! ## Plans -/

def optRight (graph a b : String) (dir : Direction) (rt lb : LabelExpr) : Option Expr → Node
  | none => .graphExpand (hopSpec graph a b dir rt lb) (.graphCorrelate [a])
  | some c => .graphFilter c (.graphExpand (hopSpec graph a b dir rt lb) (.graphCorrelate [a]))

def optApply (left : Node) (graph a b : String) (dir : Direction) (rt lb : LabelExpr) (c : Option Expr) : Node :=
  .graphApply .optional [a] [b] .null left (optRight graph a b dir rt lb c)

def retProp (b property alias : String) (input : Node) : Node :=
  .graphReturn [alias] .rowSet
    (.graphProject .replaceScope [⟨alias, .property b property .nullOnMissing⟩] .propagateError input)

/-- `… OPTIONAL MATCH (a)-[:rt]->(b:lb) WHERE c RETURN b.property AS alias`. -/
def optPlan (policy : Policy) (left : Node) (graph a b : String) (dir : Direction) (rt lb : LabelExpr)
    (c : Option Expr) (property alias : String) : Plan :=
  ⟨policy, retProp b property alias (optApply left graph a b dir rt lb c)⟩

/-- `… OPTIONAL MATCH (a)-[:rt]->(b:lb) WITH * WHERE c RETURN b.property AS alias`. -/
def optAfterPlan (policy : Policy) (left : Node) (graph a b : String) (dir : Direction) (rt lb : LabelExpr)
    (c : Expr) (property alias : String) : Plan :=
  ⟨policy, retProp b property alias (.graphFilter c (optApply left graph a b dir rt lb none))⟩

/-! ## Witness lists -/

/-- The hops from a bound value: relationship and target. A non-node has none. -/
def hopPairs (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) : GVal α → List (GEdge α × GNode α)
  | .node n => (hopEdges G dir rt n).flatMap fun e => (hopTargets G dir lb e).map fun t => (e, t)
  | _ => []

def keepOf (fo : Option (Den α)) (r : BRow α) : Bool :=
  match fo with
  | none => true
  | some f => truthG (f r) == some true

def denoteCond : Option Expr → Option (Option (Den α))
  | none => some none
  | some c => (denote c).map some

/-- The hops from left row `l` that survive the optional part's predicate,
which sees `l` restricted to `a`, extended with `b`. -/
def optPairs (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) (fo : Option (Den α)) (a b : String)
    (l : BRow α) : List (GEdge α × GNode α) :=
  (hopPairs G dir rt lb (l a)).filter fun w => keepOf fo (setB (restrict l [a]) b (.node w.2))

/-- The rows one left occurrence contributes. -/
def optPart (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) (fo : Option (Den α)) (a b : String)
    (l : BRow α) : List (BRow α) :=
  let ws := optPairs G dir rt lb fo a b l
  if ws.isEmpty then [setB l b .null] else ws.map fun w => setB l b (.node w.2)

/-! ## Semantics -/

theorem expandRow_hop (G : PGraph α) (graph a b : String) (dir : Direction) (rt lb : LabelExpr)
    (r : BRow α) :
    expandRow G (hopSpec graph a b dir rt lb) r =
      (hopPairs G dir rt lb (r a)).map fun w => setB r b (.node w.2) := by
  cases hra : r a with
  | node n =>
    rw [expandRow_node (n := n) (by simpa [hopSpec] using hra)]
    rw [flatMap_filter_nil (p := fun e => labelMatch rt e.type && (ends dir e).1.1 == n.label &&
        keyEq n.key (ends dir e).1.2)]
    · simp only [hopPairs, hopEdges, List.map_flatMap, List.map_map]
      apply flatMap_congr'
      intro e he
      have hc := (List.mem_filter.mp he).2
      simp only [Bool.and_eq_true] at hc
      simp [hopStep, hopSpec, historyOf, hc, hopTargets, Function.comp_def]
    · intro e _ hf
      simp only [hopStep, hopSpec, historyOf]
      simp_all
  | null => simp [expandRow, hopSpec, hra, hopPairs]
  | edge e => simp [expandRow, hopSpec, hra, hopPairs]
  | scalar x => simp [expandRow, hopSpec, hra, hopPairs]
  | path es => simp [expandRow, hopSpec, hra, hopPairs]
  | gpath _ _ => simp [expandRow, hopSpec, hra, hopPairs]
  | list _ => simp [expandRow, hopSpec, hra, hopPairs]
  | map _ => simp [expandRow, hopSpec, hra, hopPairs]

theorem restrict_self (l : BRow α) (a : String) : restrict l [a] a = l a := by simp [restrict]

theorem eval_optRight (G : PGraph α) (graph a b : String) {dir : Direction} (hd : dir = .out ∨ dir = .inbound)
    (rt lb : LabelExpr) {c : Option Expr} {fo : Option (Den α)} (hc : denoteCond c = some fo) (l : BRow α) :
    eval G (optRight graph a b dir rt lb c) (restrict l [a]) =
      some ((optPairs G dir rt lb fo a b l).map fun w => setB (restrict l [a]) b (.node w.2)) := by
  have hsup : expandSupported (hopSpec graph a b dir rt lb) = true := by
    rcases hd with rfl | rfl <;> rfl
  have hsingle : singleHop (hopSpec graph a b dir rt lb) = true := rfl
  have hexp : eval G (.graphExpand (hopSpec graph a b dir rt lb) (.graphCorrelate [a])) (restrict l [a]) =
      some ((hopPairs G dir rt lb (l a)).map fun w => setB (restrict l [a]) b (.node w.2)) := by
    simp [eval, hsup, hsingle, expandRow_hop, restrict_self]
  cases c with
  | none =>
    simp only [denoteCond, Option.some.injEq] at hc
    subst hc
    have keep (xs : List (GEdge α × GNode α)) : xs.filter (fun _ => true) = xs :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    simp [optRight, hexp, optPairs, keepOf, keep]
  | some c =>
    simp only [denoteCond, Option.map_eq_some'] at hc
    obtain ⟨f, hf, rfl⟩ := hc
    simp [optRight, eval, hf, hsup, hsingle, expandRow_hop, restrict_self, optPairs, keepOf,
      List.filter_map, Function.comp_def]

theorem merge_setB (l : BRow α) (a b : String) (v : GVal α) :
    merge l (setB (restrict l [a]) b v) [b] = setB l b v := by
  funext x; by_cases h : x = b <;> simp [merge, setB, h]

theorem merge_empty (l : BRow α) (b : String) : merge l emptyRow [b] = setB l b .null := by
  funext x; by_cases h : x = b <;> simp [merge, setB, emptyRow, h]

theorem mapM_some {l : List β} {f : β → Option γ} {g : β → γ} (h : ∀ x ∈ l, f x = some (g x)) :
    l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem eval_optApply (G : PGraph α) (left : Node) (graph a b : String) {dir : Direction}
    (hd : dir = .out ∨ dir = .inbound) (rt lb : LabelExpr) {c : Option Expr} {fo : Option (Den α)}
    (hc : denoteCond c = some fo) (r : BRow α) :
    eval G (optApply left graph a b dir rt lb c) r =
      (eval G left r).map fun ls => ls.flatMap (optPart G dir rt lb fo a b) := by
  simp only [optApply, eval, if_true, Option.bind_eq_bind]
  cases eval G left r with
  | none => rfl
  | some ls =>
    simp only [Option.some_bind, Option.map_some']
    rw [mapM_some (g := optPart G dir rt lb fo a b)]
    · simp [List.flatMap_def]
    · intro l _
      rw [eval_optRight G graph a b hd rt lb hc l]
      by_cases h : optPairs G dir rt lb fo a b l = []
      · simp [applyRows, optPart, h, merge_empty]
      · simp [applyRows, optPart, h, List.map_map, Function.comp_def, merge_setB, List.isEmpty_iff]

theorem eval_project (G : PGraph α) (b property alias : String) (input : Node) (r : BRow α) :
    eval G (.graphProject .replaceScope [⟨alias, .property b property .nullOnMissing⟩] .propagateError input) r =
      (eval G input r).map (List.map (projectRow [(alias, fun x => readProp (x b) property)])) := by
  simp only [eval, denote, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.map_some', ↓reduceIte, and_self]
  cases eval G input r <;> rfl

theorem readProp_setB (l : BRow α) (b property : String) (v : GVal α) :
    readProp (setB l b v b) property = readProp v property := by simp [setB]

/-- The OPTIONAL MATCH boundary, over any left input. -/
theorem opt_run (G : PGraph α) {policy : Policy} (hp : policySupported policy) (left : Node)
    (graph a b : String) {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (rt lb : LabelExpr)
    {c : Option Expr} {fo : Option (Den α)} (hc : denoteCond c = some fo) (property alias : String) :
    run G (optPlan policy left graph a b dir rt lb c property alias) =
      (eval G left emptyRow).map fun ls =>
        (ls.flatMap (optPart G dir rt lb fo a b)).map fun x => [(alias, readProp (x b) property)] := by
  simp only [run, hp, if_true, optPlan, retProp, runQuery, runReturn, eval_project,
    eval_optApply G left graph a b hd rt lb hc]
  cases eval G left emptyRow <;> simp [List.map_map, Function.comp_def, projectRow]

/-- Per occurrence: no surviving hop gives exactly one NULL row. -/
theorem optPart_none {G : PGraph α} {dir : Direction} {rt lb : LabelExpr} {fo : Option (Den α)} {a b : String}
    {l : BRow α} (h : optPairs G dir rt lb fo a b l = []) :
    optPart G dir rt lb fo a b l = [setB l b .null] := by
  simp [optPart, h]

/-- Per occurrence: otherwise one row per surviving hop. -/
theorem optPart_some {G : PGraph α} {dir : Direction} {rt lb : LabelExpr} {fo : Option (Den α)} {a b : String}
    {l : BRow α} (h : optPairs G dir rt lb fo a b l ≠ []) :
    optPart G dir rt lb fo a b l = (optPairs G dir rt lb fo a b l).map fun w => setB l b (.node w.2) := by
  simp [optPart, List.isEmpty_iff, h]

theorem optPart_length (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) (fo : Option (Den α)) (a b : String)
    (l : BRow α) : (optPart G dir rt lb fo a b l).length = max 1 (optPairs G dir rt lb fo a b l).length := by
  by_cases h : optPairs G dir rt lb fo a b l = []
  · simp [optPart_none h, h]
  · rw [optPart_some h, List.length_map]
    have : 0 < (optPairs G dir rt lb fo a b l).length := List.length_pos_iff.mpr h
    omega

/-! ## Moving the predicate out of the OPTIONAL MATCH -/

/-- A predicate that reads only `a` and `b`. -/
def ReadsOnly (f : Den α) (a b : String) : Prop :=
  ∀ r r' : BRow α, r a = r' a → r b = r' b → f r = f r'

/-- A predicate that is never true when `b` is NULL (e.g. `b.p = 1`). -/
def NullRejecting (f : Den α) (b : String) : Prop :=
  ∀ r : BRow α, r b = .null → truthG (f r) ≠ some true

/-- `b.property <op> literal`, as the Cypher planner emits it (`cypher_eq`, `cypher_lt`, …). -/
def propCmpLit (fn b property : String) (v : Lit) : Expr :=
  .call fn [.property b property .nullOnMissing, .lit v]

theorem denote_propCmpLit {fn : String} {op : CmpOp} (hop : cmpOfCall fn = some op) (b property : String)
    (v : Lit) :
    denote (α := α) (propCmpLit fn b property v) =
      some fun r => cmpG op (readProp (r b) property) (ofCell (Scalar.ofLit v)) := by
  simp [propCmpLit, denote, denoteAll, callKind, hop, Option.bind_eq_bind, Option.pure_def]

theorem propCmpLit_readsOnly (op : CmpOp) (a b property : String) (v : Lit) :
    ReadsOnly (α := α) (fun r => cmpG op (readProp (r b) property) (ofCell (Scalar.ofLit v))) a b := by
  intro r r' _ hb; simp [hb]

theorem propCmpLit_nullRejecting (op : CmpOp) (b property : String) (v : Lit) :
    NullRejecting (α := α) (fun r => cmpG op (readProp (r b) property) (ofCell (Scalar.ofLit v))) b := by
  intro r hb; simp [hb, readProp, cmpG, truthG, cellOf, truthOf]

/-- The rows the outer placement keeps for one occurrence: the surviving hops only. -/
def innerPart (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) (f : Den α) (a b : String)
    (l : BRow α) : List (BRow α) :=
  (optPairs G dir rt lb (some f) a b l).map fun w => setB l b (.node w.2)

theorem filter_optPart {G : PGraph α} {dir : Direction} {rt lb : LabelExpr} {f : Den α} {a b : String}
    (hro : ReadsOnly f a b) (hnr : NullRejecting f b) (l : BRow α) :
    (optPart G dir rt lb none a b l).filter (fun x => truthG (f x) == some true) = innerPart G dir rt lb f a b l := by
  have same (t : GNode α) : f (setB l b (.node t)) = f (setB (restrict l [a]) b (.node t)) :=
    hro _ _ (by by_cases h : a = b <;> simp [setB, restrict, h]) (by simp [setB])
  have keep (xs : List (GEdge α × GNode α)) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [optPart, innerPart, optPairs, keepOf, keep]
  by_cases h : hopPairs G dir rt lb (l a) = []
  · have hn := hnr (setB l b .null) (by simp [setB])
    simp [h, hn]
  · rw [if_neg (by simpa [List.isEmpty_iff] using h), List.filter_map]
    simp [Function.comp_def, same]

theorem eval_after (G : PGraph α) (left : Node) (graph a b : String) {dir : Direction}
    (hd : dir = .out ∨ dir = .inbound) (rt lb : LabelExpr) {c : Expr} {f : Den α} (hf : denote c = some f)
    (hro : ReadsOnly f a b) (hnr : NullRejecting f b) (r : BRow α) :
    eval G (.graphFilter c (optApply left graph a b dir rt lb none)) r =
      (eval G left r).map fun ls => ls.flatMap (innerPart G dir rt lb f a b) := by
  simp only [eval, hf, eval_optApply G left graph a b hd rt lb (c := none) rfl r, Option.bind_eq_bind,
    Option.some_bind]
  cases eval G left r with
  | none => rfl
  | some ls =>
    simp only [Option.map_some', Option.some_bind, Option.pure_def, List.filter_flatMap]
    congr 1
    exact flatMap_congr' fun l _ => filter_optPart hro hnr l

theorem after_run (G : PGraph α) {policy : Policy} (hp : policySupported policy) (left : Node)
    (graph a b : String) {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (rt lb : LabelExpr)
    {c : Expr} {f : Den α} (hf : denote c = some f) (hro : ReadsOnly f a b) (hnr : NullRejecting f b)
    (property alias : String) :
    run G (optAfterPlan policy left graph a b dir rt lb c property alias) =
      (eval G left emptyRow).map fun ls =>
        (ls.flatMap (innerPart G dir rt lb f a b)).map fun x => [(alias, readProp (x b) property)] := by
  simp only [run, hp, if_true, optAfterPlan, retProp, runQuery, runReturn, eval_project,
    eval_after G left graph a b hd rt lb hf hro hnr emptyRow]
  cases eval G left emptyRow <;> simp [List.map_map, Function.comp_def, projectRow]

/-- The number of left occurrences that keep no hop. -/
def unmatched (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) (f : Den α) (a b : String)
    (ls : List (BRow α)) : Nat :=
  ls.countP fun l => (optPairs G dir rt lb (some f) a b l).isEmpty

theorem length_moved (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) (f : Den α) (a b : String) :
    ∀ ls : List (BRow α),
      (ls.flatMap (optPart G dir rt lb (some f) a b)).length =
        (ls.flatMap (innerPart G dir rt lb f a b)).length + unmatched G dir rt lb f a b ls
  | [] => rfl
  | l :: ls => by
    have ih := length_moved G dir rt lb f a b ls
    simp only [List.flatMap_cons, List.length_append, unmatched, List.countP_cons] at ih ⊢
    rw [ih]
    by_cases h : optPairs G dir rt lb (some f) a b l = []
    · simp [optPart_none h, innerPart, h]; omega
    · simp [optPart_some h, innerPart, h, List.isEmpty_iff]; omega

theorem moved_eq_iff (G : PGraph α) (dir : Direction) (rt lb : LabelExpr) (f : Den α) (a b : String)
    (ls : List (BRow α)) :
    ls.flatMap (optPart G dir rt lb (some f) a b) = ls.flatMap (innerPart G dir rt lb f a b) ↔
      ∀ l ∈ ls, optPairs G dir rt lb (some f) a b l ≠ [] := by
  constructor
  · intro h l hl hnil
    have hlen := length_moved G dir rt lb f a b ls
    rw [h] at hlen
    have : 0 < unmatched G dir rt lb f a b ls :=
      List.countP_pos_iff.mpr ⟨l, hl, by simp [hnil]⟩
    omega
  · intro h
    exact flatMap_congr' fun l hl => optPart_some (h l hl)

/-- Moving a null-rejecting predicate on `a`/`b` from inside the OPTIONAL MATCH
to after it removes exactly one row per left occurrence that keeps no hop, and
changes nothing else. The results agree iff every occurrence keeps a hop. -/
theorem filter_moved (G : PGraph α) {policy : Policy} (hp : policySupported policy) (left : Node)
    (graph a b : String) {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (rt lb : LabelExpr)
    {c : Expr} {f : Den α} (hf : denote c = some f) (hro : ReadsOnly f a b) (hnr : NullRejecting f b)
    (property alias : String) {ls : List (BRow α)} (hl : eval G left emptyRow = some ls) :
    ∃ inner outer,
      run G (optPlan policy left graph a b dir rt lb (some c) property alias) = some inner ∧
      run G (optAfterPlan policy left graph a b dir rt lb c property alias) = some outer ∧
      inner.length = outer.length + unmatched G dir rt lb f a b ls ∧
      (inner = outer ↔ ∀ l ∈ ls, optPairs G dir rt lb (some f) a b l ≠ []) := by
  have hc : denoteCond (some c) = some (some f) := by simp [denoteCond, hf]
  refine ⟨_, _, by rw [opt_run G hp left graph a b hd rt lb hc, hl]; rfl,
    by rw [after_run G hp left graph a b hd rt lb hf hro hnr, hl]; rfl, ?_, ?_⟩
  · simp only [List.length_map]; exact length_moved G dir rt lb f a b ls
  · constructor
    · intro h l hl hnil
      have hlen := length_moved G dir rt lb f a b ls
      have hlen2 := congrArg List.length h
      simp only [List.length_map] at hlen2
      have : 0 < unmatched G dir rt lb f a b ls := List.countP_pos_iff.mpr ⟨l, hl, by simp [hnil]⟩
      omega
    · intro h
      simp only [(moved_eq_iff G dir rt lb f a b ls).mpr h]

/-! ## Transfer to SQL -/

/-- For any SQL the lowerer emits for the two placements, the inner placement
returns exactly `unmatched` more rows. -/
theorem filter_moved_sql {m : Mapping} {db : Tables α} (hv : ValidDb m db) {policy : Policy} (left : Node)
    {graph a b : String} {dir : Direction} (hd : dir = .out ∨ dir = .inbound) {rt lb : LabelExpr}
    {c : Expr} {f : Den α} (hf : denote c = some f) (hro : ReadsOnly f a b) (hnr : NullRejecting f b)
    {property alias : String} {qi qo : Sql.Query}
    (hqi : lowerPlan m (optPlan policy left graph a b dir rt lb (some c) property alias) = .ok qi)
    (hqo : lowerPlan m (optAfterPlan policy left graph a b dir rt lb c property alias) = .ok qo) :
    ∃ ls, eval (graphOf m db) left emptyRow = some ls ∧
      (Sql.evalQuery db qi).length = (Sql.evalQuery db qo).length + unmatched (graphOf m db) dir rt lb f a b ls := by
  have hp : policySupported policy := (lowerPlan_parts hqi).1
  have hi := lowerPlan_correct hv _ qi hqi
  have ho := lowerPlan_correct hv _ qo hqo
  have hc : denoteCond (some c) = some (some f) := by simp [denoteCond, hf]
  rw [opt_run _ hp left graph a b hd rt lb hc] at hi
  rw [after_run _ hp left graph a b hd rt lb hf hro hnr] at ho
  cases hl : eval (graphOf m db) left emptyRow with
  | none => simp [hl] at hi
  | some ls =>
    rw [hl] at hi ho
    simp only [Option.map_some', Option.some.injEq] at hi ho
    refine ⟨ls, rfl, ?_⟩
    have li := congrArg List.length hi
    have lo := congrArg List.length ho
    simp only [List.length_map] at li lo
    rw [← li, ← lo]
    exact length_moved _ dir rt lb f a b ls

end CypherLean
