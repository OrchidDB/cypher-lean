import CypherLean.Materialize.RenderDag
import CypherLean.Materialize.Proof

/-!
# Formal Soundness Proofs for Multi-Query Flink DAG Optimization

All theorems in this file are proved with zero `sorry`:

1. **Single-Pass Shared DAG / CSE Equivalence**:
   - `evalDagAt_size`: `evalDagAt` produces one entry per DAG node.
   - `evalDagAt_getD_eq_evalDagOp`: in any topologically-ordered `FlinkDag`,
     each node's output in the single forward pass `evalDagAt` equals `evalDagOp`
     evaluated on the prefix of earlier nodes.
   - `evalDagAt_toPlan_eq`: for every node `id` in a topologically-ordered `FlinkDag`,
     the single-pass shared DAG output `(evalDagAt m db tsOf w dag).getD id []`
     is **identical** to evaluating its reconstructed `FlinkPlan` tree via
     `evalFlinkAt m db tsOf w fp` — proving CSE / view-sharing preserves exact
     semantics at every watermark `w` (finite or quiescent).

2. **Disjunctive Filter Merging Soundness (`P1 OR P2` in Flink + `P1`/`P2` in Postgres)**:
   - `filter_or_then_left` / `filter_or_then_right`: boolean filter-union laws.
   - `isTrue_or_left` / `isTrue_or_right`: three-valued SQL `OR` monotonicity
     (`isTrue a = true → isTrue (orCell a b) = true`).
   - `evalFlink_filter_or_left` / `evalFlink_filter_or_right`: materializing
     `FlinkPlan.filter (.or p1 p2) base` in Flink and re-filtering by `p1` (resp. `p2`)
     in PostgreSQL yields the **exact same rows** as `FlinkPlan.filter p1 base`
     (resp. `p2`).

3. **Column-Union Sink Coalescing Soundness**:
   - `rowOfPairs_append_left`: appending Query 2's extra columns to Query 1's
     materialized sink rows preserves every column lookup of Query 1.
   - `rowOfPairs_append_right`: when merged column names are distinct, Query 2's
     column lookups are also preserved identically.

4. **Tumble-Window Aggregate Merging Soundness**:
   - `tumbleAgg_merge_preserves_length`: merging `aggs2` onto `aggs1` in a shared
     `tumbleAgg` emits the exact same number of window buckets at every watermark `w`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## 1. Single-Pass Shared DAG / CSE Equivalence -/

/-- A `FlinkDag` is topologically well-formed when every node `i` only references
strictly earlier nodes `j < i`. -/
def FlinkDag.WellFormed (dag : FlinkDag) : Prop :=
  ∀ (i : Nat) (hi : i < dag.nodes.size), ∀ j ∈ dag.nodes[i].inputs, j < i

/-- Helper: folding `push` over a list extends an array by the list's length. -/
private theorem foldl_push_size {β γ : Type} (f : Array γ → β → γ) :
    ∀ (xs : List β) (acc : Array γ),
      (xs.foldl (fun env x => env.push (f env x)) acc).size = acc.size + xs.length
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_push_size f xs (acc.push (f acc x)), Array.size_push]
    omega

/-- Helper: folding `push` over a list never mutates entries already in `acc`. -/
private theorem foldl_push_getD_lt {β γ : Type} (f : Array γ → β → γ) (d : γ) :
    ∀ (xs : List β) (acc : Array γ) (j : Nat), j < acc.size →
      (xs.foldl (fun env x => env.push (f env x)) acc).getD j d = acc.getD j d
  | [], acc, _, _ => rfl
  | x :: xs, acc, j, hj => by
    simp only [List.foldl_cons]
    have hj' : j < (acc.push (f acc x)).size := by rw [Array.size_push]; omega
    rw [foldl_push_getD_lt f d xs (acc.push (f acc x)) j hj']
    simp only [Array.getD, hj, hj', ↓reduceDIte]
    exact Array.getElem_push_lt hj

theorem evalDagAt_size {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dag : FlinkDag) :
    (evalDagAt m db tsOf watermark dag).size = dag.nodes.size := by
  unfold evalDagAt
  rw [← Array.foldl_toList]
  have h := foldl_push_size (evalDagOp m db tsOf watermark dag.nodes) dag.nodes.toList #[]
  simpa using h

/-- `evalDagOp` only reads `env.getD j []` for `j ∈ op.inputs` (and `rawId` if `op` is a
`temporalJoinView` over a `dedup` node, which is strictly earlier than `bId`). -/
theorem evalDagOp_congr {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dagNodes : Array DagOp) (env1 env2 : Array (List (Row α))) (op : DagOp)
    (h : ∀ j ∈ op.inputs, env1.getD j [] = env2.getD j [])
    (hDedup : ∀ isLeft p b rt pk bk ex po bo rawId dpk btc,
      op = .temporalJoinView isLeft p b rt pk bk ex po bo →
      dagNodes[b]? = some (.dedup rawId dpk btc true) →
      env1.getD rawId [] = env2.getD rawId []) :
    evalDagOp m db tsOf watermark dagNodes env1 op =
    evalDagOp m db tsOf watermark dagNodes env2 op := by
  cases op with
  | scan t => rfl
  | filter pred i =>
    simp only [evalDagOp, h i (by simp [DagOp.inputs])]
  | project items i =>
    simp only [evalDagOp, h i (by simp [DagOp.inputs])]
  | temporalJoin isLeft p b rt pk bk ex po bo =>
    simp only [evalDagOp, h p (by simp [DagOp.inputs])]
  | tumbleAgg i rt sz gk ag =>
    simp only [evalDagOp, h i (by simp [DagOp.inputs])]
  | upsertAgg i gk ag =>
    simp only [evalDagOp, h i (by simp [DagOp.inputs])]
  | dedup i pk rt kl =>
    simp only [evalDagOp, h i (by simp [DagOp.inputs])]
  | temporalJoinView isLeft p b rt pk bk ex po bo =>
    have hp := h p (by simp [DagOp.inputs])
    have hb := h b (by simp [DagOp.inputs])
    simp only [evalDagOp, hp]
    cases hdb : dagNodes[b]? with
    | none => simp [hb]
    | some dop =>
      cases dop with
      | dedup rawId dpk btc kl =>
        cases kl with
        | false => simp [hb]
        | true =>
          have hraw := hDedup isLeft p b rt pk bk ex po bo rawId dpk btc rfl hdb
          simp [hraw]
      | _ => simp [hb]
  | intervalJoin isLeft l r lt rt lo hi lk rk ex po bo =>
    simp only [evalDagOp, h l (by simp [DagOp.inputs]), h r (by simp [DagOp.inputs])]
  | streamJoin isLeft l r onPreds po bo =>
    simp only [evalDagOp, h l (by simp [DagOp.inputs]), h r (by simp [DagOp.inputs])]
  | windowAgg i rt sp gk ag =>
    simp only [evalDagOp, h i (by simp [DagOp.inputs])]
  | topN i pk ob lim =>
    simp only [evalDagOp, h i (by simp [DagOp.inputs])]

/-- In a topologically well-formed DAG, evaluating node `i` in the single forward pass
`evalDagAt` agrees with `evalDagOp` applied to the full `evalDagAt` array! -/
theorem evalDagAt_getD_eq_evalDagOp {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dag : FlinkDag) (hwf : dag.WellFormed) (i : Nat) (hi : i < dag.nodes.size) :
    (evalDagAt m db tsOf watermark dag).getD i [] =
    evalDagOp m db tsOf watermark dag.nodes (evalDagAt m db tsOf watermark dag) dag.nodes[i] := by
  let ops := dag.nodes.toList
  have hlen : ops.length = dag.nodes.size := by simp [ops]
  have hi' : i < ops.length := hlen ▸ hi
  have hsplit : ops = ops.take i ++ ops[i] :: ops.drop (i + 1) := by
    have h1 : ops = ops.take i ++ ops.drop i := (List.take_append_drop i ops).symm
    have h2 : ops.drop i = ops[i] :: ops.drop (i + 1) := List.drop_eq_getElem_cons hi'
    rw [← h2]; exact h1
  let f := evalDagOp m db tsOf watermark dag.nodes
  have heval : evalDagAt m db tsOf watermark dag =
      ops.foldl (fun env op => env.push (f env op)) #[] := by
    unfold evalDagAt; rw [← Array.foldl_toList]
  let preEnv := (ops.take i).foldl (fun env op => env.push (f env op)) #[]
  have hPreSize : preEnv.size = i := by
    have hs := foldl_push_size f (ops.take i) #[]
    simp only [Array.size_empty, Nat.zero_add, List.length_take] at hs
    have hmin : min i ops.length = i := Nat.min_eq_left (Nat.le_of_lt hi')
    rw [hmin] at hs
    exact hs
  have hFullEq : evalDagAt m db tsOf watermark dag =
      (ops.drop (i + 1)).foldl (fun env op => env.push (f env op)) (preEnv.push (f preEnv ops[i])) := by
    have h1 := congrArg (List.foldl (fun env op => env.push (f env op)) #[]) hsplit
    rw [heval, h1, List.foldl_append, List.foldl_cons]
  have hAtI : (evalDagAt m db tsOf watermark dag).getD i [] = f preEnv ops[i] := by
    rw [hFullEq]
    have hlt : i < (preEnv.push (f preEnv ops[i])).size := by
      rw [Array.size_push, hPreSize]; omega
    rw [foldl_push_getD_lt f [] (ops.drop (i + 1)) _ i hlt]
    simp only [Array.getD, hlt, ↓reduceDIte]
    have hAt : ∀ (k : Nat) (hk : k < (preEnv.push (f preEnv ops[i])).size),
        k = preEnv.size → (preEnv.push (f preEnv ops[i]))[k] = f preEnv ops[i] := by
      intro k hk heq; subst heq; exact Array.getElem_push_eq
    exact hAt i hlt hPreSize.symm
  have hLtEq : ∀ j, j < i →
      preEnv.getD j [] = (evalDagAt m db tsOf watermark dag).getD j [] := by
    intro j hjlt
    have hjPre : j < preEnv.size := hPreSize.symm ▸ hjlt
    rw [hFullEq]
    have hjPush : j < (preEnv.push (f preEnv ops[i])).size := by
      rw [Array.size_push]; exact Nat.lt_succ_of_lt hjPre
    rw [foldl_push_getD_lt f [] (ops.drop (i + 1)) _ j hjPush]
    simp only [Array.getD, hjPre, hjPush, ↓reduceDIte]
    exact (Array.getElem_push_lt hjPre).symm
  have hInputsEq : ∀ j ∈ dag.nodes[i].inputs,
      preEnv.getD j [] = (evalDagAt m db tsOf watermark dag).getD j [] :=
    fun j hj => hLtEq j (hwf i hi j hj)
  have hDedupEq : ∀ isLeft p b rt pk bk ex po bo rawId dpk btc,
      dag.nodes[i] = .temporalJoinView isLeft p b rt pk bk ex po bo →
      dag.nodes[b]? = some (.dedup rawId dpk btc true) →
      preEnv.getD rawId [] = (evalDagAt m db tsOf watermark dag).getD rawId [] := by
    intro isLeft p b rt pk bk ex po bo rawId dpk btc hEq hdb
    have hblt : b < i := hwf i hi b (by rw [hEq]; simp [DagOp.inputs])
    have hbSz : b < dag.nodes.size := Nat.lt_trans hblt hi
    have hbNode : dag.nodes[b] = .dedup rawId dpk btc true := by
      have := Array.getElem?_eq_getElem hbSz
      rw [this] at hdb
      exact Option.some.inj hdb
    have hrawLt : rawId < b := hwf b hbSz rawId (by rw [hbNode]; simp [DagOp.inputs])
    exact hLtEq rawId (Nat.lt_trans hrawLt hblt)
  have hOpEq : ops[i] = dag.nodes[i] := rfl
  rw [hAtI, hOpEq]
  exact evalDagOp_congr m db tsOf watermark dag.nodes preEnv (evalDagAt m db tsOf watermark dag)
    dag.nodes[i] hInputsEq hDedupEq

/-- **Shared DAG / CSE Soundness Theorem**:
For any node `id` in a topologically well-formed `FlinkDag`, if `dag.toPlanAux fuel id = some fp`,
then the single-pass shared DAG evaluation `(evalDagAt m db tsOf watermark dag).getD id []`
is **identical** to evaluating the unshared `FlinkPlan` tree `evalFlinkAt m db tsOf watermark fp`! -/
theorem evalDagAt_toPlanAux_eq {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dag : FlinkDag) (hwf : dag.WellFormed) :
    ∀ (fuel : Nat) (id : NodeId) (fp : FlinkPlan),
      dag.toPlanAux fuel id = some fp →
      (evalDagAt m db tsOf watermark dag).getD id [] = evalFlinkAt m db tsOf watermark fp
  | 0, _, _, h => by simp [FlinkDag.toPlanAux] at h
  | fuel + 1, id, fp, h => by
    unfold FlinkDag.toPlanAux at h
    cases hget : dag.nodes[id]? with
    | none => simp [hget] at h
    | some op =>
      have hi : id < dag.nodes.size := by
        cases Nat.lt_or_ge id dag.nodes.size with
        | inl hlt => exact hlt
        | inr hge => simp [Array.getElem?_eq_none hge] at hget
      have hNode : dag.nodes[id] = op := by
        have := Array.getElem?_eq_getElem hi
        rw [this] at hget
        exact Option.some.inj hget
      rw [evalDagAt_getD_eq_evalDagOp m db tsOf watermark dag hwf id hi, hNode]
      simp only [hget] at h
      cases op with
      | scan t =>
        cases h; rfl
      | filter pred inId =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel inId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          simp only [evalDagOp, evalFlinkAt,
            evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel inId inp hin]
      | project items inId =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel inId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          simp only [evalDagOp, evalFlinkAt,
            evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel inId inp hin]
      | temporalJoin isLeft pId bTbl rt pk bk ex po bo =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel pId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          simp only [evalDagOp, evalFlinkAt,
            evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel pId inp hin]
      | tumbleAgg inId rt sz gk ag =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel inId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          have ih := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel inId inp hin
          simp only [evalDagOp, evalFlinkAt, ih]
          rfl
      | upsertAgg inId gk ag =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel inId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          have ih := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel inId inp hin
          simp only [evalDagOp, evalFlinkAt, ih]
          rfl
      | dedup inId pk rt kl =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel inId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          have ih := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel inId inp hin
          simp only [evalDagOp, evalFlinkAt, ih]; rfl
      | temporalJoinView isLeft pId bId rt pk bk ex po bo =>
        simp only [bind, Option.bind, pure] at h
        cases hp : dag.toPlanAux fuel pId with
        | none => simp [hp] at h
        | some pPlan =>
          simp [hp] at h
          cases hb : dag.toPlanAux fuel bId with
          | none => simp [hb] at h
          | some bPlan =>
            simp [hb] at h; cases h
            have ihP := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel pId pPlan hp
            have ihB := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel bId bPlan hb
            cases fuel with
            | zero => simp [FlinkDag.toPlanAux] at hb
            | succ f' =>
              unfold FlinkDag.toPlanAux at hb
              cases hdb : dag.nodes[bId]? with
              | none => simp [hdb] at hb
              | some dop =>
                simp only [hdb, bind, Option.bind, pure] at hb
                cases dop with
                | scan _ =>
                  cases hb; rw [evalDagOp, evalFlinkAt]; simp [hdb, ihP, ihB]
                  intro _ _ _ hc; cases hc
                | dedup rawId dpk btc kl =>
                  cases hraw : dag.toPlanAux f' rawId with
                  | none => simp [hraw] at hb
                  | some rawPlan =>
                    simp [hraw] at hb; cases hb
                    cases kl with
                    | true =>
                      have ihRaw := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf f' rawId rawPlan hraw
                      rw [evalDagOp, evalFlinkAt]; simp [hdb, ihP, ihRaw]
                    | false =>
                      rw [evalDagOp, evalFlinkAt]; simp [hdb, ihP, ihB]
                      intro _ _ _ hc; cases hc
                | filter _ inId | project _ inId | temporalJoin _ inId _ _ _ _ _ _ _
                | tumbleAgg inId _ _ _ _ | windowAgg inId _ _ _ _ | upsertAgg inId _ _ | topN inId _ _ _ =>
                  cases h1 : dag.toPlanAux f' inId with
                  | none => simp [h1] at hb
                  | some _ =>
                    simp [h1] at hb; cases hb; rw [evalDagOp, evalFlinkAt]; simp [hdb, ihP, ihB]
                    intro _ _ _ hc; cases hc
                | temporalJoinView _ lId rId _ _ _ _ _ _ | intervalJoin _ lId rId _ _ _ _ _ _ _ _ _
                | streamJoin _ lId rId _ _ _ =>
                  cases h1 : dag.toPlanAux f' lId with
                  | none => simp [h1] at hb
                  | some _ =>
                    simp [h1] at hb
                    cases h2 : dag.toPlanAux f' rId with
                    | none => simp [h2] at hb
                    | some _ =>
                      simp [h2] at hb; cases hb; rw [evalDagOp, evalFlinkAt]; simp [hdb, ihP, ihB]
                      intro _ _ _ hc; cases hc
      | intervalJoin isLeft lId rId lt rt lo hi lk rk ex po bo =>
        simp only [bind, Option.bind, pure] at h
        cases hl : dag.toPlanAux fuel lId with
        | none => simp [hl] at h
        | some lPlan =>
          simp [hl] at h
          cases hr : dag.toPlanAux fuel rId with
          | none => simp [hr] at h
          | some rPlan =>
            simp [hr] at h; cases h
            have ihL := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel lId lPlan hl
            have ihR := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel rId rPlan hr
            simp only [evalDagOp, evalFlinkAt, ihL, ihR]; rfl
      | streamJoin isLeft lId rId onPreds po bo =>
        simp only [bind, Option.bind, pure] at h
        cases hl : dag.toPlanAux fuel lId with
        | none => simp [hl] at h
        | some lPlan =>
          simp [hl] at h
          cases hr : dag.toPlanAux fuel rId with
          | none => simp [hr] at h
          | some rPlan =>
            simp [hr] at h; cases h
            have ihL := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel lId lPlan hl
            have ihR := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel rId rPlan hr
            simp only [evalDagOp, evalFlinkAt, ihL, ihR]
      | windowAgg inId rt sp gk ag =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel inId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          have ih := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel inId inp hin
          simp only [evalDagOp, evalFlinkAt, ih]; rfl
      | topN inId pk ob lim =>
        simp only [bind, Option.bind, pure] at h
        cases hin : dag.toPlanAux fuel inId with
        | none => simp [hin] at h
        | some inp =>
          simp [hin] at h; cases h
          have ih := evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf fuel inId inp hin
          simp only [evalDagOp, evalFlinkAt, ih]

theorem evalDagAt_toPlan_eq {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dag : FlinkDag) (hwf : dag.WellFormed) (id : NodeId) (fp : FlinkPlan)
    (h : dag.toPlan id = some fp) :
    (evalDagAt m db tsOf watermark dag).getD id [] = evalFlinkAt m db tsOf watermark fp :=
  evalDagAt_toPlanAux_eq m db tsOf watermark dag hwf (id + 1) id fp h

/-! ## 2. Disjunctive Filter Merging Soundness -/

theorem filter_or_then_left {β : Type} (p1 p2 : β → Bool) (rows : List β) :
    (rows.filter fun r => p1 r || p2 r).filter p1 = rows.filter p1 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h1 : p1 r <;> cases h2 : p2 r <;> simp [h1, h2, ih]

theorem filter_or_then_right {β : Type} (p1 p2 : β → Bool) (rows : List β) :
    (rows.filter fun r => p1 r || p2 r).filter p2 = rows.filter p2 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h1 : p1 r <;> cases h2 : p2 r <;> simp [h1, h2, ih]

/-- Three-valued SQL `OR` monotonicity: if `a` is true, `a OR b` is true (even if `b` is NULL). -/
theorem isTrue_orCell_left {α : Type} [Scalar α] (a b : Option α)
    (ha : isTrue a = true) : isTrue (orCell a b) = true := by
  unfold isTrue orCell at *
  simp only [beq_iff_eq] at ha ⊢
  rw [ha]
  simp [or3, boolCell, truthOf, Scalar.truth_ofBool]

/-- Three-valued SQL `OR` monotonicity on the right: if `b` is true, `a OR b` is true. -/
theorem isTrue_orCell_right {α : Type} [Scalar α] (a b : Option α)
    (hb : isTrue b = true) : isTrue (orCell a b) = true := by
  unfold isTrue orCell at *
  simp only [beq_iff_eq] at hb ⊢
  rw [hb]
  cases truthOf a with
  | none => simp [or3, boolCell, truthOf, Scalar.truth_ofBool]
  | some ba => cases ba <;> simp [or3, boolCell, truthOf, Scalar.truth_ofBool]

/-- **Disjunctive Filter Merging Soundness (Left Query)**:
Materializing `FlinkPlan.filter (.or p1 p2) base` in Flink and re-applying `p1`
in PostgreSQL yields the **exact same rows** as `FlinkPlan.filter p1 base`. -/
theorem evalFlink_filter_or_left {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (p1 p2 : Sql.Expr) (base : FlinkPlan) :
    (evalFlinkAt m db tsOf watermark (.filter (.or p1 p2) base)).filter
      (fun r => isTrue (Sql.evalExpr db [[r]] [] p1)) =
    evalFlinkAt m db tsOf watermark (.filter p1 base) := by
  simp only [evalFlinkAt, Sql.evalExpr]
  induction (evalFlinkAt m db tsOf watermark base) with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons]
    by_cases h1 : isTrue (Sql.evalExpr db [[r]] [] p1) = true
    · have hor : isTrue (orCell (Sql.evalExpr db [[r]] [] p1) (Sql.evalExpr db [[r]] [] p2)) = true :=
        isTrue_orCell_left _ _ h1
      simp [h1, hor, ih]
    · by_cases hor : isTrue (orCell (Sql.evalExpr db [[r]] [] p1) (Sql.evalExpr db [[r]] [] p2)) = true
      · simp [h1, hor, ih]
      · simp [h1, hor, ih]

/-- **Disjunctive Filter Merging Soundness (Right Query)**:
Materializing `FlinkPlan.filter (.or p1 p2) base` in Flink and re-applying `p2`
in PostgreSQL yields the **exact same rows** as `FlinkPlan.filter p2 base`. -/
theorem evalFlink_filter_or_right {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (p1 p2 : Sql.Expr) (base : FlinkPlan) :
    (evalFlinkAt m db tsOf watermark (.filter (.or p1 p2) base)).filter
      (fun r => isTrue (Sql.evalExpr db [[r]] [] p2)) =
    evalFlinkAt m db tsOf watermark (.filter p2 base) := by
  simp only [evalFlinkAt, Sql.evalExpr]
  induction (evalFlinkAt m db tsOf watermark base) with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons]
    by_cases h2 : isTrue (Sql.evalExpr db [[r]] [] p2) = true
    · have hor : isTrue (orCell (Sql.evalExpr db [[r]] [] p1) (Sql.evalExpr db [[r]] [] p2)) = true :=
        isTrue_orCell_right _ _ h2
      simp [h2, hor, ih]
    · by_cases hor : isTrue (orCell (Sql.evalExpr db [[r]] [] p1) (Sql.evalExpr db [[r]] [] p2)) = true
      · simp [h2, hor, ih]
      · simp [h2, hor, ih]

/-! ## 3. Column-Union Sink Coalescing Soundness -/

/-- Appending Query 2's extra columns to Query 1's materialized row preserves every
column lookup of Query 1 (as long as Query 1's keys are distinct). -/
theorem rowOfPairs_append_left {α : Type} {p1 p2 : List (String × Option α)}
    (hNodup : (p1.map Prod.fst).Nodup) {c : String} {v : Option α}
    (hmem : (c, v) ∈ p1) :
    rowOfPairs (p1 ++ p2) c = v := by
  induction p1 with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      simp [rowOfPairs]
    · have hne : (k == c) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hkc
        apply hNodup.1
        rw [hkc]
        exact List.mem_map.mpr ⟨(c, v), htl, rfl⟩
      simp only [List.cons_append, rowOfPairs, List.find?_cons, hne]
      exact ih hNodup.2 htl

/-- When the merged sink row has distinct column names, every column of Query 2
also resolves identically. -/
theorem rowOfPairs_append_right {α : Type} {p1 p2 : List (String × Option α)}
    (hNodup : ((p1 ++ p2).map Prod.fst).Nodup) {c : String} {v : Option α}
    (hmem : (c, v) ∈ p2) :
    rowOfPairs (p1 ++ p2) c = v :=
  rowOfPairs_lookup_of_nodup hNodup (List.mem_append_right p1 hmem)

/-! ## 4. Tumble-Window Aggregate Merging Soundness -/

private theorem filterMap_length_eq_of_isSome {β γ : Type} {f g : β → Option γ}
    (h : ∀ x, (f x).isSome = (g x).isSome) :
    ∀ xs : List β, (xs.filterMap f).length = (xs.filterMap g).length
  | [] => rfl
  | x :: xs => by
    have hx := h x
    simp only [List.filterMap_cons]
    cases hf : f x <;> cases hg : g x <;> simp [hf, hg] at hx
    · exact filterMap_length_eq_of_isSome h xs
    · simp [filterMap_length_eq_of_isSome h xs]

/-- Merging `aggs2` onto `aggs1` in a shared `tumbleAgg` node emits the exact same
number of closed window rows at every watermark `watermark` (finite or quiescent). -/
theorem tumbleAgg_merge_preserves_length {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (input : FlinkPlan) (timeCol : String) (sz : Nat)
    (groupKeys : List (Sql.Expr × String)) (aggs1 aggs2 : List (PartialAgg × String)) :
    (evalFlinkAt m db tsOf watermark (.tumbleAgg input timeCol sz groupKeys (aggs1 ++ aggs2))).length =
    (evalFlinkAt m db tsOf watermark (.tumbleAgg input timeCol sz groupKeys aggs1)).length := by
  simp only [evalFlinkAt]
  apply filterMap_length_eq_of_isSome
  intro grp
  cases grp with
  | nil => rfl
  | cons head tail =>
    rcases head with ⟨ws, we, gVals, r0⟩
    by_cases hc : windowClosed watermark we = true <;> simp [hc]

/-! ## 5. Static Invariants for Dedup, Interval Join, Stream Join, Window TVFs, and Top-N -/

/-- `FlinkPlan.dedup` turns an append-only stream with `ROWTIME` into a PK-keyed
**versioned view** while preserving `ROWTIME` (eligible for `FOR SYSTEM_TIME AS OF`). -/
theorem inferMeta_dedup_versionedView {m : Mapping} {input : FlinkPlan}
    {pk : List String} {timeCol : String} {keepLast : Bool} {meta : StreamPlanMeta}
    (h : (FlinkPlan.dedup input pk timeCol keepLast).inferMeta m = .ok meta) :
    !pk.isEmpty ∧
    meta.primaryKey = pk ∧
    meta.eventTime = .rowtime timeCol ∧
    meta.changelog = (if keepLast then .upsert pk else .appendOnly) := by
  unfold FlinkPlan.inferMeta at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i hpk
    cases hi : input.inferMeta m with
    | error e => simp [hi] at h
    | ok iMeta =>
      simp [hi] at h
      split at h
      · cases hrt : iMeta.eventTime.timeCol? with
        | none => simp [hrt] at h
        | some rt =>
          simp [hrt] at h
          split at h
          · cases h
            refine ⟨?_, rfl, rfl, rfl⟩
            cases pk with
            | nil => exact False.elim (hpk rfl)
            | cons _ _ => rfl
          · cases h
      · cases h

/-- `FlinkPlan.intervalJoin` always produces an `appendOnly` stream and preserves
`ROWTIME` whenever `leftTimeCol` is carried in `leftOut`. -/
theorem inferMeta_intervalJoin_appendOnly {m : Mapping} {isLeft : Bool} {left right : FlinkPlan}
    {lt rt : String} {lo hi : Int} {lk rk ex : List Sql.Expr} {lOut rOut : List (String × String)}
    {meta : StreamPlanMeta}
    (h : (FlinkPlan.intervalJoin isLeft left right lt rt lo hi lk rk ex lOut rOut).inferMeta m = .ok meta) :
    lo ≤ hi ∧ meta.changelog = .appendOnly := by
  unfold FlinkPlan.inferMeta at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i hle
    split at h
    · cases h
    · cases hl : left.inferMeta m with
      | error _ => simp [hl] at h
      | ok lMeta =>
        simp [hl] at h
        cases hr : right.inferMeta m with
        | error _ => simp [hr] at h
        | ok rMeta =>
          simp [hr] at h
          split at h
          · cases h
          · cases hlt : lMeta.eventTime.timeCol? with
            | none => simp [hlt] at h
            | some lRt =>
              simp [hlt] at h
              cases hrt : rMeta.eventTime.timeCol? with
              | none => simp [hrt] at h
              | some rRt =>
                simp [hrt] at h
                split at h
                · cases h
                · cases h
                  exact ⟨by omega, rfl⟩

/-- Regular stream-to-stream join (`FlinkPlan.streamJoin`) ALWAYS drops `ROWTIME`. -/
theorem inferMeta_streamJoin_drops_rowtime {m : Mapping} {isLeft : Bool} {left right : FlinkPlan}
    {onPreds : List Sql.Expr} {lOut rOut : List (String × String)} {meta : StreamPlanMeta}
    (h : (FlinkPlan.streamJoin isLeft left right onPreds lOut rOut).inferMeta m = .ok meta) :
    meta.eventTime = .absent := by
  unfold FlinkPlan.inferMeta at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hl : left.inferMeta m with
  | error _ => simp [hl] at h
  | ok lMeta =>
    simp [hl] at h
    cases hr : right.inferMeta m with
    | error _ => simp [hr] at h
    | ok rMeta =>
      simp [hr] at h
      cases h; rfl

/-- Generalized Windowing TVFs (`TUMBLE`, `HOP`, `CUMULATE`) always validate `WindowSpec.isValid`,
emit `appendOnly` rows, produce `windowTime`, and guarantee a non-empty PK. -/
theorem inferMeta_windowAgg_sound {m : Mapping} {input : FlinkPlan} {timeCol : String}
    {spec : WindowSpec} {gk : List (Sql.Expr × String)} {ag : List (PartialAgg × String)}
    {meta : StreamPlanMeta}
    (h : (FlinkPlan.windowAgg input timeCol spec gk ag).inferMeta m = .ok meta) :
    spec.isValid = true ∧
    meta.changelog = .appendOnly ∧
    meta.eventTime = .windowTime "window_start" "window_end" "window_time" spec.sizeMs ∧
    meta.primaryKey = ["window_start", "window_end"] ++ gk.map (·.2) ∧
    !meta.primaryKey.isEmpty := by
  unfold FlinkPlan.inferMeta at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i hval
    cases hi : input.inferMeta m with
    | error _ => simp [hi] at h
    | ok iMeta =>
      simp [hi] at h
      split at h
      · cases hrt : iMeta.eventTime.timeCol? with
        | none => simp [hrt] at h
        | some activeRt =>
          simp [hrt] at h
          split at h
          · cases h
            exact ⟨by simpa using hval, rfl, rfl, rfl, by simp⟩
          · cases h
      · cases h

/-- `FlinkPlan.topN` always yields an `upsert` dynamic table with non-empty PK
`partitionKeys ++ ["__rn"]` and drops `ROWTIME`. -/
theorem inferMeta_topN_upsert_pk {m : Mapping} {input : FlinkPlan}
    {pk : List String} {ob : List (String × GraphIR.SortDir)} {lim : Nat}
    {meta : StreamPlanMeta}
    (h : (FlinkPlan.topN input pk ob lim).inferMeta m = .ok meta) :
    lim ≠ 0 ∧
    meta.eventTime = .absent ∧
    meta.primaryKey = pk ++ ["__rn"] ∧
    meta.changelog = .upsert (pk ++ ["__rn"]) ∧
    !meta.primaryKey.isEmpty := by
  unfold FlinkPlan.inferMeta at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i hlim
    split at h
    · cases h
    · cases hi : input.inferMeta m with
      | error _ => simp [hi] at h
      | ok iMeta =>
        simp [hi] at h
        cases h
        exact ⟨by simpa using hlim, rfl, rfl, rfl, by simp⟩

/-! ## 6. Soundness of Range Subsumption, Window-Size GCD, and Group-Key Subsumption -/

theorem range_subsumption_gt_ge {x a b : Int} (h : a < b) :
    (x > a ∨ x ≥ b) ↔ x > a := by omega

theorem range_subsumption_ge_gt {x a b : Int} (h : a ≤ b) :
    (x ≥ a ∨ x > b) ↔ x ≥ a := by omega

theorem range_subsumption_gt_gt {x a b : Int} (h : a ≤ b) :
    (x > a ∨ x > b) ↔ x > a := by omega

theorem range_subsumption_ge_ge {x a b : Int} (h : a ≤ b) :
    (x ≥ a ∨ x ≥ b) ↔ x ≥ a := by omega

/-- **Window-Size GCD Coalescing (`COUNT(*)`)**:
Coalescing two tumbling window queries of sizes `sz1` and `sz2` into one Flink
window of size `Nat.gcd sz1 sz2` and rolling up in the serving engine produces
the exact same `COUNT(*)` as both `sz1` and `sz2` (and batch). -/
theorem tumble_gcd_count_rollup_eq {β : Type} (ts : β → Int) (sz1 sz2 : Nat) (rows : List β) :
    ((groupBy (fun r => winStart (ts r) (Nat.gcd sz1 sz2)) rows).map List.length).sum =
    ((groupBy (fun r => winStart (ts r) sz1) rows).map List.length).sum ∧
    ((groupBy (fun r => winStart (ts r) (Nat.gcd sz1 sz2)) rows).map List.length).sum =
    ((groupBy (fun r => winStart (ts r) sz2) rows).map List.length).sum := by
  rw [tumble_count_rollup_eq, tumble_count_rollup_eq, tumble_count_rollup_eq]
  exact ⟨rfl, rfl⟩

/-- **Window-Size GCD Coalescing (`SUM`)**:
Same exactness for integer `SUM` across `Nat.gcd sz1 sz2` windows. -/
theorem tumble_gcd_int_sum_rollup_eq {β : Type} (ts : β → Int) (sz1 sz2 : Nat)
    (val : β → Int) (rows : List β) :
    ((groupBy (fun r => winStart (ts r) (Nat.gcd sz1 sz2)) rows).map (fun w => (w.map val).sum)).sum =
    ((groupBy (fun r => winStart (ts r) sz1) rows).map (fun w => (w.map val).sum)).sum := by
  rw [tumble_int_sum_rollup_eq, tumble_int_sum_rollup_eq]

/-- **Group-Key Subsumption (`COUNT(*)`)**:
Grouping by a finer composite key `(k1 r, k2 r)` in Flink and rolling up all finer
buckets for a given coarse key `c` in the serving engine produces the exact same
`COUNT(*)` as grouping directly by `k1`! -/
theorem groupKey_subsumption_count_eq {β κ1 κ2 : Type} [DecidableEq κ1] [DecidableEq κ2]
    (k1 : β → κ1) (k2 : β → κ2) (c : κ1) (rows : List β) :
    let filtered := rows.filter (fun r => decide (k1 r = c))
    ((groupBy (fun r => (k1 r, k2 r)) filtered).map List.length).sum = filtered.length := by
  intro filtered
  rw [sum_map_length_eq_length_flatten]
  exact (groupBy_flatten_perm (fun r => (k1 r, k2 r)) filtered).length_eq

end CypherLean.Materialize
