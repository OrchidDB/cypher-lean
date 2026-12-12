import CypherLean.Materialize.FlinkDag

/-!
# Distributed Physical Execution Plan IR and Partition Equivalence Proofs

Defines the distributed physical plan representation (`DistSpec`, `DistOp`, `DistDag`),
the partitioned relation model (`DistRows`, `gather`, `HashPartitioned`, `Broadcasted`),
exchange operators (`exchangeHash`, `exchangeBroadcast`, `exchangeSingleton`),
lowering from `Materialize.FlinkDag` to `DistDag` (`lowerFlinkDag`), and
machine-checked equivalence proofs showing that distributed local execution with
exchange enforcers preserves global bag semantics.
-/

namespace CypherLean.Distributed

open CypherLean

/-! ## 1. Distribution Specifications -/

/-- Physical distribution property of a partitioned relation across `P` shards. -/
inductive DistSpec where
  | any
  | singleton
  | hash (cols : List String)
  | broadcast
  deriving Repr, DecidableEq

/-! ## 2. Partitioned Relation Model -/

/-- A relation partitioned across `P` shards, each holding a bag (list) of rows. -/
abbrev DistRows (α : Type) (P : Nat) := Fin P → List (Row α)

/-- Gather all shard partitions into a single global bag of rows. -/
def gather {α : Type} {P : Nat} (d : DistRows α P) : List (Row α) :=
  (List.finRange P).flatMap d

/-- Every row on shard `p` hashes to `p` under `partOf`. -/
def HashPartitioned {α : Type} {P : Nat} (partOf : Row α → Fin P) (d : DistRows α P) : Prop :=
  ∀ p r, r ∈ d p → partOf r = p

/-- Every shard holds an identical copy of `rows`. -/
def Broadcasted {α : Type} {P : Nat} (rows : List (Row α)) (d : DistRows α P) : Prop :=
  ∀ p, d p = rows

/-! ## 3. Exchange Operators -/

/-- Hash-repartition `d` across `P` shards according to `partOf`. -/
def exchangeHash {α : Type} {P : Nat} (partOf : Row α → Fin P) (d : DistRows α P) : DistRows α P :=
  fun p => (gather d).filter (fun r => partOf r == p)

/-- Replicate all rows of `d` to every shard. -/
def exchangeBroadcast {α : Type} {P : Nat} (d : DistRows α P) : DistRows α P :=
  fun _ => gather d

/-- Gather all rows of `d` onto shard `0` (leaving all other shards empty). -/
def exchangeSingleton {α : Type} {P : Nat} (_hP : 0 < P) (d : DistRows α P) : DistRows α P :=
  fun p => if p.val == 0 then gather d else []

/-! ## 4. Distributed Physical Operators & DAG IR -/

/-- A physical operator node in a distributed execution DAG. -/
inductive DistOp where
  | scan (table : String) (dist : DistSpec)
  | localFilter (pred : Sql.Expr) (input : Materialize.NodeId)
  | localProject (items : List (Sql.Expr × String)) (input : Materialize.NodeId)
  | exchange (spec : DistSpec) (input : Materialize.NodeId)
  | localHashJoin
      (isLeft : Bool)
      (left right : Materialize.NodeId)
      (leftKeys rightKeys : List String)
      (leftOut rightOut : List (String × String))
  | broadcastJoin
      (isLeft : Bool)
      (probe build : Materialize.NodeId)
      (probeKeys buildKeys : List String)
      (probeOut buildOut : List (String × String))
  | localUpsertAgg
      (input : Materialize.NodeId)
      (groupKeys : List (Sql.Expr × String))
      (aggs : List (Materialize.PartialAgg × String))
  | localTopN
      (input : Materialize.NodeId)
      (partitionKeys : List String)
      (orderBy : List (String × GraphIR.SortDir))
      (limit : Nat)
  | mvSink
      (name : String)
      (input : Materialize.NodeId)
      (pkCols : List String)
      (dist : DistSpec)

/-- Upstream `NodeId` inputs referenced by a `DistOp`. -/
def DistOp.inputs : DistOp → List Materialize.NodeId
  | .scan _ _ => []
  | .localFilter _ i => [i]
  | .localProject _ i => [i]
  | .exchange _ i => [i]
  | .localHashJoin _ l r _ _ _ _ => [l, r]
  | .broadcastJoin _ p b _ _ _ _ => [p, b]
  | .localUpsertAgg i _ _ => [i]
  | .localTopN i _ _ _ => [i]
  | .mvSink _ i _ _ => [i]

/-- A topologically-ordered distributed physical execution DAG. -/
structure DistDag where
  nodes : Array DistOp := #[]
  sinks : List (String × Materialize.NodeId × DistSpec) := []
  numPartitions : Nat := 1

/-- Topological well-formedness: every node only references strictly earlier nodes (`j < i`),
and every sink references a valid node index. -/
def DistDag.WellFormed (d : DistDag) : Prop :=
  (∀ (i : Nat) (hi : i < d.nodes.size), ∀ j ∈ (d.nodes[i]).inputs, j < i) ∧
  (∀ s ∈ d.sinks, s.2.1 < d.nodes.size)

/-! ### Lowering `Materialize.FlinkDag` to `DistDag` -/

private def extractColNames (es : List Sql.Expr) : List String :=
  es.filterMap fun
    | .col _ _ c => some c
    | _ => none

private def ensureDist
    (nodes : Array DistOp) (id : Materialize.NodeId) (cur req : DistSpec) :
    Array DistOp × Materialize.NodeId × DistSpec :=
  if req == .any || cur == req then
    (nodes, id, cur)
  else
    let newId := nodes.size
    (nodes.push (.exchange req id), newId, req)

private def lookupNode (env : Array (Materialize.NodeId × DistSpec)) (id : Materialize.NodeId) :
    Materialize.NodeId × DistSpec :=
  env.getD id (0, .any)

/-- Lower a `Materialize.FlinkDag` into a `DistDag`, inserting `exchange (.hash ...)`,
`exchange .broadcast`, or `exchange .singleton` enforcers where required by joins,
aggregations, Top-N operators, and materialized view sinks. -/
def lowerFlinkDag (dag : Materialize.FlinkDag) (numPartitions : Nat) : DistDag :=
  let (nodes, env) := dag.nodes.foldl (init := (#[], #[])) fun (nodes, env) op =>
    match op with
    | .scan table =>
      let nid := nodes.size
      (nodes.push (.scan table .any), env.push (nid, .any))
    | .filter pred i =>
      let (i', d) := lookupNode env i
      let nid := nodes.size
      (nodes.push (.localFilter pred i'), env.push (nid, d))
    | .project items i =>
      let (i', _) := lookupNode env i
      let nid := nodes.size
      (nodes.push (.localProject items i'), env.push (nid, .any))
    | .temporalJoin isLeft probe buildTable _ probeKeys buildKeys _ probeOut buildOut =>
      let (p', pDist) := lookupNode env probe
      let bScanId := nodes.size
      let nodes := nodes.push (.scan buildTable .any)
      let (nodes, b', _) := ensureDist nodes bScanId .any .broadcast
      let nid := nodes.size
      let pCols := extractColNames probeKeys
      (nodes.push (.broadcastJoin isLeft p' b' pCols buildKeys probeOut buildOut),
        env.push (nid, pDist))
    | .temporalJoinView isLeft probe build _ probeKeys buildKeys _ probeOut buildOut =>
      let (p', pDist) := lookupNode env probe
      let (b', bDist) := lookupNode env build
      let (nodes, b'', _) := ensureDist nodes b' bDist .broadcast
      let nid := nodes.size
      let pCols := extractColNames probeKeys
      (nodes.push (.broadcastJoin isLeft p' b'' pCols buildKeys probeOut buildOut),
        env.push (nid, pDist))
    | .intervalJoin isLeft l r _ _ _ _ lKeys rKeys _ lOut rOut =>
      let (l', lDist) := lookupNode env l
      let (r', rDist) := lookupNode env r
      let lk := extractColNames lKeys
      let rk := extractColNames rKeys
      if lk.isEmpty || rk.isEmpty then
        let (nodes, r'', _) := ensureDist nodes r' rDist .broadcast
        let nid := nodes.size
        (nodes.push (.broadcastJoin isLeft l' r'' lk rk lOut rOut), env.push (nid, lDist))
      else
        let (nodes, l'', _) := ensureDist nodes l' lDist (.hash lk)
        let (nodes, r'', _) := ensureDist nodes r' rDist (.hash rk)
        let nid := nodes.size
        (nodes.push (.localHashJoin isLeft l'' r'' lk rk lOut rOut), env.push (nid, .hash lk))
    | .streamJoin isLeft l r _ lOut rOut =>
      let (l', lDist) := lookupNode env l
      let (r', rDist) := lookupNode env r
      let (nodes, r'', _) := ensureDist nodes r' rDist .broadcast
      let nid := nodes.size
      (nodes.push (.broadcastJoin isLeft l' r'' [] [] lOut rOut), env.push (nid, lDist))
    | .tumbleAgg i _ _ groupKeys aggs
    | .windowAgg i _ _ groupKeys aggs
    | .upsertAgg i groupKeys aggs =>
      let (i', iDist) := lookupNode env i
      let inCols := extractColNames (groupKeys.map Prod.fst)
      let req := if inCols.isEmpty then .singleton else .hash inCols
      let (nodes, i'', _) := ensureDist nodes i' iDist req
      let outCols := groupKeys.map Prod.snd
      let outDist := if outCols.isEmpty then .singleton else .hash outCols
      let nid := nodes.size
      (nodes.push (.localUpsertAgg i'' groupKeys aggs), env.push (nid, outDist))
    | .dedup i partKeys _ _ =>
      let (i', iDist) := lookupNode env i
      let req := if partKeys.isEmpty then .singleton else .hash partKeys
      let (nodes, i'', _) := ensureDist nodes i' iDist req
      let nid := nodes.size
      (nodes.push (.localTopN i'' partKeys [] 1), env.push (nid, req))
    | .topN i partKeys orderBy limit =>
      let (i', iDist) := lookupNode env i
      let req := if partKeys.isEmpty then .singleton else .hash partKeys
      let (nodes, i'', _) := ensureDist nodes i' iDist req
      let nid := nodes.size
      (nodes.push (.localTopN i'' partKeys orderBy limit), env.push (nid, req))
  let (nodes, sinksRev) := dag.sinks.foldl (init := (nodes, [])) fun (nodes, acc) sink =>
    let (nid, curDist) := lookupNode env sink.nodeId
    let reqDist := if sink.spec.primaryKey.isEmpty then .any else .hash sink.spec.primaryKey
    let (nodes, nid', finalDist) := ensureDist nodes nid curDist reqDist
    let sinkNodeId := nodes.size
    let nodes := nodes.push (.mvSink sink.spec.tableName nid' sink.spec.primaryKey finalDist)
    (nodes, (sink.spec.tableName, sinkNodeId, finalDist) :: acc)
  { nodes := nodes, sinks := sinksRev.reverse, numPartitions := numPartitions }

/-! ## 5. Relational Helper Definitions for Equivalence Proofs -/

/-- Nested-loop inner equi-join over two bags of rows. -/
def equiJoin {α K : Type} [BEq K]
    (keyL keyR : Row α → K) (combine : Row α → Row α → Row α)
    (ls rs : List (Row α)) : List (Row α) :=
  ls.flatMap fun l => (rs.filter fun r => keyL l == keyR r).map (combine l)

/-- Deduplicate a list of keys, preserving membership and producing a `Nodup` list. -/
def distinctKeys {K : Type} [BEq K] : List K → List K
  | [] => []
  | k :: ks => if ks.any (· == k) then distinctKeys ks else k :: distinctKeys ks

/-- Generic key-partitioned operator (e.g., `localTopN`, `localUpsertAgg`, `dedup`):
runs `groupOp k` independently on each key group `rows.filter (fun r => key r == k)`. -/
def partitionedOp {α K : Type} [BEq K]
    (key : Row α → K) (groupOp : K → List (Row α) → List (Row α))
    (rows : List (Row α)) : List (Row α) :=
  (distinctKeys (rows.map key)).flatMap fun k =>
    groupOp k (rows.filter (fun r => key r == k))

/-! ## 6. Private List & Permutation Lemmas -/

private theorem mem_finRange' {P : Nat} (p : Fin P) : p ∈ List.finRange P := by
  induction P with
  | zero => exact p.elim0
  | succ n ih =>
    rw [List.finRange_succ]
    refine Fin.cases ?_ ?_ p
    · exact List.mem_cons_self
    · intro q
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih q))

private theorem nodup_map_inj {γ δ : Type} {f : γ → δ} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List γ} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y x hfy ▸ hy)

private theorem nodup_finRange' (P : Nat) : (List.finRange P).Nodup := by
  induction P with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, nodup_map_inj (fun a b h => Fin.succ_inj.mp h) ih⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨q, _, hq⟩
    exact Fin.succ_ne_zero q hq

private theorem nodup_append' {γ : Type} {xs ys : List γ}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hx.2 (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj x List.mem_cons_self h2

private theorem nodup_of_perm {γ : Type} {xs ys : List γ}
    (hperm : List.Perm xs ys) (hnd : xs.Nodup) : ys.Nodup := by
  induction hperm with
  | nil => exact hnd
  | cons x h ih =>
    rw [List.nodup_cons] at hnd ⊢
    exact ⟨fun hmem => hnd.1 (h.mem_iff.mpr hmem), ih hnd.2⟩
  | swap x y l =>
    rw [List.nodup_cons, List.nodup_cons] at hnd ⊢
    simp only [List.mem_cons, not_or] at hnd ⊢
    exact ⟨⟨fun h => hnd.1.1 h.symm, hnd.2.1⟩, hnd.1.2, hnd.2.2⟩
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hnd)

private theorem perm_of_nodup_mem_iff {γ : Type} {xs ys : List γ}
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    List.Perm xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.refl _
    | cons y ys =>
      have : y ∈ ([] : List γ) := (hmem y).mpr List.mem_cons_self
      simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    have hxys : x ∈ ys := (hmem x).mp List.mem_cons_self
    rcases List.append_of_mem hxys with ⟨l₁, l₂, rfl⟩
    have hperm_y : List.Perm (x :: (l₁ ++ l₂)) (l₁ ++ x :: l₂) := List.perm_middle.symm
    have hnd_y' : (x :: (l₁ ++ l₂)).Nodup := nodup_of_perm hperm_y.symm hy
    rw [List.nodup_cons] at hnd_y'
    have hmem' : ∀ a, a ∈ xs ↔ a ∈ l₁ ++ l₂ := by
      intro a
      have ha := hmem a
      have h1 : a ∈ l₁ ++ x :: l₂ ↔ a ∈ x :: (l₁ ++ l₂) := hperm_y.symm.mem_iff
      rw [h1] at ha
      simp only [List.mem_cons] at ha
      constructor
      · intro haxs
        have hne : a ≠ x := fun h => hx.1 (h ▸ haxs)
        exact (ha.mp (Or.inr haxs)).resolve_left hne
      · intro hal
        have hne : a ≠ x := fun h => hnd_y'.1 (h ▸ hal)
        exact (ha.mpr (Or.inr hal)).resolve_left hne
    exact (List.Perm.cons x (ih hx.2 hnd_y'.2 hmem')).trans hperm_y

private theorem flatMap_eq_nil_of_forall {γ δ : Type} {xs : List γ} {f : γ → List δ}
    (h : ∀ x ∈ xs, f x = []) : xs.flatMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), List.nil_append]
    exact ih (fun y hy => h y (by simp [hy]))

private theorem flatMap_filter_cons_not_mem {β γ : Type} [BEq γ] [LawfulBEq γ]
    (f : β → γ) (x : β) (tl : List β) (ps : List γ) (hnot : f x ∉ ps) :
    ps.flatMap (fun p => (x :: tl).filter (fun y => f y == p)) =
      ps.flatMap (fun p => tl.filter (fun y => f y == p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hne : (f x == p) = false := beq_false_of_ne hnot.1
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_cons, hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [ih hnot.2]

private theorem flatMap_filter_cons_perm {β γ : Type} [BEq γ] [LawfulBEq γ]
    (f : β → γ) (x : β) (tl : List β) (ps : List γ)
    (hnd : ps.Nodup) (hmem : f x ∈ ps) :
    List.Perm
      (ps.flatMap (fun p => (x :: tl).filter (fun y => f y == p)))
      (x :: ps.flatMap (fun p => tl.filter (fun y => f y == p))) := by
  induction ps with
  | nil => simp at hmem
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    by_cases hfx : f x = p
    · have hbeq : (f x == p) = true := beq_iff_eq.mpr hfx
      have hnot : f x ∉ ps := by rw [hfx]; exact hnd.1
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_cons, hbeq]
      simp only [ite_true]
      rw [flatMap_filter_cons_not_mem f x tl ps hnot]
      exact List.Perm.refl _
    · have hbeq : (f x == p) = false := beq_false_of_ne hfx
      have hmem' : f x ∈ ps := by
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left hfx
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_cons, hbeq]
      simp only [Bool.false_eq_true, ite_false]
      have h1 := List.Perm.append_left (tl.filter (fun y => f y == p)) (ih hnd.2 hmem')
      exact h1.trans List.perm_middle

private theorem flatMap_finRange_filter_perm {β : Type} {P : Nat}
    (f : β → Fin P) (xs : List β) :
    List.Perm ((List.finRange P).flatMap (fun p => xs.filter (fun x => f x == p))) xs := by
  induction xs with
  | nil =>
    have hnil : (List.finRange P).flatMap (fun p => ([] : List β).filter (fun x => f x == p)) = [] :=
      flatMap_eq_nil_of_forall (fun _ _ => rfl)
    rw [hnil]
  | cons x tl ih =>
    have h1 := flatMap_filter_cons_perm f x tl (List.finRange P)
      (nodup_finRange' P) (mem_finRange' (f x))
    exact h1.trans (List.Perm.cons x ih)

private theorem flatMap_single_of_nodup {γ δ : Type} {ps : List γ} {p : γ} {f : γ → List δ}
    (hnd : ps.Nodup) (hmem : p ∈ ps) (hzero : ∀ q ∈ ps, q ≠ p → f q = []) :
    ps.flatMap f = f p := by
  induction ps with
  | nil => simp at hmem
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    by_cases hqp : q = p
    · subst hqp
      have hrest : qs.flatMap f = [] :=
        flatMap_eq_nil_of_forall fun x hx =>
          hzero x (by simp [hx]) (fun h => hnd.1 (h ▸ hx))
      rw [hrest, List.append_nil]
    · have hmem' : p ∈ qs := by
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm hqp)
      rw [hzero q (by simp) hqp, List.nil_append]
      exact ih hnd.2 hmem' (fun x hx hne => hzero x (by simp [hx]) hne)

private theorem flatMap_congr_mem {γ δ : Type} {xs : List γ} {f g : γ → List δ}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem mem_distinctKeys {K : Type} [BEq K] [LawfulBEq K] (ks : List K) (k : K) :
    k ∈ distinctKeys ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [distinctKeys]
  | cons x xs ih =>
    simp only [distinctKeys]
    split
    · next hany =>
      have hx : x ∈ xs := by
        rw [List.any_eq_true] at hany
        rcases hany with ⟨y, hy, hbeq⟩
        rw [beq_iff_eq] at hbeq
        exact hbeq ▸ hy
      rw [ih]
      constructor
      · intro hk; exact List.mem_cons_of_mem x hk
      · intro hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hx
        · exact hk
    · next hnot =>
      simp only [List.mem_cons, ih]

private theorem nodup_distinctKeys {K : Type} [BEq K] [LawfulBEq K] (ks : List K) :
    (distinctKeys ks).Nodup := by
  induction ks with
  | nil => simp [distinctKeys]
  | cons x xs ih =>
    simp only [distinctKeys]
    split
    · exact ih
    · next hnot =>
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      rw [mem_distinctKeys]
      intro hx
      apply hnot
      rw [List.any_eq_true]
      exact ⟨x, hx, beq_self_eq_true x⟩

private theorem nodup_flatMap_disjoint {γ δ : Type} {ps : List γ} {f : γ → List δ}
    (hnd : ps.Nodup)
    (hndf : ∀ p ∈ ps, (f p).Nodup)
    (hdisj : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → ∀ x, x ∈ f p → x ∉ f q) :
    (ps.flatMap f).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    refine nodup_append' (hndf p (by simp))
      (ih hnd.2 (fun q hq => hndf q (by simp [hq]))
        (fun q₁ hq₁ q₂ hq₂ hne => hdisj q₁ (by simp [hq₁]) q₂ (by simp [hq₂]) hne)) ?_
    intro x hx hx'
    rw [List.mem_flatMap] at hx'
    rcases hx' with ⟨q, hq, hxq⟩
    have hpq : p ≠ q := fun h => hnd.1 (h ▸ hq)
    exact hdisj p (by simp) q (by simp [hq]) hpq x hx hxq

private theorem perm_flatMap_left {γ δ : Type} {xs ys : List γ} (f : γ → List δ)
    (h : List.Perm xs ys) : List.Perm (xs.flatMap f) (ys.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append_left (f x) ih
  | swap x y l =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## 7. Core Distributed Equivalence Theorems -/

/-- Hash exchange produces a relation hash-partitioned by `partOf`. -/
theorem exchangeHash_partitioned {α : Type} {P : Nat}
    (partOf : Row α → Fin P) (d : DistRows α P) :
    HashPartitioned partOf (exchangeHash partOf d) := by
  intro p r hr
  simp only [exchangeHash, List.mem_filter, beq_iff_eq] at hr
  exact hr.2

/-- Hash exchange preserves the global bag of rows up to permutation. -/
theorem gather_exchangeHash_perm {α : Type} {P : Nat}
    (partOf : Row α → Fin P) (d : DistRows α P) :
    List.Perm (gather (exchangeHash partOf d)) (gather d) :=
  flatMap_finRange_filter_perm partOf (gather d)

/-- Broadcast exchange replicates `gather d` onto every shard. -/
theorem exchangeBroadcast_broadcasted {α : Type} {P : Nat} (d : DistRows α P) :
    Broadcasted (gather d) (exchangeBroadcast d) :=
  fun _ => rfl

/-- Singleton exchange preserves the exact global list of rows. -/
theorem gather_exchangeSingleton_eq {α : Type} {P : Nat} (hP : 0 < P) (d : DistRows α P) :
    gather (exchangeSingleton hP d) = gather d := by
  cases P with
  | zero => exact absurd hP (Nat.lt_irrefl 0)
  | succ n =>
    change (List.finRange (n + 1)).flatMap (exchangeSingleton hP d) = gather d
    rw [List.finRange_succ, List.flatMap_cons]
    have hzero : exchangeSingleton hP d (0 : Fin (n + 1)) = gather d := by
      simp [exchangeSingleton]
    rw [hzero]
    have hrest : ((List.finRange n).map Fin.succ).flatMap (exchangeSingleton hP d) = [] := by
      apply flatMap_eq_nil_of_forall
      intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      simp [exchangeSingleton, Fin.succ]
    rw [hrest, List.append_nil]

/-- Local filtering commutes with `gather` (exact equality). -/
theorem gather_localFilter_eq {α : Type} {P : Nat}
    (pred : Row α → Bool) (d : DistRows α P) :
    gather (fun p => (d p).filter pred) = (gather d).filter pred := by
  unfold gather
  rw [List.filter_flatMap]

/-- Local projection commutes with `gather` (exact equality). -/
theorem gather_localProject_eq {α : Type} {P : Nat}
    (proj : Row α → Row α) (d : DistRows α P) :
    gather (fun p => (d p).map proj) = (gather d).map proj := by
  unfold gather
  rw [List.map_flatMap]

/-- Per-shard inner equi-join on co-partitioned inputs equals the global inner equi-join
(exact equality). -/
theorem gather_localEquiJoin_eq {α K : Type} [BEq K] [LawfulBEq K] {P : Nat}
    (h : K → Fin P) (keyL keyR : Row α → K) (combine : Row α → Row α → Row α)
    (L R : DistRows α P)
    (hL : HashPartitioned (fun r => h (keyL r)) L)
    (hR : HashPartitioned (fun r => h (keyR r)) R) :
    gather (fun p => equiJoin keyL keyR combine (L p) (R p)) =
      equiJoin keyL keyR combine (gather L) (gather R) := by
  unfold gather equiJoin
  rw [List.flatMap_assoc]
  apply flatMap_congr_mem
  intro p _
  apply flatMap_congr_mem
  intro l hl
  congr 1
  rw [List.filter_flatMap]
  symm
  apply flatMap_single_of_nodup (nodup_finRange' P) (mem_finRange' p)
  intro q _ hqp
  rw [List.filter_eq_nil_iff]
  intro r hr hbeq
  rw [beq_iff_eq] at hbeq
  have h1 : h (keyL l) = p := hL p l hl
  have h2 : h (keyR r) = q := hR q r hr
  rw [hbeq] at h1
  exact hqp (h2.symm.trans h1)

/-- Per-shard inner equi-join on co-partitioned inputs is a permutation of the global
inner equi-join. -/
theorem gather_localEquiJoin_perm {α K : Type} [BEq K] [LawfulBEq K] {P : Nat}
    (h : K → Fin P) (keyL keyR : Row α → K) (combine : Row α → Row α → Row α)
    (L R : DistRows α P)
    (hL : HashPartitioned (fun r => h (keyL r)) L)
    (hR : HashPartitioned (fun r => h (keyR r)) R) :
    List.Perm
      (gather (fun p => equiJoin keyL keyR combine (L p) (R p)))
      (equiJoin keyL keyR combine (gather L) (gather R)) :=
  List.Perm.of_eq (gather_localEquiJoin_eq h keyL keyR combine L R hL hR)

/-- Broadcast equi-join commutes with `gather` (exact equality). -/
theorem gather_broadcastEquiJoin_perm {α K : Type} [BEq K] {P : Nat}
    (keyL keyR : Row α → K) (combine : Row α → Row α → Row α)
    (L R : DistRows α P) (R_all : List (Row α))
    (hR : Broadcasted R_all R) :
    gather (fun p => equiJoin keyL keyR combine (L p) (R p)) =
      equiJoin keyL keyR combine (gather L) R_all := by
  unfold gather equiJoin
  rw [List.flatMap_assoc]
  apply flatMap_congr_mem
  intro p _
  apply flatMap_congr_mem
  intro l _
  rw [hR p]

/-- Any key-partitioned operator (such as `localTopN` or `localUpsertAgg`) run independently
per shard on a hash-partitioned input and gathered is a permutation of running it globally
on `gather d`. -/
theorem gather_localPartitionedOp_perm {α K : Type} [BEq K] [LawfulBEq K] {P : Nat}
    (h : K → Fin P) (key : Row α → K) (groupOp : K → List (Row α) → List (Row α))
    (d : DistRows α P)
    (hd : HashPartitioned (fun r => h (key r)) d) :
    List.Perm
      (gather (fun p => partitionedOp key groupOp (d p)))
      (partitionedOp key groupOp (gather d)) := by
  -- Step 1: On shard `p`, for every key `k` present in `d p`, filtering `d p` by `k`
  -- produces the exact same list as filtering `gather d` by `k`.
  have hfilter : ∀ p k, k ∈ distinctKeys ((d p).map key) →
      (d p).filter (fun r => key r == k) = (gather d).filter (fun r => key r == k) := by
    intro p k hk
    rw [mem_distinctKeys, List.mem_map] at hk
    rcases hk with ⟨r₀, hr₀, rfl⟩
    have hp : h (key r₀) = p := hd p r₀ hr₀
    unfold gather
    rw [List.filter_flatMap]
    symm
    apply flatMap_single_of_nodup (nodup_finRange' P) (mem_finRange' p)
    intro q _ hqp
    rw [List.filter_eq_nil_iff]
    intro r hr hbeq
    rw [beq_iff_eq] at hbeq
    have hq : h (key r) = q := hd q r hr
    rw [hbeq, hp] at hq
    exact hqp hq.symm
  -- Step 2: Rewrite LHS to flatten the per-shard distinct keys over the global groupOp.
  have hlhs :
      gather (fun p => partitionedOp key groupOp (d p)) =
        ((List.finRange P).flatMap (fun p => distinctKeys ((d p).map key))).flatMap
          (fun k => groupOp k ((gather d).filter (fun r => key r == k))) := by
    change (List.finRange P).flatMap (fun p => partitionedOp key groupOp (d p)) = _
    simp only [partitionedOp]
    rw [List.flatMap_assoc]
    apply flatMap_congr_mem
    intro p _
    apply flatMap_congr_mem
    intro k hk
    rw [hfilter p k hk]
  rw [hlhs]
  unfold partitionedOp
  -- Step 3: Show the concatenated per-shard distinct keys are a permutation of
  -- the global distinct keys (both are `Nodup` and have the same members).
  apply perm_flatMap_left
  have hnd_lhs : ((List.finRange P).flatMap (fun p => distinctKeys ((d p).map key))).Nodup := by
    apply nodup_flatMap_disjoint (nodup_finRange' P)
    · intro p _; exact nodup_distinctKeys _
    · intro p _ q _ hpq k hkp hkq
      rw [mem_distinctKeys, List.mem_map] at hkp hkq
      rcases hkp with ⟨r₁, hr₁, rfl⟩
      rcases hkq with ⟨r₂, hr₂, heq⟩
      have h1 : h (key r₁) = p := hd p r₁ hr₁
      have h2 : h (key r₂) = q := hd q r₂ hr₂
      rw [heq, h1] at h2
      exact hpq h2
  have hnd_rhs : (distinctKeys ((gather d).map key)).Nodup := nodup_distinctKeys _
  apply perm_of_nodup_mem_iff hnd_lhs hnd_rhs
  intro k
  simp only [List.mem_flatMap, mem_finRange', true_and, mem_distinctKeys, List.mem_map, gather]
  constructor
  · rintro ⟨p, r, hr, rfl⟩
    exact ⟨r, ⟨p, hr⟩, rfl⟩
  · rintro ⟨r, ⟨p, hr⟩, rfl⟩
    exact ⟨p, r, hr, rfl⟩

end CypherLean.Distributed
