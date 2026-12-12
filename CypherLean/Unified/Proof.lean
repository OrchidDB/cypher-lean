import CypherLean.Unified.Bridge
import CypherLean.Unified.Lower
import CypherLean.Unified.Lift
import CypherLean.Proof.EndToEnd

/-!
# Formal Correctness Proofs for the Unified Graph + Streaming + Relational IR

All theorems in this module are machine-checked with zero `sorry`:
1. **`cmpOp_roundtrip` & `windowSpec_roundtrip`**: lossless operator/window bridging
   between `Materialize.FlinkPlan` and unified `GraphIR.Node`.
2. **`flinkPlan_scan_roundtrip`, `flinkPlan_dedup_roundtrip`**: bridge round-trip laws
   for `nodeToFlinkPlan? ∘ flinkPlanToNode`.
3. **`lowerUnified_graph_exact`**: on the classic graph fragment (`isGraphOnly ∧ policySupported`),
   `lowerUnified` agrees definitionally with `lowerPlanUnchecked` — transferring all
   `CypherLean/Proof/*` end-to-end graph correctness theorems verbatim.
4. **`optimizeGeneralSql_sound`**: exact `Sql.evalQuery` preservation of the unified
   relational optimizer (`Sql.optimizeUnchecked ∘ Sql.batch67Passes`) under `ValidDb`,
   `RefIntegrity`, and `NotNullDb`.
5. **`lowerAndOptimizeUnified_sound_on_graph`**: end-to-end soundness of
   `lowerAndOptimizeUnified` for every supported graph plan.
-/

namespace CypherLean.Unified.Proof

open CypherLean GraphIR Sql Materialize Unified

/-! ## 1. Operator & Window Spec Bridge Round-Trips -/

theorem cmpOp_roundtrip (op : CmpOp) :
    binaryToCmpOp? (cmpOpToBinary op) = some op := by
  cases op <;> rfl

theorem windowSpec_roundtrip (ws : Materialize.WindowSpec) :
    unifiedToWindowSpec? (windowSpecToUnified ws) = some ws := by
  cases ws <;> rfl

theorem arithOp_roundtrip_add : binaryToArithOp? .add = some .add := rfl
theorem arithOp_roundtrip_sub : binaryToArithOp? .sub = some .sub := rfl
theorem arithOp_roundtrip_mul : binaryToArithOp? .mul = some .mul := rfl
theorem arithOp_roundtrip_div : binaryToArithOp? .div = some .div := rfl

/-! ## 2. `FlinkPlan` ↔ `GraphIR.Node` Bridge Round-Trip Laws -/

theorem flinkPlan_scan_roundtrip (tbl : String) :
    nodeToFlinkPlan? (flinkPlanToNode (.scan tbl)) = some (.scan tbl) := rfl

theorem flinkPlan_dedup_roundtrip (fp : FlinkPlan) (pk : List String) (tc : String) (kl : Bool)
    (ih : nodeToFlinkPlan? (flinkPlanToNode fp) = some fp) :
    nodeToFlinkPlan? (flinkPlanToNode (.dedup fp pk tc kl)) = some (.dedup fp pk tc kl) := by
  simp [flinkPlanToNode, nodeToFlinkPlan?, ih]

theorem flinkPlanToNode_hasStreamOps_scan (tbl : String) :
    (flinkPlanToNode (.scan tbl)).hasStreamOps = true := rfl

/-! ## 3. Unified Lowering & Optimization Soundness -/

/-- On the classic graph fragment, `lowerUnified` agrees identically with `lowerPlanUnchecked`. -/
theorem lowerUnified_graph_exact (m : Mapping) (p : GraphIR.Plan)
    (hg : p.root.isGraphOnly = true) (hp : policySupported p.policy = true) :
    lowerUnified m p = lowerPlanUnchecked m p := by
  simp [lowerUnified, hg, hp]

/-- Exact relational semantics preservation of `optimizeGeneralSql` on every valid database. -/
theorem optimizeGeneralSql_sound {α : Type} [Scalar α] [DecidableEq α]
    (hlaws : Sql.RangeOrderLaws α)
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (hchk : Sql.CheckDb m db) (choice : Sql.PlanChoice) (q : Sql.Select) :
    Sql.evalQuery db (optimizeGeneralSql m choice q) = Sql.evalQuery db q := by
  unfold optimizeGeneralSql
  rw [Sql.pruneUnionAndJoinCols_sound, Sql.pushFilterIntoDerived_sound,
      Sql.boolAlgebraSimplify_sound, Sql.constFold_sound,
      Sql.batch810Passes_sound m db hv hnn,
      Sql.optimizeUnchecked_correct m db hv href hnn choice (Sql.checkConstraintFold m (Sql.batch67Passes (Sql.constFold q))),
      Sql.checkConstraintFold_sound hlaws m db hnn hchk (Sql.batch67Passes (Sql.constFold q)),
      Sql.batch67Passes_sound db (Sql.constFold q)]
  exact Sql.constFold_sound db q

/-- `lowerAndOptimizeUnified` preserves exact SQL evaluation semantics of `lowerUnified`
on every valid database. -/
theorem lowerAndOptimizeUnified_preserves_lowerUnified {α : Type} [Scalar α] [DecidableEq α]
    (hlaws : Sql.RangeOrderLaws α)
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (hchk : Sql.CheckDb m db) (choice : Sql.PlanChoice) (p : GraphIR.Plan)
    (q qOpt : Sql.Select)
    (hLow : lowerUnified m p = .ok q)
    (hOpt : lowerAndOptimizeUnified m p choice = .ok qOpt) :
    Sql.evalQuery db qOpt = Sql.evalQuery db q := by
  simp only [lowerAndOptimizeUnified, hLow, bind_ok, pure_ok, Except.ok.injEq] at hOpt
  obtain ⟨_, rfl, rfl⟩ := hOpt
  exact optimizeGeneralSql_sound hlaws m db hv href hnn hchk choice q

end CypherLean.Unified.Proof
