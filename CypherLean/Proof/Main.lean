import CypherLean.Proof.SplitTrail
import CypherLean.Proof.ScalarApply
import CypherLean.Proof.ArrayQuant

/-!
# Every lowered operator simulates its Graph IR node
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem lower_sim {m : Mapping} {db : Tables α} (hv : ValidDb m db) :
    ∀ (n : Node) (lvl base : Nat) (octx : Ctx) (F : Frag), lower m lvl base octx n = .ok F →
      Sim m db lvl base octx n F
  | .graphOneRow, lvl, base, octx, F, h => by
    simp only [lower, Except.ok.injEq] at h; subst h; exact sim_oneRow m db lvl base octx
  | .graphCorrelate bs, lvl, base, octx, F, h => by
    simp only [lower, Except.ok.injEq] at h; subst h; exact sim_correlate m db lvl base octx bs
  | .graphNodeScan g b ls, lvl, base, octx, F, h => by
    simp only [lower, bind_ok, pure_ok] at h
    obtain ⟨nm, hnm, rfl⟩ := h
    exact sim_nodeScan m db lvl base octx g b ls nm hnm
  | .graphExpand s input, lvl, base, octx, F, h => by
    simp only [lower, bind_ok] at h
    obtain ⟨F0, h0, h⟩ := h
    exact sim_expand hv (lower_sim hv input lvl base octx F0 h0) h
  | .graphFilter c input, lvl, base, octx, F, h => by
    simp only [lower, bind_ok, pure_ok] at h
    obtain ⟨F0, h0, x, hx, rfl⟩ := h
    exact sim_filter hv (lower_sim hv input lvl base octx F0 h0) hx
  | .graphProject mode items ep input, lvl, base, octx, F, h => by
    simp only [lower, bind_ok, pure_ok, ensure_ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨_, ⟨rfl, rfl⟩, F0, h0, slots, hs, rfl⟩ := h
    exact sim_project hv (lower_sim hv input lvl base octx F0 h0) hs
  | .graphApply kind corr outs om left right, lvl, base, octx, F, h => by
    simp only [lower, bind_ok, ensure_ok, beq_iff_eq] at h
    obtain ⟨_, rfl, L, hL, _, hsc, h⟩ := h
    have ihL := lower_sim hv left lvl base octx L hL
    cases kind with
    | inner =>
      simp only [bind_ok, pure_ok] at h
      obtain ⟨R, hR, rfl⟩ := h
      exact sim_applyInner ihL hsc (lower_sim hv right lvl _ _ R hR)
    | optional =>
      simp only [bind_ok, pure_ok, ensure_ok] at h
      obtain ⟨R, hR, items, hitems, _, _, _, hstrict, rfl⟩ := h
      exact sim_applyOptional ihL hsc (lower_sim hv right lvl _ _ R hR) hitems hstrict
    | semi =>
      simp only [bind_ok, pure_ok, ensure_ok] at h
      obtain ⟨_, hb, R, hR, rfl⟩ := h
      exact sim_applyExists .semi (.inl rfl) ihL hb (lower_sim hv right (lvl + 1) 0 _ R hR)
    | anti =>
      simp only [bind_ok, pure_ok, ensure_ok] at h
      obtain ⟨_, hb, R, hR, rfl⟩ := h
      exact sim_applyExists .anti (.inr rfl) ihL hb (lower_sim hv right (lvl + 1) 0 _ R hR)
    | scalar =>
      dsimp only at h
      split at h
      · rename_i value alias inner
        simp only [bind_ok, pure_ok, ensure_ok, beq_iff_eq] at h
        obtain ⟨_, rfl, _, hb, R, hR, v, hvx, rfl⟩ := h
        exact sim_applyScalar hv ihL hb (lower_sim hv inner (lvl + 1) 0 _ R hR) hvx
      · simp only [bind_ok, ensure_ok, pure_ok] at h
        obtain ⟨_, hone, _, hb, R, hR, items, hi, rfl⟩ := h
        exact sim_scalarRows ihL hsc hone hb (lower_sim hv _ (lvl+1) 0 _ R hR) hi
  | .graphAggregate group aggs fields input, lvl, base, octx, F, h => by
    simp only [lower, bind_ok, ensure_ok, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨_, rfl, F0, h0, h⟩ := h
    simp only [bind_ok, ensure_ok, decide_eq_true_eq, pure_ok] at h
    obtain ⟨gs, hgs, as, has, _, hF⟩ := h
    obtain ⟨hnd, _, hnames, _, hkeys, rfl⟩ := hF
    exact sim_aggregate hv (lower_sim hv input lvl 0 octx F0 h0) hgs has hnd hnames hkeys
  | .graphQuantifier kind item e pred out input, lvl, base, octx, F, h => by
    by_cases he : ∃ xs, e = .list xs
    · obtain ⟨xs,rfl⟩ := he
      simp only [lower, bind_ok, pure_ok] at h
      obtain ⟨F0, h0, vs, hvs, q0, hq0, ps, hps, e, he, rfl⟩ := h
      exact sim_quantifier hv (lower_sim hv input lvl base octx F0 h0) hq0 hvs hps he
    · have hn : ∀ xs, e ≠ .list xs := fun xs eq => he ⟨xs,eq⟩
      simp only [lower, hn, bind_ok, ensure_ok, pure_ok] at h
      obtain ⟨F0,hi,a,hx,_,ha,p,hp,rfl⟩ := h
      exact sim_arrayQuant hv hn (lower_sim hv input lvl base octx F0 hi) hx ha hp
  | .graphDistinct fields mode bulk input, lvl, base, octx, F, h => by
    cases mode <;> try solve | simp [lower] at h
    simp only [lower, bind_ok] at h
    obtain ⟨F0, hi, hf⟩ := h
    apply sim_stage hv (lower_sim hv input lvl base octx F0 hi) _ hf
    intro r
    cases hr : eval (graphOf m db) input r <;> simp [eval, hr, denoteSortKeys, stageRows, sortKeys_nil, window]
  | .graphSort keys input, lvl, base, octx, F, h => by
    simp only [lower, bind_ok] at h
    obtain ⟨F0, hi, hf⟩ := h
    apply sim_stage hv (lower_sim hv input lvl base octx F0 hi) _ hf
    intro r
    simp [eval, stageRows, window]
  | .graphSlice off lim tail input, lvl, base, octx, F, h => by
    cases tail with
    | some => simp [lower] at h
    | none =>
      by_cases hs : ∃ keys child, input = .graphSort keys child
      · obtain ⟨keys, child, rfl⟩ := hs
        rw [lower.eq_14] at h
        simp only [bind_ok] at h
        obtain ⟨F0, hi, hf⟩ := h
        apply sim_stage hv (lower_sim hv child lvl base octx F0 hi) _ hf
        intro r
        cases hk : denoteSortKeys (α := α) keys <;> cases hr : eval (graphOf m db) child r <;>
          simp [eval, hk, hr, stageRows, window] <;> cases lim <;> rfl
      · rw [lower.eq_15 _ _ _ _ _ _ _ (fun k c e => hs ⟨k,c,e⟩)] at h
        simp only [bind_ok] at h
        obtain ⟨F0, hi, hf⟩ := h
        apply sim_stage hv (lower_sim hv input lvl base octx F0 hi) _ hf
        intro r
        cases hr : eval (graphOf m db) input r <;>
          simp [eval, hr, stageRows, sortKeys_nil, denoteSortKeys, window] <;> cases lim <;> rfl
  | .graphUnwind e b outer input, lvl, base, octx, F, h => by
    by_cases he : ∃ xs, e = .list xs
    · obtain ⟨xs, rfl⟩ := he
      simp only [lower, bind_ok, ensure_ok, pure_ok] at h
      obtain ⟨F0, hi, _, hsc, vs, hvs, _, hp, rfl⟩ := h
      exact sim_unwindList hv outer (lower_sim hv input lvl base octx F0 hi) hsc hvs hp
    · have hn : ∀ xs, e ≠ .list xs := fun xs h => he ⟨xs,h⟩
      cases outer with
      | true => simp [lower, hn] at h
      | false =>
        simp only [lower, hn, bind_ok, ensure_ok, pure_ok] at h
        obtain ⟨F0, hi, _, hsc, v, hx, rfl⟩ := h
        exact sim_unwindArray hv hn (lower_sim hv input lvl base octx F0 hi) hsc hx
  | .graphCollect .., _, _, _, _, h | .graphReturn .., _, _, _, _, h | .graphUnion .., _, _, _, _, h
  | .tableScan .., _, _, _, _, h | .streamDedup .., _, _, _, _, h | .streamTemporalJoin .., _, _, _, _, h
  | .streamIntervalJoin .., _, _, _, _, h | .streamJoin .., _, _, _, _, h | .streamWindowAgg .., _, _, _, _, h
  | .streamTopN .., _, _, _, _, h | .streamMatchRecognize .., _, _, _, _, h => by
    simp [lower] at h

end CypherLean
