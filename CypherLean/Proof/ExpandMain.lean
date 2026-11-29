import CypherLean.Proof.VarHop

/-!
# Every hop simulates its Graph IR expansion
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem sim_expand_one {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {octx : Ctx} {input : Node}
    {F F' : Frag} {s : ExpandSpec} (ih : Sim m db lvl base octx input F) (h : lowerExpandOne m lvl base F s = .ok F') :
    Sim m db lvl base octx (.graphExpand s input) F' := by
  obtain ⟨hsupp, hsc, hlab, sl, sp, snm, spre, hsrc, hF⟩ := lowerExpandOne_inv h
  by_cases hsh : singleHop s
  · rw [if_pos hsh] at hF
    simp only [lowerSingleHop, bind_ok] at hF
    obtain ⟨r, hr, prior, hprior, hF⟩ := hF
    cases r with
    | table em =>
      simp only [bind_ok, nearFarKeys_eq] at hF
      obtain ⟨a, hfar, hF⟩ := hF
      have hu := relMapping_filter hr
      have heval : ∀ r, eval (graphOf m db) (.graphExpand s input) r =
          (eval (graphOf m db) input r).map (·.flatMap (expandRow (graphOf m db) s)) := by
        intro r; simp [eval, hsupp, hsh]
      obtain ⟨hsc1, hsc2⟩ := Frag.scoped_parts hsc
      have hsrc' := ctxLookup_ok hsrc
      rcases farNode_inv hfar with ⟨hex, tl, tp, tnm, tpre, rfl, htgt, htl⟩ | ⟨hfresh, tnm, rfl, htnm⟩
      · simp only [bind_ok, ensure_ok, pure_ok] at hF
        obtain ⟨_, hk1, _, hk2, _, hpr, rfl⟩ := hF
        have hfr : (s.targetMode != .existing) = false := by simp [hex]
        simp only [hfr, Bool.false_eq_true, if_false, List.append_nil]
        apply sim_of_rows _ ih hsc heval
        intro S lv g hS hlv hg hgc
        subst hS
        rw [← hlv]
        exact row_table_existing hv hlab hu hsrc' (by have := slot_scoped hsrc' hsc2; rwa [hlv]) (ctxLookup_ok htgt)
          (by have := slot_scoped (ctxLookup_ok htgt) hsc2; rwa [hlv]) (by rwa [hlv])
          (checkKeys_ok hk1) ⟨(checkKeys_ok hk2).1, (checkKeys_ok hk2).2⟩ (by simpa using hpr) hex htl hprior hg hgc
      · simp only [bind_ok, ensure_ok, pure_ok] at hF
        obtain ⟨_, hk1, _, hk2, _, hpr, rfl⟩ := hF
        have hfr : (s.targetMode != .existing) = true := by simpa using hfresh
        simp only [hfr, if_true]
        rw [List.append_assoc F.froms, List.singleton_append]
        apply sim_of_rows _ ih hsc heval
        intro S lv g hS hlv hg hgc
        subst hS
        rw [← hlv]
        exact row_table_fresh hv hlab hu hsrc' (by have := slot_scoped hsrc' hsc2; rwa [hlv]) (by rwa [hlv])
          (checkKeys_ok hk1) (checkKeys_ok hk2).2 (by simpa using hpr) hfresh (findUnique_filter htnm) hprior hg hgc
    | computed ce =>
      simp only [bind_ok, ensure_ok] at hF
      obtain ⟨_, hprops, _, hkey, hF⟩ := hF
      have hprops' : (ce.properties.map (·.1)).Nodup := by simpa using hprops
      have hkey' : snm.key ≠ [] := by simpa using hkey
      have hu := relMapping_filter hr
      have hd : s.dir = .out ∨ s.dir = .inbound := by
        simp only [expandSupported, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsupp
        exact hsupp.1.1.1.1
      have heval : ∀ r, eval (graphOf m db) (.graphExpand s input) r =
          (eval (graphOf m db) input r).map (·.flatMap (expandRow (graphOf m db) s)) := by
        intro r; simp [eval, hsupp, hsh]
      obtain ⟨hsc1, hsc2⟩ := Frag.scoped_parts hsc
      have hsrc' := ctxLookup_ok hsrc
      by_cases hrank : (ce.orderBy.isEmpty && ce.limit.isNone) = true
      · rw [if_pos hrank] at hF
        have h1 : ce.orderBy = [] := by simp at hrank; exact hrank.1
        have h2 : ce.limit = none := by simp at hrank; exact hrank.2
        simp only [bind_ok] at hF
        obtain ⟨a, hfar, hF⟩ := hF
        rcases farNode_inv hfar with ⟨hex, tl, tp, tnm, tpre, rfl, htgt, htl⟩ | ⟨hfresh, tnm, rfl, htnm⟩
        · simp only [bind_ok, ensure_ok, pure_ok] at hF
          obtain ⟨_, htk0, _, hreads, rfl⟩ := hF
          have hfr : (s.targetMode != .existing) = false := by simp [hex]
          simp only [hfr, Bool.false_eq_true, if_false]
          rw [List.append_assoc F.conds]
          apply sim_of_rows _ ih hsc heval
          intro S lv g hS hlv hg hgc
          subst hS
          exact row_computed_existing hv hlab hd h1 h2 hu hsrc' (by have := slot_scoped hsrc' hsc2; rwa [hlv])
            (ctxLookup_ok htgt) hkey' (by simpa using htk0) hprops' hex htl
            (by by_cases hi : s.dir = .inbound <;> simp_all)
            (by by_cases hi : s.dir = .inbound <;> simp [hi]) rfl hprior hg hgc
        · simp only [bind_ok, ensure_ok, pure_ok] at hF
          obtain ⟨_, htk0, _, hreads, rfl⟩ := hF
          have hfr : (s.targetMode != .existing) = true := by simpa using hfresh
          simp only [hfr, if_true]
          rw [List.append_assoc F.conds]
          apply sim_of_rows _ ih hsc heval
          intro S lv g hS hlv hg hgc
          subst hS
          rw [← hlv]
          exact row_computed_fresh hv hlab hd h1 h2 hu hsrc' (by have := slot_scoped hsrc' hsc2; rwa [hlv])
            (by rwa [hlv]) hkey' hprops' hfresh (findUnique_filter htnm)
            (by by_cases hi : s.dir = .inbound <;> simp_all)
            (by by_cases hi : s.dir = .inbound <;> simp [hi]) rfl hprior hg hgc
      · rw [if_neg hrank] at hF
        simp only [bind_ok, ensure_ok, pure_ok] at hF
        obtain ⟨_, hfo, _, hreads, tnm, htnm, _, hnd, rfl⟩ := hF
        simp only [Bool.and_eq_true, beq_iff_eq] at hfo
        have hfresh : s.targetMode ≠ .existing := by simpa using hfo.1
        apply sim_of_rows _ ih hsc heval
        intro S lv g hS hlv hg hgc
        subst hS
        rw [← hlv]
        exact row_ranked hv hlab hfo.2 hu hsrc' (by have := slot_scoped hsrc' hsc2; rwa [hlv]) (by rwa [hlv])
          hkey' hprops' hfresh (findUnique_filter htnm) hreads (by simpa using hnd) hprior hg hgc
  · rw [if_neg hsh] at hF
    simp only [lowerVarHop, bind_ok] at hF
    obtain ⟨r, hr, hF⟩ := hF
    cases r with
    | computed => cases hF
    | table em =>
      simp only [bind_ok, ensure_ok, pure_ok, nearFarKeys_eq] at hF
      obtain ⟨_, hT, tnm, htnm, _, hk2, _, hk3, prior, hprior, _, hpb, _, hsl, hF⟩ := hF
      have hT' : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em] := by simpa using hT
      have hu := relMapping_filter hr
      have heval : ∀ r, eval (graphOf m db) (.graphExpand s input) r =
          (eval (graphOf m db) input r).map (·.flatMap (expandVar (graphOf m db) s)) := by
        intro r; simp [eval, hsupp, hsh]
      obtain ⟨hsc1, hsc2⟩ := Frag.scoped_parts hsc
      have hsrc' := ctxLookup_ok hsrc
      by_cases hrep : (nearFarLabels s.dir (.table em)).1 = (nearFarLabels s.dir (.table em)).2
      · have hr : ((nearFarLabels s.dir (.table em)).1 == (nearFarLabels s.dir (.table em)).2) = true :=
          beq_iff_eq.mpr hrep
        simp only [hr, ↓reduceIte, bind_ok, ensure_ok, pure_ok] at hF
        obtain ⟨_, hzero, _, hk1, hF⟩ := hF
        cases hmx : s.length.max with
        | none =>
          rw [hmx] at hF
          simp only [bind_ok, ensure_ok, pure_ok] at hF
          obtain ⟨_, _, rfl⟩ := hF
          rw [show F.conds = F.conds ++ [] from (List.append_nil _).symm]
          apply sim_of_rows _ ih hsc heval
          intro S lv g hS hlv hg hgc
          subst hS
          rw [← hlv]
          exact row_var_unbounded hv hlab hu hT' rfl (findUnique_filter htnm) (checkKeys_ok hk3) hmx
            (fun hz => by simpa [hz] using hzero) hrep hsrc' (by simpa using hsl) (by rwa [hlv])
            hprior hg hgc
        | some mx =>
          rw [hmx] at hF
          simp only [bind_ok, pure_ok] at hF
          split at hF
          · cases hF
          · rename_i c cs hq
            simp only [bind_ok, pure_ok] at hF
            obtain ⟨_, rfl, rfl⟩ := hF
            rw [show F.conds = F.conds ++ [] from (List.append_nil _).symm]
            apply sim_of_rows _ ih hsc heval
            intro S lv g hS hlv hg hgc
            subst hS
            rw [← hlv]
            exact row_var hv hlab hu hT' rfl (findUnique_filter htnm) (checkKeys_ok hk2).2
              (checkKeys_ok hk3) hmx (fun hz => by simpa [hz] using hzero) (.inl ⟨hrep, (checkKeys_ok hk1).2⟩)
              hsrc' (by simpa using hsl) (by rwa [hlv]) hprior
              (by simpa using hpb) (by simpa only [nearFarKeys_eq] using hq) hg hgc
      · have hr : ((nearFarLabels s.dir (.table em)).1 == (nearFarLabels s.dir (.table em)).2) = false :=
          beq_eq_false_iff_ne.mpr hrep
        simp only [hr, Bool.false_eq_true, ↓reduceIte, bind_ok, ensure_ok, pure_ok] at hF
        obtain ⟨_, hz, rfl⟩ := hF
        have hzero : s.length.min = 0 → labelMatch s.targetLabels snm.label = false := by
          intro h
          simpa [h] using hz
        by_cases hdepth : (decide (s.length.min ≤ 1) && s.length.max.all (1 ≤ ·)) = true
        · simp only [if_pos hdepth]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdepth
          rw [show F.conds = F.conds ++ [] from (List.append_nil _).symm]
          apply sim_of_rows _ ih hsc heval
          intro S lv g hS hlv hg hgc
          subst hS
          rw [← hlv]
          exact row_var_disjoint_one hv hlab hu hT' rfl (findUnique_filter htnm)
            (checkKeys_ok hk2).2 (checkKeys_ok hk3) hdepth.1 hdepth.2 hzero hrep
            hsrc' (by simpa using hsl) (by rwa [hlv]) hprior (by simpa using hpb) hg hgc
        · simp only [if_neg hdepth]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdepth
          rw [show F.conds = F.conds ++ [] from (List.append_nil _).symm]
          apply sim_of_rows _ ih hsc heval
          intro S lv g hS hlv hg hgc
          subst hS
          rw [← hlv]
          exact row_var_disjoint_empty hv hlab hu hT' rfl (findUnique_filter htnm) hdepth hzero hrep hsrc' hg

end CypherLean
