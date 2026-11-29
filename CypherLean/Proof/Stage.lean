import CypherLean.Proof.ExpandMain
import CypherLean.Proof.Lists

/-!
# RETURN, DISTINCT, ORDER BY, SKIP/LIMIT
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem eval_peelSlice (G : PGraph α) (n : Node) (r : BRow α) :
    eval G n r = (eval G (peelSlice n).2.2 r).map (window (peelSlice n).1 (peelSlice n).2.1) := by
  unfold peelSlice
  split
  · simp [eval, window]; rfl
  · cases eval G n r <;> simp [window]

theorem sortKeys_nil (rows : List (BRow α)) : sortKeys [] rows = rows := by
  have : (fun x y : BRow α => cmpKeys (([] : List (Den α × SortDir × NullsOrder)).map fun k => (k.2.1, k.2.2))
      (([] : List (Den α × SortDir × NullsOrder)).map fun k => cellOf (k.1 x))
      (([] : List (Den α × SortDir × NullsOrder)).map fun k => cellOf (k.1 y)) == .lt) = fun _ _ => false := by
    funext x y; simp [cmpKeys]
  simp only [sortKeys, this, sortBy_never]

theorem eval_peelSort (G : PGraph α) (n : Node) (r : BRow α) :
    eval G n r = (denoteSortKeys (α := α) (peelSort n).1).bind
      fun kd => (eval G (peelSort n).2 r).map (sortKeys kd) := by
  unfold peelSort
  split
  · simp only [eval, Option.bind_eq_bind]
    cases denoteSortKeys (α := α) _ <;> cases eval G _ r <;> rfl
  · simp only [denoteSortKeys, Option.some_bind]; cases eval G n r <;> simp [sortKeys_nil]

theorem eval_peelDistinct (G : PGraph α) (n : Node) (r : BRow α) :
    eval G n r = (eval G (peelDistinct n).2 r).map fun rows => match (peelDistinct n).1 with
      | some ks => uniqueBy (fun x => ks.map x) rows
      | none => rows := by
  cases n <;> try simp [peelDistinct]
  rename_i ks mode bulk n'
  cases mode <;> simp [peelDistinct, eval]


/-- A returned row, as named graph values and as a named SQL row. -/
def outG (fields : List String) (x : BRow α) : List (String × GVal α) := fields.map fun f => (f, x f)
def outS (o : OutRow α) : List (String × GVal α) := o.map fun c => (c.1, ofCell c.2)

theorem returnItems_ok {m : Mapping} {db : Tables α} (ctx : Ctx) :
    ∀ (fields : List String) (items : List (Sql.Expr × String)), fields.mapM (returnItem ctx) = .ok items →
      ∀ x T grp, Agrees m db ctx x T → outG fields x = outS (evalItems db T grp items)
  | [], items, h => by simp [pure_ok] at h; subst h; intro x T grp _; rfl
  | f :: fs, items, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨it, hit, its, hits, rfl⟩ := h
    intro x T grp hag
    simp only [returnItem, bind_ok] at hit
    obtain ⟨s, hs, hit⟩ := hit
    cases s with
    | val e =>
      simp only [bind_ok, ensure_ok, pure_ok] at hit
      obtain ⟨_, hna, rfl⟩ := hit
      have ha := hag f _ (ctxLookup_ok hs)
      simp only [outG, outS, List.map_cons, evalItems] at ⊢
      rw [noAgg_grp db T grp e hna]
      simp only [List.cons.injEq, Prod.mk.injEq, true_and]
      exact ⟨ha, returnItems_ok ctx fs its hits x T grp hag⟩
    | _ => cases hit

theorem outS_inj (a b : OutRow α) (h : outS a = outS b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [outS]
  | cons x xs ih =>
    cases b with
    | nil => simp [outS] at h
    | cons y ys =>
      simp only [outS, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [Prod.ext h1 (ofCell_inj _ _ h2), ih ys h3]

theorem outG_eq (fields : List String) (a c : BRow α) : outG fields a = outG fields c ↔ fields.map a = fields.map c := by
  constructor
  · intro h; have := congrArg (List.map Prod.snd) h; simpa [outG, Function.comp_def] using this
  · intro h; simp only [outG]; apply List.map_congr_left; intro f hf
    rw [List.map_inj_left.mp h f hf]

theorem outG_get {fields : List String} {x : BRow α} {o : OutRow α} (h : outG fields x = outS o) {i : Nat} {f : String}
    (hi : fields[i]? = some f) : cellOf (x f) = o[i]?.bind (·.2) := by
  have := congrArg (·[i]?) h
  simp only [outG, outS, List.getElem?_map, hi, Option.map_some'] at this
  cases ho : o[i]? with
  | none => simp [ho] at this
  | some c => simp [ho] at this; simp [this.2, cellOf_ofCell]

theorem indexOf_get {b : String} : ∀ {l : List String} {i : Nat}, indexOf b l = some i → l[i]? = some b
  | [], _, h => by simp [indexOf] at h
  | x :: xs, i, h => by
    simp only [indexOf] at h
    split at h
    · rename_i hx; cases h; simp [hx]
    · cases hj : indexOf b xs with
      | none => simp [hj] at h
      | some j => simp [hj] at h; subst h; simpa using indexOf_get hj

theorem sortBinding_denote {e : GraphIR.Expr} {b : String} (h : sortBinding e = some b) :
    denote (α := α) e = some fun x => x b := by
  unfold sortBinding at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem ordinal_ok (fields : List String) :
    ∀ (keys : List SortKey) (ord : List (Nat × SortDir × NullsOrder)), keys.mapM (ordinal fields) = .ok ord →
      ∃ kd, denoteSortKeys (α := α) keys = some kd ∧ kd.map (fun k => (k.2.1, k.2.2)) = ord.map (fun k => (k.2.1, k.2.2)) ∧
        ∀ (x : BRow α) (o : OutRow α), outG fields x = outS o →
          kd.map (fun k => cellOf (k.1 x)) = ord.map fun k => o[k.1]?.bind (·.2)
  | [], ord, h => by simp [pure_ok] at h; subst h; exact ⟨[], rfl, rfl, fun _ _ _ => rfl⟩
  | k :: ks, ord, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨o1, h1, os, hos, rfl⟩ := h
    obtain ⟨kd, hkd, hdir, hval⟩ := ordinal_ok fields ks os hos
    simp only [ordinal] at h1
    cases hb : sortBinding k.expr with
    | none => simp [hb] at h1
    | some b =>
      simp only [hb] at h1
      have hden := sortBinding_denote (α := α) hb
      cases hi : indexOf b fields with
      | none => simp [hi] at h1
      | some i =>
        simp only [hi, bind_ok, ensure_ok, pure_ok] at h1
        obtain ⟨_, _, rfl⟩ := h1
        refine ⟨(fun x => x b, k.dir, k.nulls) :: kd, by simp [denoteSortKeys, hden, hkd], by simp [hdir], ?_⟩
        intro x o hxo
        simp only [List.map_cons, hval x o hxo, outG_get hxo (indexOf_get hi)]

theorem Forall2.windowed {R : β → γ → Prop} (off : Nat) (lim : Option Nat) {xs ys} (h : Forall2 R xs ys) :
    Forall2 R (Sql.window off lim xs) (Sql.window off lim ys) := by
  unfold Sql.window
  split
  · exact (h.drop _).take _
  · exact h.drop _

theorem stage_agrees {m : Mapping} {db : Tables α} (S : Stack α) (lv : Level α) (fs : List String)
    (x : BRow α) (row : OutRow α) (h : outG fs x = outS row) :
    Agrees m db (stageCtx S.length fs lv.length) x (S ++ [lv ++ [lookupCell row]]) := by
  intro b slot hs
  induction fs generalizing row with
  | nil => simp [stageCtx, ctxSlot] at hs
  | cons f fs ih =>
    cases row with
    | nil => simp [outG, outS] at h
    | cons c cs =>
      simp only [outG, outS, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      change ctxSlot ((f, _) :: stageCtx S.length fs lv.length) b = some slot at hs
      rw [ctxSlot_cons] at hs
      split at hs
      · rename_i he
        subst b
        cases hs
        show x f = ofCell (lookupCol _ _ _ _)
        rw [lookupCol_last]
        simpa [lookupCell, h.1.1] using h.1.2
      · rename_i hne
        have rec := ih cs h.2 hs
        have slotEq : slot = Slot.val (.col S.length lv.length b) := by
          have hs' : (b, slot) ∈ stageCtx S.length fs lv.length := by
            unfold ctxSlot at hs
            cases hh : List.find? (fun p : String × Slot => p.1 == b) (stageCtx S.length fs lv.length) with
            | none => simp [hh] at hs
            | some p =>
              simp [hh] at hs
              have hp := List.mem_of_find?_eq_some hh
              have he := List.find?_some hh
              rw [← beq_iff_eq.mp he, ← hs]
              exact hp
          obtain ⟨_, _, he⟩ := List.mem_map.mp hs'
          cases he
          rfl
        subst slot
        change x b = ofCell (lookupCol _ _ _ _) at rec ⊢
        rw [lookupCol_last] at rec ⊢
        have hn : c.1 ≠ b := by simpa [← h.1.1, eq_comm] using hne
        simpa [lookupCell, hn] using rec

def stageRows (d : Option (List String)) (keys : List (Den α × SortDir × NullsOrder))
    (off : Nat) (lim : Option Nat) (rs : List (BRow α)) :=
  window off lim (sortKeys keys (match d with
    | some fs => uniqueBy (fun x => fs.map x) rs
    | none => rs))

theorem evalItems_append (db : Tables α) (T : Stack α) (grp : List (Level α)) (a b : List (Sql.Expr × String)) :
    evalItems db T grp (a ++ b) = evalItems db T grp a ++ evalItems db T grp b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [evalItems, ih]

theorem evalItems_length (db : Tables α) (T : Stack α) (grp : List (Level α)) (items : List (Sql.Expr × String)) :
    (evalItems db T grp items).length = items.length := by
  induction items with
  | nil => rfl
  | cons x xs ih => simp [evalItems, ih]

theorem lowerSortKeysLoop_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) (ctx : Ctx) (fields : List String) :
    ∀ (base : Nat) (keys : List SortKey) (extra : List (Sql.Expr × String)) (ord : List (Nat × SortDir × NullsOrder)),
      fields.length ≤ base →
      lowerSortKeysLoop ctx fields base keys = .ok (extra, ord) →
      ∃ kd, denoteSortKeys (α := α) keys = some kd ∧ kd.map (fun k => (k.2.1, k.2.2)) = ord.map (fun k => (k.2.1, k.2.2)) ∧
        ∀ (x : BRow α) (T : Stack α) (grp : List (Level α)) (o0 : OutRow α),
          Agrees m db ctx x T →
          o0.length = base →
          outG fields x = outS (o0.take fields.length) →
          let o := o0 ++ evalItems db T grp extra
          kd.map (fun k => cellOf (k.1 x)) = ord.map fun k => o[k.1]?.bind (·.2)
  | _, [], extra, ord, _, h => by
    simp only [lowerSortKeysLoop, pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | base, k :: ks, extra, ord, hle, h => by
    simp only [lowerSortKeysLoop, bind_ok, ensure_ok] at h
    obtain ⟨_, _, h⟩ := h
    have hstep : ∀ (e : Sql.Expr) (extra' : List (Sql.Expr × String)) (rest : List (Nat × SortDir × NullsOrder)),
        lowerExpr ctx k.expr = .ok e → e.noAgg = true →
        lowerSortKeysLoop ctx fields (base + 1) ks = .ok (extra', rest) →
        extra = (e, "__ord_" ++ toString base) :: extra' →
        ord = (base, k.dir, k.nulls) :: rest →
        ∃ kd, denoteSortKeys (α := α) (k :: ks) = some kd ∧
          kd.map (fun k => (k.2.1, k.2.2)) = ord.map (fun k => (k.2.1, k.2.2)) ∧
          ∀ (x : BRow α) (T : Stack α) (grp : List (Level α)) (o0 : OutRow α),
            Agrees m db ctx x T → o0.length = base → outG fields x = outS (o0.take fields.length) →
            let o := o0 ++ evalItems db T grp extra
            kd.map (fun k => cellOf (k.1 x)) = ord.map fun k => o[k.1]?.bind (·.2) := by
      intro e extra' rest he hna hrest hex hord
      subst hex; subst hord
      obtain ⟨f, hden, hok⟩ := lowerExpr_ok m db hv ctx k.expr e he
      obtain ⟨kd, hkd, hdir, hval⟩ := lowerSortKeysLoop_ok hv ctx fields (base + 1) ks extra' rest (Nat.le_succ_of_le hle) hrest
      refine ⟨(f, k.dir, k.nulls) :: kd, by simp [denoteSortKeys, hden, hkd], by simp [hdir], ?_⟩
      intro x T grp o0 hag ho0 hout
      dsimp only
      have h1 : cellOf (f x) = (o0 ++ evalItems db T grp ((e, "__ord_" ++ toString base) :: extra'))[base]?.bind (·.2) := by
        simp only [evalItems, List.getElem?_append_right (Nat.le_of_eq ho0), ho0, Nat.sub_self,
          List.getElem?_cons_zero, Option.bind_some, noAgg_grp db T grp e hna, hok x T hag, cellOf_ofCell]
        rfl
      have h2 := hval x T grp (o0 ++ [("__ord_" ++ toString base, evalExpr db T grp e)]) hag
        (by simp [ho0]) (by rw [List.take_append_of_le_length (by rw [ho0]; exact hle)]; exact hout)
      simp only [List.append_assoc, List.singleton_append] at h2
      simpa only [List.map_cons, evalItems, h1] using congrArg ((cellOf (f x)) :: ·) h2
    cases hb : sortBinding k.expr with
    | none =>
      simp only [hb, bind_ok, ensure_ok, pure_ok, Prod.mk.injEq] at h
      obtain ⟨e, he, _, hna, _, _, ⟨extra', rest⟩, hrest, hex, hord⟩ := h
      exact hstep e extra' rest he hna hrest hex.symm hord.symm
    | some b =>
      simp only [hb] at h
      cases hi : indexOf b fields with
      | none =>
        simp only [hi, bind_ok, ensure_ok, pure_ok, Prod.mk.injEq] at h
        obtain ⟨e, he, _, hna, _, _, ⟨extra', rest⟩, hrest, hex, hord⟩ := h
        exact hstep e extra' rest he hna hrest hex.symm hord.symm
      | some i =>
        simp only [hi, bind_ok, pure_ok, Prod.mk.injEq] at h
        obtain ⟨⟨extra', rest⟩, hrest, rfl, rfl⟩ := h
        have hden := sortBinding_denote (α := α) hb
        obtain ⟨kd, hkd, hdir, hval⟩ := lowerSortKeysLoop_ok hv ctx fields base ks extra' rest hle hrest
        refine ⟨(fun x => x b, k.dir, k.nulls) :: kd, by simp [denoteSortKeys, hden, hkd], by simp [hdir], ?_⟩
        intro x T grp o0 hag ho0 hout
        have hget := indexOf_get hi
        have hilt : i < fields.length :=
          match Nat.lt_or_ge i fields.length with
          | .inl hlt => hlt
          | .inr hge => by rw [List.getElem?_eq_none hge] at hget; cases hget
        have h1 : cellOf (x b) = (o0 ++ evalItems db T grp extra')[i]?.bind (·.2) := by
          have htake := outG_get hout hget
          rw [List.getElem?_take_of_lt hilt] at htake
          rw [List.getElem?_append_left (by rw [ho0]; exact Nat.lt_of_lt_of_le hilt hle)]
          exact htake
        simp only [List.map_cons, h1, hval x T grp o0 hag ho0 hout]

theorem stage_agrees_append {m : Mapping} {db : Tables α} (S : Stack α) (lv : Level α) (fs : List String)
    (x : BRow α) (row extra : OutRow α) (h : outG fs x = outS row) :
    Agrees m db (stageCtx S.length fs lv.length) x (S ++ [lv ++ [lookupCell (row ++ extra)]]) := by
  intro b slot hs
  induction fs generalizing row with
  | nil => simp [stageCtx, ctxSlot] at hs
  | cons f fs ih =>
    cases row with
    | nil => simp [outG, outS] at h
    | cons c cs =>
      simp only [outG, outS, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      change ctxSlot ((f, _) :: stageCtx S.length fs lv.length) b = some slot at hs
      rw [ctxSlot_cons] at hs
      split at hs
      · rename_i he
        subst b
        cases hs
        show x f = ofCell (lookupCol _ _ _ _)
        rw [lookupCol_last]
        simpa [lookupCell, h.1.1] using h.1.2
      · rename_i hne
        have rec := ih cs h.2 hs
        have slotEq : slot = Slot.val (.col S.length lv.length b) := by
          have hs' : (b, slot) ∈ stageCtx S.length fs lv.length := by
            unfold ctxSlot at hs
            cases hh : List.find? (fun p : String × Slot => p.1 == b) (stageCtx S.length fs lv.length) with
            | none => simp [hh] at hs
            | some p =>
              simp [hh] at hs
              have hp := List.mem_of_find?_eq_some hh
              have he := List.find?_some hh
              rw [← beq_iff_eq.mp he, ← hs]
              exact hp
          obtain ⟨_, _, he⟩ := List.mem_map.mp hs'
          cases he
          rfl
        subst slot
        change x b = ofCell (lookupCol _ _ _ _) at rec ⊢
        rw [lookupCol_last] at rec ⊢
        have hn : c.1 ≠ b := by simpa [← h.1.1, eq_comm] using hne
        simpa [lookupCell, hn] using rec

theorem outS_wrap (db : Tables α) (S : Stack α) (fields : List String) (x : BRow α) (o : OutRow α)
    (h : outG fields x = outS (o.take fields.length)) :
    outG fields x = outS (evalItems db (S ++ [[lookupCell o]]) [[lookupCell o]]
      (fields.map fun f => (.col S.length 0 f, f))) := by
  have hrow : o = o.take fields.length ++ o.drop fields.length := (List.take_append_drop fields.length o).symm
  have hmem : ∀ (fs : List String) (row extra : OutRow α), outG fs x = outS row →
      ∀ f ∈ fs, x f = ofCell (lookupCell (row ++ extra) f) := by
    intro fs
    induction fs with
    | nil => intro _ _ _ _ hf; cases hf
    | cons g gs ih =>
      intro row extra h' f hf
      cases row with
      | nil => simp [outG, outS] at h'
      | cons c cs =>
        simp only [outG, outS, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h'
        by_cases hfg : g = f
        · subst hfg; simpa [lookupCell, h'.1.1] using h'.1.2
        · have hf' : f ∈ gs := by
            rcases List.mem_cons.mp hf with rfl | h''
            · exact absurd rfl hfg
            · exact h''
          have hne : (c.1 == f) = false := beq_false_of_ne (by simpa [← h'.1.1] using hfg)
          simpa [lookupCell, List.find?_cons, hne] using ih cs extra h'.2 f hf'
  have hfs : ∀ f ∈ fields, x f = ofCell (lookupCell o f) := by
    intro f hf; rw [hrow]; exact hmem fields (o.take fields.length) (o.drop fields.length) h f hf
  clear h hrow hmem
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    simp only [outG, outS, List.map_cons, evalItems, evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, List.cons.injEq, Prod.mk.injEq, true_and]
    exact ⟨hfs f (List.mem_cons_self ..), ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))⟩

theorem lookupCell_evalItems_mem {db : Tables α} {T : Stack α} {grp : List (Level α)}
    {items : List (Sql.Expr × String)} (hnd : (items.map Prod.snd).Nodup)
    {e : Sql.Expr} {n : String} (hmem : (e, n) ∈ items) (extra : OutRow α) :
    lookupCell (evalItems db T grp items ++ extra) n = evalExpr db T grp e := by
  induction items with
  | nil => cases hmem
  | cons it its ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [evalItems, List.cons_append, lookupCell, List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · simp
    · have hne : (it.2 == n) = false := by
        apply beq_false_of_ne; intro heq
        exact hnd.1 (heq ▸ List.mem_map.mpr ⟨(e, n), hm, rfl⟩)
      simp only [hne]
      exact ih hnd.2 hm

theorem stageSlots_agrees {m : Mapping} {db : Tables α} (ctx : Ctx) (S : Stack α) (lv : Level α)
    (fields : List String) (staged : List (List (Sql.Expr × String) × (Nat → Nat → Slot)))
    (hs : fields.mapM (stageSlot ctx) = .ok staged)
    (hnd : ((staged.flatMap Prod.fst).map Prod.snd).Nodup)
    (x : BRow α) (hag : Agrees m db ctx x (S ++ [lv])) (extra : OutRow α) :
    Agrees m db ((fields.zip (staged.map Prod.snd)).map fun p => (p.1, p.2 S.length 0))
      x (S ++ [[lookupCell (evalItems db (S ++ [lv]) [lv] (staged.flatMap Prod.fst) ++ extra)]]) := by
  have hlen : fields.length = staged.length := by
    clear hnd hag extra
    induction fields generalizing staged with
    | nil => simp [pure_ok] at hs; subst hs; rfl
    | cons f fs ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hs
      obtain ⟨_, _, _, h2, rfl⟩ := hs; simp [ih _ h2]
  have hmem_pair : ∀ (b : String) (slot : Slot),
      ctxSlot ((fields.zip (staged.map Prod.snd)).map fun p => (p.1, p.2 S.length 0)) b = some slot →
      ∃ it mk, (it, mk) ∈ staged ∧ stageSlot ctx b = .ok (it, mk) ∧ slot = mk S.length 0 := by
    intro b slot hbs
    have hmem : (b, slot) ∈ (fields.zip (staged.map Prod.snd)).map fun p => (p.1, p.2 S.length 0) := by
      unfold ctxSlot at hbs
      cases hf : List.find? (fun p : String × Slot => p.1 == b)
          ((fields.zip (staged.map Prod.snd)).map fun p => (p.1, p.2 S.length 0)) with
      | none => simp [hf] at hbs
      | some p =>
        rw [hf] at hbs
        simp only [Option.map_some', Option.some.injEq] at hbs
        have h1 : p.1 = b := by have h' := List.find?_some hf; exact beq_iff_eq.mp h'
        rw [← h1, ← hbs]
        exact List.mem_of_find?_eq_some hf
    clear hnd hag extra hbs
    induction fields generalizing staged with
    | nil => simp at hmem
    | cons f fs ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hs
      obtain ⟨⟨it1, mk1⟩, h1, rest, hrest, rfl⟩ := hs
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hm
      · exact ⟨it1, mk1, List.mem_cons_self .., h1, rfl⟩
      · obtain ⟨it, mk, hm1, hm2, hm3⟩ := ih rest hrest (by simpa using hlen) hm
        exact ⟨it, mk, List.mem_cons_of_mem _ hm1, hm2, hm3⟩
  intro b slot hbs
  obtain ⟨it, mk, hst, hslot, rfl⟩ := hmem_pair b slot hbs
  have hsub : ∀ p ∈ it, p ∈ staged.flatMap Prod.fst :=
    fun p hp => List.mem_flatMap.mpr ⟨(it, mk), hst, hp⟩
  simp only [stageSlot, bind_ok] at hslot
  obtain ⟨s0, hs0, hslot⟩ := hslot
  cases s0 with
  | val e =>
    simp only [bind_ok, ensure_ok, pure_ok, Prod.mk.injEq] at hslot
    obtain ⟨_, hna, rfl, rfl⟩ := hslot
    have h1 := lookupCell_evalItems_mem (db := db) (T := S ++ [lv]) (grp := [lv]) hnd
      (hsub (e, b) (List.mem_cons_self ..)) extra
    change x b = ofCell (lookupCol _ _ _ _)
    simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rw [h1, noAgg_grp _ _ _ _ hna]
    exact hag b _ (ctxLookup_ok hs0)
  | node l p nm pre =>
    simp only [bind_ok, ensure_ok, pure_ok, Prod.mk.injEq] at hslot
    obtain ⟨_, _, rfl, rfl⟩ := hslot
    have hcols : ∀ c ∈ nodeCols nm,
        lookupCol (S ++ [[lookupCell (evalItems db (S ++ [lv]) [lv] (staged.flatMap Prod.fst) ++ extra)]])
          S.length 0 (b ++ "." ++ c) = lookupCol (S ++ [lv]) l p (pre ++ c) := by
      intro c hc
      have hm : (Sql.Expr.col l p (pre ++ c), b ++ "." ++ c) ∈ staged.flatMap Prod.fst :=
        hsub _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      rw [lookupCell_evalItems_mem hnd hm extra]
      rfl
    rcases hag b _ (ctxLookup_ok hs0) with ⟨hnm, r, hr, hxb, hrc⟩ | ⟨hxb, hrc⟩
    · exact .inl ⟨hnm, r, hr, hxb, fun c hc => by rw [hcols c hc]; exact hrc c hc⟩
    · exact .inr ⟨hxb, fun c hc => by rw [hcols c hc]; exact hrc c hc⟩
  | rel _ _ _ => cases hslot
  | path _ => cases hslot
  | untracked => cases hslot

theorem stageSlots_inj {m : Mapping} {db : Tables α} (hv : ValidDb m db) (ctx : Ctx) (S : Stack α) :
    ∀ (fields : List String) (staged : List (List (Sql.Expr × String) × (Nat → Nat → Slot))),
      fields.mapM (stageSlot ctx) = .ok staged →
      ∀ (x1 x2 : BRow α) (lv1 lv2 : Level α),
        Agrees m db ctx x1 (S ++ [lv1]) → Agrees m db ctx x2 (S ++ [lv2]) →
        (evalItems db (S ++ [lv1]) [lv1] (staged.flatMap Prod.fst) =
          evalItems db (S ++ [lv2]) [lv2] (staged.flatMap Prod.fst) ↔ fields.map x1 = fields.map x2)
  | [], staged, hs, _, _, _, _, _, _ => by simp [pure_ok] at hs; subst hs; simp [evalItems]
  | f :: fs, staged, hs, x1, x2, lv1, lv2, hag1, hag2 => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at hs
    obtain ⟨⟨it1, mk1⟩, h1, rest, hrest, rfl⟩ := hs
    have ih := stageSlots_inj hv ctx S fs rest hrest x1 x2 lv1 lv2 hag1 hag2
    simp only [List.flatMap_cons, evalItems_append, List.map_cons, List.cons.injEq]
    have hlen_eq : (evalItems db (S ++ [lv1]) [lv1] it1).length = (evalItems db (S ++ [lv2]) [lv2] it1).length := by
      simp [evalItems_length]
    have happ : evalItems db (S ++ [lv1]) [lv1] it1 ++ evalItems db (S ++ [lv1]) [lv1] (rest.flatMap Prod.fst) =
        evalItems db (S ++ [lv2]) [lv2] it1 ++ evalItems db (S ++ [lv2]) [lv2] (rest.flatMap Prod.fst) ↔
        evalItems db (S ++ [lv1]) [lv1] it1 = evalItems db (S ++ [lv2]) [lv2] it1 ∧
        evalItems db (S ++ [lv1]) [lv1] (rest.flatMap Prod.fst) = evalItems db (S ++ [lv2]) [lv2] (rest.flatMap Prod.fst) :=
      ⟨fun h => List.append_inj h hlen_eq, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    rw [happ, ih]
    suffices evalItems db (S ++ [lv1]) [lv1] it1 = evalItems db (S ++ [lv2]) [lv2] it1 ↔ x1 f = x2 f by
      rw [this]
    simp only [stageSlot, bind_ok] at h1
    obtain ⟨s0, hs0, h1⟩ := h1
    cases s0 with
    | val e =>
      simp only [bind_ok, ensure_ok, pure_ok, Prod.mk.injEq] at h1
      obtain ⟨_, hna, rfl, _⟩ := h1
      simp only [evalItems, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      rw [noAgg_grp db (S ++ [lv1]) [lv1] e hna, noAgg_grp db (S ++ [lv2]) [lv2] e hna]
      have ha1 := hag1 f _ (ctxLookup_ok hs0)
      have ha2 := hag2 f _ (ctxLookup_ok hs0)
      rw [ha1, ha2]
      exact ⟨fun h => congrArg ofCell h, fun h => ofCell_inj _ _ h⟩
    | node l p nm pre =>
      simp only [bind_ok, ensure_ok, pure_ok, Prod.mk.injEq] at h1
      obtain ⟨_, hne, rfl, _⟩ := h1
      have hne' : nm.key ≠ [] := by simpa using hne
      have hev_cols : ∀ (lv : Level α) (g : String → Option α),
          (∀ c ∈ nodeCols nm, lookupCol (S ++ [lv]) l p (pre ++ c) = g c) →
          evalItems db (S ++ [lv]) [lv] ((nodeCols nm).map fun c => (Sql.Expr.col l p (pre ++ c), f ++ "." ++ c)) =
            (nodeCols nm).map fun c => (f ++ "." ++ c, g c) := by
        intro lv g hg
        have hgo : ∀ cs : List String, (∀ c ∈ cs, lookupCol (S ++ [lv]) l p (pre ++ c) = g c) →
            evalItems db (S ++ [lv]) [lv] (cs.map fun c => (Sql.Expr.col l p (pre ++ c), f ++ "." ++ c)) =
              cs.map fun c => (f ++ "." ++ c, g c) := by
          intro cs; induction cs with
          | nil => intro _; rfl
          | cons c cs ihc =>
            intro hcs
            simp only [List.map_cons, evalItems, evalExpr, hcs c (List.mem_cons_self ..),
              ihc (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]
        exact hgo (nodeCols nm) hg
      rcases hag1 f _ (ctxLookup_ok hs0) with ⟨hnm1, r1, hr1, hx1, hc1⟩ | ⟨hx1, hc1⟩ <;>
        rcases hag2 f _ (ctxLookup_ok hs0) with ⟨hnm2, r2, hr2, hx2, hc2⟩ | ⟨hx2, hc2⟩
      · rw [hev_cols lv1 r1 hc1, hev_cols lv2 r2 hc2, hx1, hx2]
        constructor
        · intro heq
          have hkey_eq : nm.key.map r1 = nm.key.map r2 := by
            apply List.map_congr_left
            intro k hk
            have hm := List.map_inj_left.mp heq k (mem_nodeCols_key hk)
            exact (Prod.mk.inj hm).2
          rw [node_key_unique hv hnm1 hr1 hr2 hkey_eq]
        · intro heq
          simp only [GVal.node.injEq, nodeOf, GNode.mk.injEq] at heq
          rw [node_key_unique hv hnm1 hr1 hr2 heq.2.1]
      · rw [hev_cols lv1 r1 hc1, hev_cols lv2 (fun _ => none) hc2, hx1, hx2]
        constructor
        · intro heq
          obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne'
          have hm := (Prod.mk.inj (List.map_inj_left.mp heq k (mem_nodeCols_key hk))).2
          have hsome := (hv.1 nm hnm1).1 r1 hr1 k hk
          simp [hm] at hsome
        · intro heq; cases heq
      · rw [hev_cols lv1 (fun _ => none) hc1, hev_cols lv2 r2 hc2, hx1, hx2]
        constructor
        · intro heq
          obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne'
          have hm := (Prod.mk.inj (List.map_inj_left.mp heq k (mem_nodeCols_key hk))).2
          have hsome := (hv.1 nm hnm2).1 r2 hr2 k hk
          simp [← hm] at hsome
        · intro heq; cases heq
      · rw [hev_cols lv1 (fun _ => none) hc1, hev_cols lv2 (fun _ => none) hc2, hx1, hx2]
        simp
    | rel _ _ _ => cases h1
    | path _ => cases h1
    | untracked => cases h1

theorem evalItems_base_eq (db : Tables α) (S : Stack α) (items : List (Sql.Expr × String))
    (hnd : (items.map Prod.snd).Nodup) (r : OutRow α) (hr : r.map Prod.fst = items.map Prod.snd) :
    evalItems db (S ++ [[lookupCell r]]) [[lookupCell r]] ((items.map Prod.snd).map fun n => (.col S.length 0 n, n)) = r := by
  have hgo : ∀ (ns : List String) (r0 : OutRow α), ns.Nodup → r0.map Prod.fst = ns →
      (∀ n ∈ ns, lookupCell r n = lookupCell r0 n) →
      evalItems db (S ++ [[lookupCell r]]) [[lookupCell r]] (ns.map fun n => (.col S.length 0 n, n)) = r0 := by
    intro ns; induction ns with
    | nil => intro r0 _ hr0 _; cases r0 with | nil => rfl | cons _ _ => simp at hr0
    | cons n ns ih =>
      intro r0 hnd0 hr0 hlook
      rw [List.nodup_cons] at hnd0
      cases r0 with
      | nil => simp at hr0
      | cons c cs =>
        simp only [List.map_cons, List.cons.injEq] at hr0
        obtain ⟨hc1, hcs⟩ := hr0
        simp only [List.map_cons, evalItems, evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, List.cons.injEq]
        refine ⟨?_, ih cs hnd0.2 hcs (fun f hf => ?_)⟩
        · have h1 := hlook n (List.mem_cons_self ..)
          simp only [lookupCell, List.find?_cons, hc1, beq_self_eq_true] at h1
          exact Prod.ext hc1.symm h1
        · have h1 := hlook f (List.mem_cons_of_mem _ hf)
          have hne : (c.1 == f) = false := by
            apply beq_false_of_ne; intro heq; rw [hc1] at heq; exact hnd0.1 (heq ▸ hf)
          simpa [lookupCell, List.find?_cons, hne] using h1
  exact hgo (items.map Prod.snd) r hnd hr (fun _ _ => rfl)

theorem evalItems_fst_eq (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ items : List (Sql.Expr × String), (evalItems db T grp items).map Prod.fst = items.map Prod.snd
  | [] => rfl
  | _ :: xs => by simp [evalItems, evalItems_fst_eq db T grp xs]

theorem sim_stage {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {ctx : Ctx}
    {n result : Node} {F R : Frag} {d : Option (List String)} {keys : List SortKey} {off lim}
    (ih : Sim m db lvl base ctx n F)
    (he : ∀ r, eval (graphOf m db) result r = do
      let kd ← denoteSortKeys keys
      let rs ← eval (graphOf m db) n r
      pure (stageRows d kd off lim rs))
    (h : lowerStage lvl base F d keys off lim = .ok R) : Sim m db lvl base ctx result R := by
  simp only [lowerStage, bind_ok, ensure_ok, beq_iff_eq] at h
  obtain ⟨_, rfl, _, hnd, _, hd, h⟩ := h
  intro S lv r hS h0 ha hc
  subst lvl
  obtain rfl := List.eq_nil_of_length_eq_zero h0
  obtain ⟨rs, hrs, rel, closed⟩ := ih S [] r rfl rfl ha hc
  let fs := F.ctx.map Prod.fst
  cases hret : (F.ctx.map Prod.fst).mapM (returnItem F.ctx) with
  | ok items =>
    rw [hret] at h
    have hi : fs.mapM (returnItem F.ctx) = .ok items := hret
    have hlen_items : items.length = fs.length := by
      have : ∀ (l : List String) (its : List (Sql.Expr × String)), l.mapM (returnItem F.ctx) = .ok its → its.length = l.length := by
        intro l; induction l with
        | nil => intro its h; simp [pure_ok] at h; subst h; rfl
        | cons a as ih =>
          intro its h; simp only [List.mapM_cons, bind_ok, pure_ok] at h
          obtain ⟨_, _, _, h2, rfl⟩ := h; simp [ih _ h2]
      exact this fs items hi
    cases d with
    | none =>
      simp only [bind_ok, pure_ok] at h
      obtain ⟨⟨extra, ord⟩, hord, rfl⟩ := h
      obtain ⟨kd, hkd, dirs, vals⟩ := lowerSortKeysLoop_ok (α := α) hv F.ctx fs fs.length keys extra ord (Nat.le_refl _) hord
      let projected := (fragRows db S [] F).map fun lv => evalItems db (S ++ [lv]) [lv] (items ++ extra)
      let P := fun (x : BRow α) (o : OutRow α) =>
        ∃ lv, Agrees m db F.ctx x (S ++ [lv]) ∧ o = evalItems db (S ++ [lv]) [lv] (items ++ extra) ∧ Closed F.ctx x
      have rp : Forall2 P rs projected := by
        simpa [projected] using (Forall2.join rel closed).map (f := id)
          (g := fun lv => evalItems db (S ++ [lv]) [lv] (items ++ extra)) (R' := P)
          (fun x lv h => ⟨lv, h.1, rfl, h.2⟩)
      have hP_out : ∀ x o, P x o → outG fs x = outS (o.take fs.length) := by
        rintro x o ⟨lv, hag, rfl, _⟩
        rw [evalItems_append, List.take_append_of_le_length (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _)]
        exact returnItems_ok F.ctx fs items hi x _ _ hag
      have sorted := rp.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1,k.2.2))
          (kd.map fun k => cellOf (k.1 x)) (kd.map fun k => cellOf (k.1 y)) == .lt)
        (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1,k.2.2))
          (ord.map fun k => x[k.1]?.bind (·.2)) (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
        (fun a b c e h1 h2 => by
          obtain ⟨lv1, hag1, rfl, _⟩ := h1
          obtain ⟨lv2, hag2, rfl, _⟩ := h2
          have hv1 := vals a (S ++ [lv1]) [lv1] (evalItems db (S ++ [lv1]) [lv1] items) hag1
            (by rw [evalItems_length, hlen_items])
            (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _)]; exact returnItems_ok F.ctx fs items hi a _ _ hag1)
          have hv2 := vals c (S ++ [lv2]) [lv2] (evalItems db (S ++ [lv2]) [lv2] items) hag2
            (by rw [evalItems_length, hlen_items])
            (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _)]; exact returnItems_ok F.ctx fs items hi c _ _ hag2)
          dsimp only
          simp only [evalItems_append, dirs, hv1, hv2])
      have final := Forall2.windowed off lim sorted
      let q := Sql.Select.mk false (items ++ extra) F.froms F.conds none ord off lim
      have rr : Forall2 P (stageRows none kd off lim rs) (evalSelect db S q) := by
        simpa only [q, evalSelect, projected, fragRows, orderRows, sortKeys, stageRows,
          Bool.false_eq_true, if_false, List.map_map, Function.comp_def] using final
      refine ⟨stageRows none kd off lim rs, by simp [he r, hrs, hkd], ?_, ?_⟩
      · have hrel := rr.map (f := id) (g := fun o => [lookupCell o])
            (R' := fun x lv => Agrees m db (stageCtx S.length fs) x (S ++ [lv]))
            (fun x o hx => by
              have h1 := hP_out x o hx
              have hsplit : o = o.take fs.length ++ o.drop fs.length := (List.take_append_drop fs.length o).symm
              rw [hsplit]; exact stage_agrees_append S [] fs x (o.take fs.length) (o.drop fs.length) h1)
        simpa [stageFrag, fragRows, evalFroms, evalItem, holdsAll, q, fs,
          List.filter_eq_self.mpr] using hrel
      · have rcl : ∀ x ∈ stageRows none kd off lim rs, Closed F.ctx x := by
          simpa using (Forall2.split (rr.map (f := id) (g := id) (R' := fun x _ => True ∧ Closed F.ctx x)
            (fun _ _ ⟨_, _, _, hc⟩ => ⟨trivial, hc⟩))).2
        intro x hx b hb
        apply rcl x hx b
        apply lookupBy_none
        intro hm
        apply lookupBy_some_of_mem (l := stageCtx S.length fs) (x := b) _ hb
        simpa [stageCtx, fs, Function.comp_def] using hm
    | some ks =>
      simp only [Option.all_some, beq_iff_eq] at hd
      subst ks
      cases hord0 : keys.mapM (ordinal (F.ctx.map Prod.fst)) with
      | ok ord =>
        rw [hord0] at h
        simp only [pure_ok] at h
        subst R
        obtain ⟨kd, hkd, dirs, vals⟩ := ordinal_ok (α := α) fs keys ord hord0
        let projected := (fragRows db S [] F).map fun lv => evalItems db (S ++ [lv]) [lv] items
        let P := fun (x : BRow α) (o : OutRow α) => outG fs x = outS o ∧ Closed F.ctx x
        have rp : Forall2 P rs projected := by
          simpa [projected] using (Forall2.join rel closed).map (f := id)
            (g := fun lv => evalItems db (S ++ [lv]) [lv] items) (R' := P)
            (fun x lv h => ⟨returnItems_ok F.ctx fs items hi x _ _ h.1, h.2⟩)
        have rd : Forall2 P (uniqueBy (fun x => fs.map x) rs) (uniqueBy id projected) :=
          rp.uniqueBy fun a b c e h1 h2 => by
            rw [← outG_eq, h1.1, h2.1]; exact ⟨outS_inj _ _, congrArg _⟩
        have sorted := rd.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1,k.2.2))
            (kd.map fun k => cellOf (k.1 x)) (kd.map fun k => cellOf (k.1 y)) == .lt)
          (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1,k.2.2))
            (ord.map fun k => x[k.1]?.bind (·.2)) (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
          (fun a b c e h1 h2 => by simp only [dirs, vals a b h1.1, vals c e h2.1])
        have final := Forall2.windowed off lim sorted
        let q := Sql.Select.mk true items F.froms F.conds none ord off lim
        have rr : Forall2 P (stageRows (some fs) kd off lim rs) (evalSelect db S q) := by
          simpa only [q, evalSelect, projected, fragRows, orderRows, sortKeys, stageRows,
            if_true, List.map_map, Function.comp_def] using final
        obtain ⟨rag, rcl⟩ := Forall2.split rr
        refine ⟨stageRows (some fs) kd off lim rs, by simp [he r, hrs, hkd, fs], ?_, ?_⟩
        · have hrel := rag.map (f := id) (g := fun o => [lookupCell o])
              (R' := fun x lv => Agrees m db (stageCtx S.length fs) x (S ++ [lv]))
              (fun x o hx => stage_agrees S [] fs x o hx)
          simpa [stageFrag, fragRows, evalFroms, evalItem, holdsAll, q, fs,
            List.filter_eq_self.mpr] using hrel
        · intro x hx b hb
          apply rcl x hx b
          apply lookupBy_none
          intro hm
          apply lookupBy_some_of_mem (l := stageCtx S.length fs) (x := b) _ hb
          simpa [stageCtx, fs, Function.comp_def] using hm
      | error _ =>
        rw [hord0] at h
        simp only [bind_ok, pure_ok] at h
        obtain ⟨⟨extra, ord⟩, hord, rfl⟩ := h
        obtain ⟨kd, hkd, dirs, vals⟩ := lowerSortKeysLoop_ok (α := α) hv (stageCtx S.length fs) fs fs.length keys extra ord (Nat.le_refl _) hord
        let projected := (fragRows db S [] F).map fun lv => evalItems db (S ++ [lv]) [lv] items
        let P0 := fun (x : BRow α) (o : OutRow α) => outG fs x = outS o ∧ Closed F.ctx x
        have rp : Forall2 P0 rs projected := by
          simpa [projected] using (Forall2.join rel closed).map (f := id)
            (g := fun lv => evalItems db (S ++ [lv]) [lv] items) (R' := P0)
            (fun x lv h => ⟨returnItems_ok F.ctx fs items hi x _ _ h.1, h.2⟩)
        have rd : Forall2 P0 (uniqueBy (fun x => fs.map x) rs) (uniqueBy id projected) :=
          rp.uniqueBy fun a b c e h1 h2 => by
            rw [← outG_eq, h1.1, h2.1]; exact ⟨outS_inj _ _, congrArg _⟩
        let qDist := Sql.Select.mk true items F.froms F.conds none [] 0 none
        have hqDist : evalSelect db S qDist = uniqueBy id projected := by
          simp [qDist, evalSelect, projected, fragRows, orderRows_nil, window, Function.comp_def]
        let baseItems := fs.map fun f => (Sql.Expr.col S.length 0 f, f)
        let P := fun (x : BRow α) (o : OutRow α) =>
          ∃ row0, outG fs x = outS row0 ∧ o = evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra) ∧ Closed F.ctx x
        have rp2 : Forall2 P (uniqueBy (fun x => fs.map x) rs)
            ((evalSelect db S qDist).map fun row0 => evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra)) := by
          rw [hqDist]
          simpa using rd.map (f := id) (g := fun row0 => evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra))
            (R' := P) (fun x row0 hx => ⟨row0, hx.1, rfl, hx.2⟩)
        have hlen_base : baseItems.length = fs.length := by simp [baseItems]
        have hbase_out : ∀ x row0, outG fs x = outS row0 →
            outG fs x = outS (evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] baseItems) := by
          intro x row0 hxo
          have hlen0 : fs.length = row0.length := by
            have := congrArg List.length hxo; simpa [outG, outS] using this
          exact outS_wrap db S fs x row0 (by rw [List.take_of_length_le (Nat.le_of_eq hlen0.symm)]; exact hxo)
        have sorted := rp2.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1,k.2.2))
            (kd.map fun k => cellOf (k.1 x)) (kd.map fun k => cellOf (k.1 y)) == .lt)
          (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1,k.2.2))
            (ord.map fun k => x[k.1]?.bind (·.2)) (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
          (fun a b c e h1 h2 => by
            obtain ⟨r1, hr1, rfl, _⟩ := h1
            obtain ⟨r2, hr2, rfl, _⟩ := h2
            have hag1 := stage_agrees (m := m) (db := db) S [] fs a r1 hr1
            have hag2 := stage_agrees (m := m) (db := db) S [] fs c r2 hr2
            have hv1 := vals a (S ++ [[lookupCell r1]]) [[lookupCell r1]]
              (evalItems db (S ++ [[lookupCell r1]]) [[lookupCell r1]] baseItems) (by simpa using hag1)
              (by rw [evalItems_length, hlen_base])
              (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_base]; exact Nat.le_refl _)]; exact hbase_out a r1 hr1)
            have hv2 := vals c (S ++ [[lookupCell r2]]) [[lookupCell r2]]
              (evalItems db (S ++ [[lookupCell r2]]) [[lookupCell r2]] baseItems) (by simpa using hag2)
              (by rw [evalItems_length, hlen_base])
              (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_base]; exact Nat.le_refl _)]; exact hbase_out c r2 hr2)
            dsimp only
            simp only [evalItems_append, dirs, hv1, hv2])
        have final := Forall2.windowed off lim sorted
        let q := Sql.Select.mk false (baseItems ++ extra) [.item (.derived qDist)] [] none ord off lim
        have rr : Forall2 P (stageRows (some fs) kd off lim rs) (evalSelect db S q) := by
          simpa [q, evalSelect, evalFroms, evalItem, holdsAll, orderRows, sortKeys, stageRows,
            List.filter_eq_self.mpr, Function.comp_def] using final
        refine ⟨stageRows (some fs) kd off lim rs, by simp [he r, hrs, hkd, fs], ?_, ?_⟩
        · have hrel := rr.map (f := id) (g := fun o => [lookupCell o])
              (R' := fun x lv => Agrees m db (stageCtx S.length fs) x (S ++ [lv]))
              (fun x o hx => by
                obtain ⟨r0, hr0, rfl, _⟩ := hx
                rw [evalItems_append]
                exact stage_agrees_append S [] fs x _ _ (hbase_out x r0 hr0))
          simpa [fragRows, evalFroms, evalItem, holdsAll, q, qDist, baseItems, fs,
            List.filter_eq_self.mpr, Function.comp_def] using hrel
        · have rcl : ∀ x ∈ stageRows (some fs) kd off lim rs, Closed F.ctx x := by
            simpa using (Forall2.split (rr.map (f := id) (g := id) (R' := fun x _ => True ∧ Closed F.ctx x)
              (fun _ _ ⟨_, _, _, hc⟩ => ⟨trivial, hc⟩))).2
          intro x hx b hb
          apply rcl x hx b
          apply lookupBy_none
          intro hm
          apply lookupBy_some_of_mem (l := stageCtx S.length fs) (x := b) _ hb
          simpa [stageCtx, fs, Function.comp_def] using hm
  | error _ =>
    rw [hret] at h
    simp only [bind_ok, ensure_ok] at h
    obtain ⟨staged, hstaged, _, hnd_names, h⟩ := h
    have hnd_names' : ((staged.flatMap Prod.fst).map Prod.snd).Nodup := of_decide_eq_true hnd_names
    let items := staged.flatMap Prod.fst
    let names := items.map Prod.snd
    let outCtx : Ctx := (fs.zip (staged.map Prod.snd)).map fun p => (p.1, p.2 S.length 0)
    have hlen_st : fs.length = staged.length := by
      have : ∀ (l : List String) (st : List (List (Sql.Expr × String) × (Nat → Nat → Slot))),
          l.mapM (stageSlot F.ctx) = .ok st → l.length = st.length := by
        intro l; induction l with
        | nil => intro st h; simp [pure_ok] at h; subst h; rfl
        | cons a as ih =>
          intro st h; simp only [List.mapM_cons, bind_ok, pure_ok] at h
          obtain ⟨_, _, _, h2, rfl⟩ := h; simp [ih _ h2]
      exact this fs staged hstaged
    have hcl_out : ∀ x : BRow α, Closed F.ctx x → Closed outCtx x := by
      intro x hcx b hb
      apply hcx b
      apply lookupBy_none
      intro hm
      apply lookupBy_some_of_mem (l := outCtx) (x := b) _ hb
      have hfst : outCtx.map Prod.fst = fs := by
        have : ∀ (l : List String) (st : List (List (Sql.Expr × String) × (Nat → Nat → Slot))),
            l.length = st.length → ((l.zip (st.map Prod.snd)).map fun p => (p.1, p.2 S.length 0)).map Prod.fst = l := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons a as ih =>
            intro st hl; cases st with
            | nil => simp at hl
            | cons s ss => simp [ih ss (by simpa using hl)]
        exact this fs staged hlen_st
      rw [hfst]; exact hm
    cases d with
    | none =>
      simp only [bind_ok, ensure_ok, pure_ok] at h
      obtain ⟨⟨extra, ord⟩, hord, _, _, rfl⟩ := h
      obtain ⟨kd, hkd, dirs, vals⟩ := lowerSortKeysLoop_ok (α := α) hv F.ctx [] items.length keys extra ord (Nat.zero_le _) hord
      let projected := (fragRows db S [] F).map fun lv => evalItems db (S ++ [lv]) [lv] (items ++ extra)
      let P := fun (x : BRow α) (o : OutRow α) =>
        ∃ lv, Agrees m db F.ctx x (S ++ [lv]) ∧ o = evalItems db (S ++ [lv]) [lv] (items ++ extra) ∧ Closed F.ctx x
      have rp : Forall2 P rs projected := by
        simpa [projected] using (Forall2.join rel closed).map (f := id)
          (g := fun lv => evalItems db (S ++ [lv]) [lv] (items ++ extra)) (R' := P)
          (fun x lv h => ⟨lv, h.1, rfl, h.2⟩)
      have sorted := rp.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1,k.2.2))
          (kd.map fun k => cellOf (k.1 x)) (kd.map fun k => cellOf (k.1 y)) == .lt)
        (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1,k.2.2))
          (ord.map fun k => x[k.1]?.bind (·.2)) (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
        (fun a b c e h1 h2 => by
          obtain ⟨lv1, hag1, rfl, _⟩ := h1
          obtain ⟨lv2, hag2, rfl, _⟩ := h2
          have hv1 := vals a (S ++ [lv1]) [lv1] (evalItems db (S ++ [lv1]) [lv1] items) hag1 (evalItems_length ..) rfl
          have hv2 := vals c (S ++ [lv2]) [lv2] (evalItems db (S ++ [lv2]) [lv2] items) hag2 (evalItems_length ..) rfl
          dsimp only; simp only [evalItems_append, dirs, hv1, hv2])
      have final := Forall2.windowed off lim sorted
      let q := Sql.Select.mk false (items ++ extra) F.froms F.conds none ord off lim
      have rr : Forall2 P (stageRows none kd off lim rs) (evalSelect db S q) := by
        simpa only [q, evalSelect, projected, fragRows, orderRows, sortKeys, stageRows,
          Bool.false_eq_true, if_false, List.map_map, Function.comp_def] using final
      refine ⟨stageRows none kd off lim rs, by simp [he r, hrs, hkd], ?_, ?_⟩
      · have hrel := rr.map (f := id) (g := fun o => [lookupCell o])
            (R' := fun x lv => Agrees m db outCtx x (S ++ [lv]))
            (fun x o hx => by
              obtain ⟨lv1, hag1, rfl, _⟩ := hx
              rw [evalItems_append]
              exact stageSlots_agrees F.ctx S lv1 fs staged hstaged hnd_names' x hag1 _)
        simpa [fragRows, evalFroms, evalItem, holdsAll, q, items, outCtx, fs,
          List.filter_eq_self.mpr, Function.comp_def] using hrel
      · have rcl : ∀ x ∈ stageRows none kd off lim rs, Closed F.ctx x := by
          simpa using (Forall2.split (rr.map (f := id) (g := id) (R' := fun x _ => True ∧ Closed F.ctx x)
            (fun _ _ ⟨_, _, _, hc⟩ => ⟨trivial, hc⟩))).2
        exact fun x hx => hcl_out x (rcl x hx)
    | some ks =>
      simp only [Option.all_some, beq_iff_eq] at hd
      subst ks
      let projected := (fragRows db S [] F).map fun lv => evalItems db (S ++ [lv]) [lv] items
      let P0 := fun (x : BRow α) (o : OutRow α) =>
        ∃ lv, Agrees m db F.ctx x (S ++ [lv]) ∧ o = evalItems db (S ++ [lv]) [lv] items ∧ Closed F.ctx x
      have rp : Forall2 P0 rs projected := by
        simpa [projected] using (Forall2.join rel closed).map (f := id)
          (g := fun lv => evalItems db (S ++ [lv]) [lv] items) (R' := P0)
          (fun x lv h => ⟨lv, h.1, rfl, h.2⟩)
      have rd : Forall2 P0 (uniqueBy (fun x => fs.map x) rs) (uniqueBy id projected) :=
        rp.uniqueBy fun a b c e h1 h2 => by
          obtain ⟨lv1, hag1, rfl, _⟩ := h1
          obtain ⟨lv2, hag2, rfl, _⟩ := h2
          exact (stageSlots_inj hv F.ctx S fs staged hstaged a c lv1 lv2 hag1 hag2).symm
      cases keys with
      | nil =>
        simp only [pure_ok] at h; subst R
        have final := Forall2.windowed off lim rd
        let q := Sql.Select.mk true items F.froms F.conds none [] off lim
        have rr : Forall2 P0 (stageRows (some fs) [] off lim rs) (evalSelect db S q) := by
          simpa only [q, evalSelect, projected, fragRows, orderRows_nil, sortKeys_nil, stageRows,
            if_true, List.map_map, Function.comp_def] using final
        refine ⟨stageRows (some fs) [] off lim rs, by simp [he r, hrs, denoteSortKeys, fs], ?_, ?_⟩
        · have hrel := rr.map (f := id) (g := fun o => [lookupCell o])
              (R' := fun x lv => Agrees m db outCtx x (S ++ [lv]))
              (fun x o hx => by
                obtain ⟨lv1, hag1, rfl, _⟩ := hx
                have := stageSlots_agrees F.ctx S lv1 fs staged hstaged hnd_names' x hag1 []
                simpa using this)
          simpa [fragRows, evalFroms, evalItem, holdsAll, q, items, outCtx, fs,
            List.filter_eq_self.mpr, Function.comp_def] using hrel
        · have rcl : ∀ x ∈ stageRows (some fs) [] off lim rs, Closed F.ctx x := by
            simpa using (Forall2.split (rr.map (f := id) (g := id) (R' := fun x _ => True ∧ Closed F.ctx x)
              (fun _ _ ⟨_, _, _, hc⟩ => ⟨trivial, hc⟩))).2
          exact fun x hx => hcl_out x (rcl x hx)
      | cons k0 ks0 =>
        simp only [bind_ok, ensure_ok, pure_ok] at h
        obtain ⟨⟨extra, ord⟩, hord, _, _, rfl⟩ := h
        obtain ⟨kd, hkd, dirs, vals⟩ := lowerSortKeysLoop_ok (α := α) hv outCtx [] items.length (k0 :: ks0) extra ord (Nat.zero_le _) hord
        let qDist := Sql.Select.mk true items F.froms F.conds none [] 0 none
        have hqDist : evalSelect db S qDist = uniqueBy id projected := by
          simp [qDist, evalSelect, projected, fragRows, orderRows_nil, window, Function.comp_def]
        let baseItems := names.map fun n => (Sql.Expr.col S.length 0 n, n)
        have hbase_eq : ∀ x lv1, Agrees m db F.ctx x (S ++ [lv1]) →
            let row0 := evalItems db (S ++ [lv1]) [lv1] items
            evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] baseItems = row0 := fun x lv1 _ =>
          evalItems_base_eq db S items hnd_names' _ (evalItems_fst_eq ..)
        let P := fun (x : BRow α) (o : OutRow α) =>
          ∃ lv1, Agrees m db F.ctx x (S ++ [lv1]) ∧
            let row0 := evalItems db (S ++ [lv1]) [lv1] items
            o = evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra) ∧ Closed F.ctx x
        have rp2 : Forall2 P (uniqueBy (fun x => fs.map x) rs)
            ((evalSelect db S qDist).map fun row0 => evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra)) := by
          rw [hqDist]
          simpa using rd.map (f := id) (g := fun row0 => evalItems db (S ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra))
            (R' := P) (fun x row0 ⟨lv1, hag1, hr0, hc1⟩ => ⟨lv1, hag1, by subst hr0; rfl, hc1⟩)
        have sorted := rp2.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1,k.2.2))
            (kd.map fun k => cellOf (k.1 x)) (kd.map fun k => cellOf (k.1 y)) == .lt)
          (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1,k.2.2))
            (ord.map fun k => x[k.1]?.bind (·.2)) (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
          (fun a b c e h1 h2 => by
            obtain ⟨lv1, hag1, rfl, _⟩ := h1
            obtain ⟨lv2, hag2, rfl, _⟩ := h2
            have hag1' : Agrees m db outCtx a (S ++ [[lookupCell (evalItems db (S ++ [lv1]) [lv1] items)]]) := by
              simpa using stageSlots_agrees F.ctx S lv1 fs staged hstaged hnd_names' a hag1 []
            have hag2' : Agrees m db outCtx c (S ++ [[lookupCell (evalItems db (S ++ [lv2]) [lv2] items)]]) := by
              simpa using stageSlots_agrees F.ctx S lv2 fs staged hstaged hnd_names' c hag2 []
            have hv1 := vals a (S ++ [[lookupCell (evalItems db (S ++ [lv1]) [lv1] items)]])
              [[lookupCell (evalItems db (S ++ [lv1]) [lv1] items)]]
              (evalItems db (S ++ [[lookupCell (evalItems db (S ++ [lv1]) [lv1] items)]])
                [[lookupCell (evalItems db (S ++ [lv1]) [lv1] items)]] baseItems)
              hag1' (by simp [evalItems_length, baseItems, names]) rfl
            have hv2 := vals c (S ++ [[lookupCell (evalItems db (S ++ [lv2]) [lv2] items)]])
              [[lookupCell (evalItems db (S ++ [lv2]) [lv2] items)]]
              (evalItems db (S ++ [[lookupCell (evalItems db (S ++ [lv2]) [lv2] items)]])
                [[lookupCell (evalItems db (S ++ [lv2]) [lv2] items)]] baseItems)
              hag2' (by simp [evalItems_length, baseItems, names]) rfl
            dsimp only; simp only [evalItems_append, dirs, hv1, hv2])
        have final := Forall2.windowed off lim sorted
        let q := Sql.Select.mk false (baseItems ++ extra) [.item (.derived qDist)] [] none ord off lim
        have rr : Forall2 P (stageRows (some fs) kd off lim rs) (evalSelect db S q) := by
          simpa [q, evalSelect, evalFroms, evalItem, holdsAll, orderRows, sortKeys, stageRows,
            List.filter_eq_self.mpr, Function.comp_def] using final
        refine ⟨stageRows (some fs) kd off lim rs, by simp [he r, hrs, hkd, fs], ?_, ?_⟩
        · have hrel := rr.map (f := id) (g := fun o => [lookupCell o])
              (R' := fun x lv => Agrees m db outCtx x (S ++ [lv]))
              (fun x o hx => by
                obtain ⟨lv1, hag1, rfl, _⟩ := hx
                rw [evalItems_append, hbase_eq x lv1 hag1]
                exact stageSlots_agrees F.ctx S lv1 fs staged hstaged hnd_names' x hag1 _)
          simpa [fragRows, evalFroms, evalItem, holdsAll, q, qDist, baseItems, items, names, outCtx, fs,
            List.filter_eq_self.mpr, Function.comp_def] using hrel
        · have rcl : ∀ x ∈ stageRows (some fs) kd off lim rs, Closed F.ctx x := by
            simpa using (Forall2.split (rr.map (f := id) (g := id) (R' := fun x _ => True ∧ Closed F.ctx x)
              (fun _ _ ⟨_, _, _, hc⟩ => ⟨trivial, hc⟩))).2
          exact fun x hx => hcl_out x (rcl x hx)

end CypherLean
