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

theorem sim_stage {m : Mapping} {db : Tables α} {lvl base : Nat} {ctx : Ctx}
    {n result : Node} {F R : Frag} {d : Option (List String)} {keys : List SortKey} {off lim}
    (ih : Sim m db lvl base ctx n F)
    (he : ∀ r, eval (graphOf m db) result r = do
      let kd ← denoteSortKeys keys
      let rs ← eval (graphOf m db) n r
      pure (stageRows d kd off lim rs))
    (h : lowerStage lvl base F d keys off lim = .ok R) : Sim m db lvl base ctx result R := by
  simp only [lowerStage, bind_ok, ensure_ok, pure_ok, beq_iff_eq] at h
  obtain ⟨_, rfl, _, _, _, hd, items, hi, ord, ho, rfl⟩ := h
  intro S lv r hS h0 ha hc
  subst lvl
  obtain rfl := List.eq_nil_of_length_eq_zero h0
  obtain ⟨rs, hrs, rel, closed⟩ := ih S [] r rfl rfl ha hc
  let fs := F.ctx.map Prod.fst
  obtain ⟨kd, hkd, dirs, vals⟩ := ordinal_ok (α := α) fs keys ord ho
  let projected := (fragRows db S [] F).map fun lv => evalItems db (S ++ [lv]) [lv] items
  let P := fun (x : BRow α) (o : OutRow α) => outG fs x = outS o ∧ Closed F.ctx x
  have rp : Forall2 P rs projected := by
    simpa [projected] using (Forall2.join rel closed).map (f := id)
      (g := fun lv => evalItems db (S ++ [lv]) [lv] items) (R' := P)
      (fun x lv h => ⟨returnItems_ok F.ctx fs items hi x _ _ h.1, h.2⟩)
  have rd : Forall2 P (match d with | some ks => uniqueBy (fun x => ks.map x) rs | none => rs)
      (if d.isSome then uniqueBy id projected else projected) := by
    cases d with
    | none => exact rp
    | some ks =>
      simp only [Option.all_some, beq_iff_eq] at hd
      subst ks
      exact rp.uniqueBy fun a b c e h1 h2 => by
        rw [← outG_eq, h1.1, h2.1]; exact ⟨outS_inj _ _, congrArg _⟩
  have sorted := rd.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1,k.2.2))
      (kd.map fun k => cellOf (k.1 x)) (kd.map fun k => cellOf (k.1 y)) == .lt)
    (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1,k.2.2))
      (ord.map fun k => x[k.1]?.bind (·.2)) (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
    (fun a b c e h1 h2 => by simp only [dirs, vals a b h1.1, vals c e h2.1])
  have final := Forall2.windowed off lim sorted
  let q := Sql.Select.mk d.isSome items F.froms F.conds none ord off lim
  have rr : Forall2 P (stageRows d kd off lim rs) (evalSelect db S q) := by
    cases d <;> simpa only [q, evalSelect, projected, fragRows, orderRows, sortKeys, stageRows,
      List.map_map, Function.comp_def] using final
  obtain ⟨rag, rcl⟩ := Forall2.split rr
  refine ⟨stageRows d kd off lim rs, by simp [he r, hrs, hkd], ?_, ?_⟩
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

end CypherLean
