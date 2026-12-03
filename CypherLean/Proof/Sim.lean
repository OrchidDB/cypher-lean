import CypherLean.Proof.Expr

/-!
# The simulation relation

`Sim m db lvl base octx n F`: for every graph row `r` and SQL stack whose
current level starts with `lv0` and agrees with `r` on the outer context,
Graph IR node `n` evaluates to rows that correspond, one for one and in order,
to the rows of fragment `F`.
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

/-- A row binds nothing outside its context: names the lowering does not
track read NULL. (Relationship histories are read from the row, so a stray
binding would otherwise be invisible to the SQL side.) -/
def Closed (ctx : Ctx) (g : BRow α) : Prop := ∀ b, ctxSlot ctx b = none → g b = .null

def Sim (m : Mapping) (db : Tables α) (lvl base : Nat) (octx : Ctx) (n : Node) (F : Frag) : Prop :=
  ∀ (S : Stack α) (lv0 : Level α) (r : BRow α), S.length = lvl → lv0.length = base →
    Agrees m db octx r (S ++ [lv0]) → Closed octx r →
    ∃ rs, eval (graphOf m db) n r = some rs ∧
      Forall2 (fun g lv => Agrees m db F.ctx g (S ++ [lv])) rs (fragRows db S lv0 F) ∧
      ∀ g ∈ rs, Closed F.ctx g

/-! ## Lists in correspondence -/

theorem Forall2.append {R : β → γ → Prop} : ∀ {a b c d}, Forall2 R a b → Forall2 R c d → Forall2 R (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (Forall2.append h2 h)

theorem Forall2.flatMap {R : β → γ → Prop} {R' : δ → ε → Prop} {f : β → List δ} {g : γ → List ε}
    (hfg : ∀ x y, R x y → Forall2 R' (f x) (g y)) : ∀ {xs ys}, Forall2 R xs ys → Forall2 R' (xs.flatMap f) (ys.flatMap g)
  | _, _, .nil => .nil
  | _, _, .cons h hs => by simp only [List.flatMap_cons]; exact Forall2.append (hfg _ _ h) (Forall2.flatMap hfg hs)

theorem Forall2.of_map {R : β → γ → Prop} {f : δ → β} {g : δ → γ} :
    ∀ {l : List δ}, (∀ x ∈ l, R (f x) (g x)) → Forall2 R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h => .cons (h x (by simp)) (Forall2.of_map fun y hy => h y (by simp [hy]))

theorem Forall2.flatMap_same {R : β → γ → Prop} {f : δ → List β} {g : δ → List γ} :
    ∀ {l : List δ}, (∀ x ∈ l, Forall2 R (f x) (g x)) → Forall2 R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact Forall2.append (h x (by simp)) (Forall2.flatMap_same fun y hy => h y (by simp [hy]))

theorem Forall2.map {R : β → γ → Prop} {R' : δ → ε → Prop} {f : β → δ} {g : γ → ε}
    (hfg : ∀ x y, R x y → R' (f x) (g y)) : ∀ {xs ys}, Forall2 R xs ys → Forall2 R' (xs.map f) (ys.map g)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hfg _ _ h) (Forall2.map hfg hs)

theorem Forall2.filter {R : β → γ → Prop} {p : β → Bool} {q : γ → Bool}
    (hpq : ∀ x y, R x y → p x = q y) {xs ys} (h : Forall2 R xs ys) : Forall2 R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.filter_cons, hpq _ _ hr]
    split
    · exact .cons hr ih
    · exact ih

theorem Forall2.imp_mem {R R' : β → γ → Prop} {xs ys} (h : Forall2 R xs ys)
    (hi : ∀ x y, y ∈ ys → R x y → R' x y) : Forall2 R' xs ys := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (hi _ _ (by simp) hr) (ih fun x y hy => hi x y (by simp [hy]))

theorem Forall2.imp {R R' : β → γ → Prop} (h : ∀ x y, R x y → R' x y) : ∀ {xs ys}, Forall2 R xs ys → Forall2 R' xs ys
  | _, _, .nil => .nil
  | _, _, .cons a b => .cons (h _ _ a) (Forall2.imp h b)

theorem Forall2.isEmpty {R : β → γ → Prop} {xs ys} (h : Forall2 R xs ys) : xs.isEmpty = ys.isEmpty := by
  cases h <;> rfl

/-- Evaluating a per-row computation that succeeds on every row. -/
theorem Forall2.mapM_flatten {R : β → γ → Prop} {R' : δ → ε → Prop} {f : β → Option (List δ)} {g : γ → List ε}
    (hfg : ∀ x y, R x y → ∃ zs, f x = some zs ∧ Forall2 R' zs (g y)) :
    ∀ {xs ys}, Forall2 R xs ys → ∃ parts, xs.mapM f = some parts ∧ Forall2 R' parts.flatten (ys.flatMap g)
  | _, _, .nil => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs => by
    obtain ⟨zs, hz, hzr⟩ := hfg _ _ h
    obtain ⟨parts, hp, hpr⟩ := Forall2.mapM_flatten hfg hs
    refine ⟨zs :: parts, by simp [List.mapM_cons, hz, hp], ?_⟩
    simp only [List.flatten_cons, List.flatMap_cons]
    exact Forall2.append hzr hpr

/-! ## Contexts -/

theorem ctxSlot_cons (b x : String) (s : Slot) (ctx : Ctx) :
    ctxSlot ((b, s) :: ctx) x = if x = b then some s else ctxSlot ctx x := by
  by_cases h : x = b
  · subst h; simp [ctxSlot]
  · have : (b == x) = false := by simp; exact Ne.symm h
    simp [ctxSlot, List.find?_cons, this, h]

theorem ctxSlot_filter (ctx : Ctx) (p : String → Bool) (x : String) :
    ctxSlot (ctx.filter fun q => p q.1) x = if p x then ctxSlot ctx x else none := by
  induction ctx with
  | nil => simp [ctxSlot]
  | cons q rest ih =>
    obtain ⟨b, s⟩ := q
    by_cases hb : x = b
    · subst hb
      by_cases hp : p x
      · simp [List.filter_cons, hp, ctxSlot_cons]
      · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, ih]
    · by_cases hp : p b <;> by_cases hpx : p x <;> simp_all [List.filter_cons, ctxSlot_cons]

theorem ctxSlot_append (l₁ l₂ : Ctx) (x : String) : ctxSlot (l₁ ++ l₂) x = (ctxSlot l₁ x).or (ctxSlot l₂ x) := by
  induction l₁ with
  | nil => simp [ctxSlot]
  | cons q rest ih =>
    obtain ⟨b, s⟩ := q
    simp only [List.cons_append, ctxSlot_cons, ih]
    split <;> simp

theorem Forall2.split {R : β → γ → Prop} {P : β → Prop} :
    ∀ {xs ys}, Forall2 (fun x y => R x y ∧ P x) xs ys → Forall2 R xs ys ∧ ∀ x ∈ xs, P x
  | _, _, .nil => ⟨.nil, by simp⟩
  | _, _, .cons h hs => by
    obtain ⟨h1, h2⟩ := Forall2.split hs
    exact ⟨.cons h.1 h1, by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact h.2
      · exact h2 x hx⟩

theorem Forall2.join {R : β → γ → Prop} {P : β → Prop} :
    ∀ {xs ys}, Forall2 R xs ys → (∀ x ∈ xs, P x) → Forall2 (fun x y => R x y ∧ P x) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hp => .cons ⟨h, hp _ (by simp)⟩ (Forall2.join hs fun x hx => hp x (by simp [hx]))

theorem closed_empty (ctx : Ctx) : Closed ctx (emptyRow (α := α)) := fun _ _ => rfl

theorem Closed.setB {ctx : Ctx} {g : BRow α} (h : Closed ctx g) (b : String) (v : GVal α) (s : Slot) :
    Closed ((b, s) :: ctx) (setB g b v) := by
  intro x hx
  rw [ctxSlot_cons] at hx
  split at hx
  · cases hx
  · rename_i hne; simp only [CypherLean.setB, hne, if_false]; exact h x hx

theorem Closed.corr {ctx : Ctx} {g : BRow α} (h : Closed ctx g) (corr : List String) :
    Closed (corrCtx ctx corr) (restrict g corr) := by
  intro x hx
  simp only [corrCtx] at hx
  rw [ctxSlot_filter ctx (fun x => decide (x ∈ corr))] at hx
  simp only [restrict]
  split
  · rename_i hc; simp only [hc, decide_true, if_true] at hx; exact h x hx
  · rfl

theorem Closed.merge {l r : Ctx} {g g' : BRow α} {outs : List String} (hl : Closed l g) (hr : Closed r g') :
    Closed ((r.filter fun p => p.1 ∈ outs) ++ (l.filter fun p => p.1 ∉ outs)) (merge g g' outs) := by
  intro x hx
  rw [ctxSlot_append, ctxSlot_filter r (fun x => decide (x ∈ outs)),
    ctxSlot_filter l (fun x => decide (x ∉ outs))] at hx
  simp only [CypherLean.merge]
  by_cases ho : x ∈ outs
  · simp only [ho, decide_true, if_true, decide_not, Bool.not_true, Bool.false_eq_true, if_false] at hx ⊢
    cases h1 : ctxSlot r x
    · exact hr x h1
    · simp [h1] at hx
  · simp only [ho, decide_false, Bool.false_eq_true, if_false, decide_not, Bool.not_false, if_true,
      Option.none_or] at hx ⊢
    exact hl x hx

theorem Agrees.corr {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} {T : Stack α}
    (h : Agrees m db ctx g T) (corr : List String) : Agrees m db (corrCtx ctx corr) (restrict g corr) T := by
  intro b s hs
  simp only [corrCtx] at hs
  rw [ctxSlot_filter ctx (fun x => decide (x ∈ corr))] at hs
  split at hs
  · rename_i hb; simp only [decide_eq_true_eq] at hb
    simp only [restrict, hb, if_true]; exact h b s hs
  · cases hs

/-! ## Growing the current level -/

theorem exprsScoped_mem {k w d : Nat} {es : List Sql.Expr} (h : exprsScoped k w d es = true) :
    ∀ e ∈ es, e.scoped k w d = true := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [exprsAllCols_cons, Bool.and_eq_true] at h
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

theorem SlotAgrees.grow {m : Mapping} {db : Tables α} (S : Stack α) (lv ext : Level α) (w : Nat) (hw : w ≤ lv.length)
    (v : GVal α) (s : Slot) (hs : s.scoped S.length w = true) (h : SlotAgrees m db (S ++ [lv]) v s) :
    SlotAgrees m db (S ++ [lv ++ ext]) v s := by
  have ge := fun (e : Sql.Expr) (he : e.scoped S.length w S.length = true) => evalExpr_grow db S lv ext w hw e he
  cases s with
  | node l p nm pre =>
    simp only [Slot.scoped] at hs
    rcases h with ⟨hnm, row, hrow, hv, hc⟩ | ⟨hv, hc⟩
    · exact .inl ⟨hnm, row, hrow, hv, fun c hc' => by rw [lookupCol_grow S lv ext w hw l p _ hs]; exact hc c hc'⟩
    · exact .inr ⟨hv, fun c hc' => by rw [lookupCol_grow S lv ext w hw l p _ hs]; exact hc c hc'⟩
  | rel r props id =>
    simp only [Slot.scoped, Bool.and_eq_true] at hs
    have hp := exprsScoped_mem hs.1
    have hi := exprsScoped_mem hs.2
    rcases h with ⟨e, hv, hfrom, hprops, hids⟩ | ⟨hv, hprops, hids⟩
    · refine .inl ⟨e, hv, hfrom, fun q hq => ?_, ?_⟩
      · rw [ge q.2 (hp _ (List.mem_map_of_mem hq))]; exact hprops q hq
      · rw [← hids]; apply List.map_congr_left; intro x hx; exact ge x (hi x hx)
    · refine .inr ⟨hv, fun q hq => ?_, fun x hx => ?_⟩
      · rw [ge q.2 (hp _ (List.mem_map_of_mem hq))]; exact hprops q hq
      · rw [ge x (hi x hx)]; exact hids x hx
  | val e =>
    simp only [Slot.scoped] at hs
    simp only [SlotAgrees] at h ⊢; rw [ge e hs]; exact h
  | path es =>
    simp only [Slot.scoped, List.all_eq_true] at hs
    simp only [SlotAgrees] at h ⊢
    refine h.imp_mem fun x y hy hxy => ⟨hxy.1, ?_⟩
    rw [← hxy.2]; apply List.map_congr_left; intro e he
    exact ge e (exprsScoped_mem (hs y hy) e he)
  | untracked => trivial

end CypherLean
