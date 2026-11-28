import CypherLean.Proof.Agrees

/-!
# Expression lowering is correct

Whenever `lowerExpr ctx x` succeeds, `x` has a graph denotation, and on every
graph row and SQL stack that agree on `ctx`, the SQL expression evaluates to
exactly the graph value.
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

def ExprOk (m : Mapping) (db : Tables α) (ctx : Ctx) (f : Den α) (y : Sql.Expr) : Prop :=
  ∀ g T, Agrees m db ctx g T → f g = ofCell (evalExpr db T [] y)

theorem Forall2.length {R : β → γ → Prop} : ∀ {xs ys}, Forall2 R xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [Forall2.length h]

theorem Forall2.map_eq {R : β → γ → Prop} {f : β → δ} {g : γ → δ} (hr : ∀ x y, R x y → f x = g y) :
    ∀ {xs ys}, Forall2 R xs ys → xs.map f = ys.map g
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [hr _ _ h, Forall2.map_eq hr hs]

theorem lowerExpr_binding {m : Mapping} {db : Tables α} {ctx : Ctx} {b : String} {y : Sql.Expr}
    (h : lowerExpr ctx (.binding b) = .ok y) :
    ExprOk m db ctx (fun r => r b) y := by
  simp only [lowerExpr, bind_ok] at h
  obtain ⟨s, hs, h⟩ := h
  cases s with
  | val e =>
    simp only [pure_ok] at h; subst h
    intro g T hag; exact hag b _ (ctxLookup_ok hs)
  | _ => cases h

theorem lowerExpr_property {m : Mapping} {db : Tables α} {ctx : Ctx} {b name : String} {y : Sql.Expr}
    (h : lowerExpr ctx (.property b name .nullOnMissing) = .ok y) :
    ExprOk m db ctx (fun r => readProp (r b) name) y := by
  simp only [lowerExpr, bind_ok] at h
  obtain ⟨s, hs, h⟩ := h
  intro g T hag
  show readProp (g b) name = _
  have ha := hag b s (ctxLookup_ok hs)
  cases s with
  | node l p nm pre =>
    simp only [propCol, bind_ok, pure_ok] at h
    obtain ⟨c, ⟨q, hq, rfl⟩, rfl⟩ := h
    have hmem : q ∈ nm.properties := (List.mem_filter.mp (by rw [findUnique_filter hq]; simp)).1
    rcases ha with ⟨_, row, _, hv, hcols⟩ | ⟨hv, hcols⟩
    · rw [hv]
      simp only [readProp, nodeOf, evalExpr, hcols _ (mem_nodeCols_prop hmem)]
      rw [lookupProp_unique hq row]
    · rw [hv]; simp [readProp, evalExpr, hcols _ (mem_nodeCols_prop hmem), ofCell]
  | rel r props id =>
    simp only [bind_ok, pure_ok] at h
    obtain ⟨q, hq, rfl⟩ := h
    have hmem : q ∈ props := (List.mem_filter.mp (by rw [findUnique_filter hq]; simp)).1
    have hname : q.1 = name := by
      have := (List.mem_filter.mp (by rw [findUnique_filter hq]; simp : q ∈ props.filter (·.1 == name))).2
      simpa using this
    rcases ha with ⟨e, hv, _, hprops, _⟩ | ⟨hv, hprops, _⟩
    · rw [hv, hprops q hmem, hname]; rfl
    · rw [hv, hprops q hmem]; rfl
  | val e => cases h
  | path es => cases h
  | untracked => cases h

/-- `IS NULL` on a node or relationship binding tests its key or id, which
`ValidDb` guarantees non-NULL for every present element. -/
theorem lowerPresence_binding {m : Mapping} {db : Tables α} (hv : ValidDb m db) {ctx : Ctx} {b : String}
    {y : Sql.Expr} (h : lowerPresence ctx (.binding b) = .ok y) :
    ∀ g T, Agrees m db ctx g T → (g b).isNull = (evalExpr db T [] y).isNone := by
  simp only [lowerPresence, bind_ok] at h
  obtain ⟨s, hs, h⟩ := h
  intro g T hag
  have ha := hag b s (ctxLookup_ok hs)
  cases s with
  | node l p nm pre =>
    cases hk : nm.key with
    | nil => simp [hk] at h
    | cons c rest =>
      simp only [hk, pure_ok] at h; subst h
      have hc : c ∈ nm.key := by rw [hk]; simp
      rcases ha with ⟨hnm, row, hrow, hv', hcols⟩ | ⟨hv', hcols⟩
      · rw [hv', evalExpr, hcols c (mem_nodeCols_key hc)]
        have := (hv.1 nm hnm).1 row hrow c hc
        cases hrc : row c with
        | none => simp [hrc] at this
        | some v => rfl
      · rw [hv', evalExpr, hcols c (mem_nodeCols_key hc)]; rfl
  | rel r props id =>
    cases hid : id with
    | nil => simp [hid] at h
    | cons x rest =>
      simp only [hid, pure_ok] at h; subst h
      rcases ha with ⟨e, hv', hfrom, _, hids⟩ | ⟨hv', _, hnone⟩
      · rw [hv']
        have hx : evalExpr db T [] x = e.id.headD none := by rw [← hids, hid]; rfl
        rw [hx]
        simp only [GVal.isNull]
        cases r with
        | table em =>
          obtain ⟨hem, row, hrow, rfl⟩ := hfrom
          have hidne : em.id ≠ [] := by
            intro h0; rw [hid] at hids; simp [edgeOf, h0] at hids
          obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hidne
          have := (hv.2 em hem).1 row hrow c (by rw [hc]; simp)
          obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp this
          simp [edgeOf, hc, hvv]
        | computed ce =>
          obtain ⟨_, ns, hns, _, nt, hnt, _, srow, hs, trow, ht, rfl⟩ := hfrom
          have hidne : (computedEdgeOf ce ns nt srow trow).id ≠ [] := by
            intro h0; rw [h0, hid] at hids; simp at hids
          simp only [computedEdgeOf] at hidne ⊢
          cases hk : ns.key with
          | cons c cs =>
            have := (hv.1 ns hns).1 srow hs c (by rw [hk]; simp)
            obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp this
            simp [hk, hvv]
          | nil =>
            cases hk2 : nt.key with
            | nil => simp [hk, hk2] at hidne
            | cons c cs =>
              have := (hv.1 nt hnt).1 trow (mem_rankTargets ht).1 c (by rw [hk2]; simp)
              obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp this
              simp [hk, hk2, hvv]
      · rw [hv', hnone x (by rw [hid]; simp)]; rfl
  | val e =>
    simp only [pure_ok] at h; subst h
    rw [ha]; cases evalExpr db T [] e <;> rfl
  | path es => cases h
  | untracked => cases h

theorem lowerPresence_eq {ctx : Ctx} {a : GraphIR.Expr} (h : ∀ b, a ≠ .binding b) : lowerPresence ctx a = lowerExpr ctx a := by
  cases a <;> simp_all [lowerPresence]

theorem evalArms_map (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Sql.Expr × Sql.Expr), evalArms db T grp arms =
      arms.map fun q => (evalExpr db T grp q.1, evalExpr db T grp q.2)
  | [] => rfl
  | _ :: rest => by simp [evalArms, evalArms_map db T grp rest]

theorem evalValues_map (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ xs, evalValues db T grp xs = xs.map (evalExpr db T grp)
  | [] => rfl
  | _ :: xs => by simp [evalValues, evalValues_map db T grp xs]

mutual
theorem lowerExpr_ok (m : Mapping) (db : Tables α) (hv : ValidDb m db) :
    ∀ (ctx : Ctx) (x : GraphIR.Expr) (y : Sql.Expr), lowerExpr ctx x = .ok y →
      ∃ f, denote x = some f ∧ ExprOk m db ctx f y
  | ctx, .lit l, y, h => by
    simp only [lowerExpr, Except.ok.injEq] at h; subst h
    exact ⟨_, rfl, fun g T _ => rfl⟩
  | ctx, .binding b, y, h => ⟨_, rfl, lowerExpr_binding h⟩
  | ctx, .property b name pol, y, h => by
    cases pol with
    | nullOnMissing => exact ⟨_, rfl, lowerExpr_property h⟩
    | _ => simp [lowerExpr] at h
  | ctx, .call name args, y, h => by
    simp only [lowerExpr, bind_ok] at h
    obtain ⟨xs, hxs, h⟩ := h
    obtain ⟨fs, hfs, hrel⟩ := lowerAll_ok m db hv ctx args xs hxs
    have hlen := hrel.length
    simp only [denote, hfs, Option.bind_eq_bind, Option.some_bind, hlen]
    cases hk : callKind name xs.length with
    | none => simp [hk] at h
    | some kind =>
      cases kind with
      | fn fnName =>
        simp [hk, pure_ok] at h; subst h
        refine ⟨_, rfl, fun g T hag => ?_⟩
        have he := Forall2.map_eq (f := fun f => cellOf (f g)) (g := evalExpr db T [])
          (fun f e h => by change cellOf (f g) = _; rw [h g T hag, cellOf_ofCell]) hrel
        simp [evalExpr, evalValues_map, he]
      | cmp op =>
        rw [hk] at h
        match hrel with
        | .cons ha (.cons hb .nil) =>
          simp only [pure_ok, Except.ok.injEq] at h; subst h
          refine ⟨_, rfl, fun g T hag => ?_⟩
          simp only [evalExpr, ha g T hag, hb g T hag, cmpG_ofCell]
        | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => cases h
      | orderKey =>
        rw [hk] at h
        match hrel with
        | .cons ha .nil =>
          simp only [pure_ok, Except.ok.injEq] at h; subst h
          exact ⟨_, rfl, ha⟩
        | .nil | .cons _ (.cons _ _) => cases h
      | size =>
        rw [hk] at h
        match hrel with
        | .cons ha .nil =>
          simp only [pure_ok, Except.ok.injEq] at h; subst h
          refine ⟨_, rfl, fun g T hag => ?_⟩
          simp only [evalExpr, ha g T hag, cellOf_ofCell]
        | .nil | .cons _ (.cons _ _) => cases h
      | abs =>
        rw [hk] at h
        match hrel with
        | .cons ha .nil =>
          simp only [pure_ok, Except.ok.injEq] at h; subst h
          refine ⟨_, rfl, fun g T hag => ?_⟩
          simp only [evalExpr, ha g T hag, cellOf_ofCell]
        | .nil | .cons _ (.cons _ _) => cases h
      | mod =>
        rw [hk] at h
        match hrel with
        | .cons ha (.cons hb .nil) =>
          simp only [pure_ok, Except.ok.injEq] at h; subst h
          refine ⟨_, rfl, fun g T hag => ?_⟩
          simp only [evalExpr, ha g T hag, hb g T hag, cellOf_ofCell]
        | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => cases h
  | ctx, .stringPredicate op a b, y, h => by
    simp only [lowerExpr, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, x2, h2, rfl⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerExpr_ok m db hv ctx a x1 h1
    obtain ⟨f2, hf2, e2⟩ := lowerExpr_ok m db hv ctx b x2 h2
    refine ⟨_, by simp [denote, hf1, hf2]; rfl, fun g T hag => ?_⟩
    simp only [evalExpr, e1 g T hag, e2 g T hag, cellOf_ofCell]; rfl
  | ctx, .binary op a b, y, h => by
    simp only [lowerExpr, bind_ok] at h
    obtain ⟨x1, h1, x2, h2, h⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerExpr_ok m db hv ctx a x1 h1
    obtain ⟨f2, hf2, e2⟩ := lowerExpr_ok m db hv ctx b x2 h2
    simp only [denote, hf1, hf2, Option.bind_eq_bind, Option.some_bind]
    cases op <;> simp [cmpOfBinary, arithOfBinary, pure_ok] at h ⊢ <;> subst h <;>
      exact fun g T hag => by simp [evalExpr, e1 g T hag, e2 g T hag, cmpG_ofCell, cellOf_ofCell]
  | ctx, .not a, y, h => by
    simp only [lowerExpr, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, rfl⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerExpr_ok m db hv ctx a x1 h1
    refine ⟨_, by simp [denote, hf1]; rfl, fun g T hag => ?_⟩
    simp [evalExpr, e1 g T hag, cellOf_ofCell]
  | ctx, .isNull a, y, h => by
    simp only [lowerExpr, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, rfl⟩ := h
    have hp : ∃ f, denote a = some f ∧ ∀ g T, Agrees m db ctx g T → (f g).isNull = (evalExpr db T [] x1).isNone := by
      by_cases hb : ∃ b, a = .binding b
      · obtain ⟨b, rfl⟩ := hb
        exact ⟨_, rfl, lowerPresence_binding hv h1⟩
      · rw [lowerPresence_eq (fun b hb' => hb ⟨b, hb'⟩)] at h1
        obtain ⟨f, hf, e⟩ := lowerExpr_ok m db hv ctx a x1 h1
        exact ⟨f, hf, fun g T hag => by rw [e g T hag]; cases evalExpr db T [] x1 <;> rfl⟩
    obtain ⟨f, hf, e⟩ := hp
    refine ⟨_, by simp [denote, hf]; rfl, fun g T hag => ?_⟩
    simp [evalExpr, e g T hag, ofCell]
  | ctx, .isNotNull a, y, h => by
    simp only [lowerExpr, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, rfl⟩ := h
    have hp : ∃ f, denote a = some f ∧ ∀ g T, Agrees m db ctx g T → (f g).isNull = (evalExpr db T [] x1).isNone := by
      by_cases hb : ∃ b, a = .binding b
      · obtain ⟨b, rfl⟩ := hb
        exact ⟨_, rfl, lowerPresence_binding hv h1⟩
      · rw [lowerPresence_eq (fun b hb' => hb ⟨b, hb'⟩)] at h1
        obtain ⟨f, hf, e⟩ := lowerExpr_ok m db hv ctx a x1 h1
        exact ⟨f, hf, fun g T hag => by rw [e g T hag]; cases evalExpr db T [] x1 <;> rfl⟩
    obtain ⟨f, hf, e⟩ := hp
    refine ⟨_, by simp [denote, hf]; rfl, fun g T hag => ?_⟩
    simp only [evalExpr, e g T hag]
    cases evalExpr db T [] x1 <;> rfl
  | ctx, .caseWhen arms d, y, h => by
    simp only [lowerExpr, bind_ok, pure_ok] at h
    obtain ⟨xs, hxs, y2, hy2, rfl⟩ := h
    obtain ⟨fs, hfs, hrel⟩ := lowerArms_ok m db hv ctx arms xs hxs
    obtain ⟨g', hg', e'⟩ := lowerOpt_ok m db hv ctx d y2 hy2
    refine ⟨_, by simp [denote, hfs, hg']; rfl, fun g T hag => ?_⟩
    have : fs.map (fun p => (cellOf (p.1 g), cellOf (p.2 g))) = evalArms db T [] xs := by
      rw [evalArms_map]
      exact Forall2.map_eq (fun p q hpq => by simp [hpq.1 g T hag, hpq.2 g T hag, cellOf_ofCell]) hrel
    simp only [evalExpr, this, e' g T hag, cellOf_ofCell]
  | ctx, .list xs, y, h => by
    simp only [lowerExpr, bind_ok, pure_ok] at h
    obtain ⟨ys, hy, rfl⟩ := h
    obtain ⟨fs,hfs,rel⟩ := lowerAll_ok m db hv ctx xs ys hy
    refine ⟨_, by simp [denote, hfs]; rfl, fun g T hag => ?_⟩
    have he := Forall2.map_eq (f := fun f => cellOf (f g)) (g := evalExpr db T [])
      (fun f e h => by change cellOf (f g) = _; rw [h g T hag, cellOf_ofCell]) rel
    simp [evalExpr, evalValues_map, he, ofCell]

theorem lowerAll_ok (m : Mapping) (db : Tables α) (hv : ValidDb m db) :
    ∀ (ctx : Ctx) (xs : List GraphIR.Expr) (ys : List Sql.Expr), lowerAll ctx xs = .ok ys →
      ∃ fs, denoteAll xs = some fs ∧ Forall2 (fun f y => ExprOk m db ctx f y) fs ys
  | ctx, [], ys, h => by
    simp only [lowerAll, Except.ok.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | ctx, e :: es, ys, h => by
    simp only [lowerAll, bind_ok, pure_ok] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    obtain ⟨f, hf, ef⟩ := lowerExpr_ok m db hv ctx e y hy
    obtain ⟨fs, hfs, hrel⟩ := lowerAll_ok m db hv ctx es ys' hys
    exact ⟨f :: fs, by simp [denoteAll, hf, hfs], .cons ef hrel⟩

theorem lowerOpt_ok (m : Mapping) (db : Tables α) (hv : ValidDb m db) :
    ∀ (ctx : Ctx) (d : Option GraphIR.Expr) (y : Sql.Expr), lowerOpt ctx d = .ok y →
      ∃ f, denoteOpt d = some f ∧ ExprOk m db ctx f y
  | ctx, some e, y, h => by simpa [denoteOpt] using lowerExpr_ok m db hv ctx e y (by simpa [lowerOpt] using h)
  | ctx, none, y, h => by
    simp only [lowerOpt, Except.ok.injEq] at h; subst h
    exact ⟨_, rfl, fun g T _ => by simp [evalExpr, Scalar.ofLit_null, ofCell]⟩

theorem lowerArms_ok (m : Mapping) (db : Tables α) (hv : ValidDb m db) :
    ∀ (ctx : Ctx) (arms : List (GraphIR.Expr × GraphIR.Expr)) (ys : List (Sql.Expr × Sql.Expr)), lowerArms ctx arms = .ok ys →
      ∃ fs, denoteArms arms = some fs ∧
        Forall2 (fun p q => ExprOk m db ctx p.1 q.1 ∧ ExprOk m db ctx p.2 q.2) fs ys
  | ctx, [], ys, h => by
    simp only [lowerArms, Except.ok.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | ctx, (c, v) :: rest, ys, h => by
    simp only [lowerArms, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, ys', hys, rfl⟩ := h
    obtain ⟨f, hf, ef⟩ := lowerExpr_ok m db hv ctx c x hx
    obtain ⟨g, hg, eg⟩ := lowerExpr_ok m db hv ctx v y hy
    obtain ⟨fs, hfs, hrel⟩ := lowerArms_ok m db hv ctx rest ys' hys
    exact ⟨(f, g) :: fs, by simp [denoteArms, hf, hg, hfs], .cons ⟨ef, eg⟩ hrel⟩
end

end CypherLean
