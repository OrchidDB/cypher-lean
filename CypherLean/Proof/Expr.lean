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
    dsimp only at h
    by_cases hhas : (nm.properties.filter (·.1 == name)).isEmpty = true
    · rw [if_pos hhas] at h
      simp only [pure_ok] at h
      subst h
      have hnone : nm.properties.filter (·.1 == name) = [] := by simpa using hhas
      rcases ha with ⟨_, row, _, hv, _⟩ | ⟨hv, _⟩
      · have hfind : ((nodeOf nm row).props.find? (·.1 == name)) = none := by
          apply List.find?_eq_none.mpr
          intro p hp
          simp only [nodeOf, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          by_cases hqName : (q.1 == name) = true
          · have hm : q ∈ nm.properties.filter (·.1 == name) := List.mem_filter.mpr ⟨hq, hqName⟩
            rw [hnone] at hm
            simp at hm
          · simp [hqName]
        simp [hv, readProp, lookupProp, hfind, evalExpr, Scalar.ofLit_null, ofCell]
      · simp [hv, readProp, evalExpr, Scalar.ofLit_null, ofCell]
    · rw [if_neg hhas] at h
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
  | val e =>
    simp only [pure_ok] at h
    subst h
    change g b = ofCell (evalExpr db T [] e) at ha
    rw [ha]
    cases hv : evalExpr db T [] e <;>
      simp [readProp, ofCell, evalExpr, evalArms, evalValues, caseCell, isTrue, truthOf,
        Scalar.truth_ofBool, Scalar.ofLit_null, hv]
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

theorem evalArms_map (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Sql.Expr × Sql.Expr), evalArms db T grp arms =
      arms.map fun q => (evalExpr db T grp q.1, evalExpr db T grp q.2)
  | [] => rfl
  | _ :: rest => by simp [evalArms, evalArms_map db T grp rest]

theorem evalValues_map (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ xs, evalValues db T grp xs = xs.map (evalExpr db T grp)
  | [] => rfl
  | _ :: xs => by simp [evalValues, evalValues_map db T grp xs]

/-! ## Node comparisons -/

theorem key_row_unique {key : Row α → List (Option α)} : ∀ {l : List (Row α)} {a b : Row α},
    l.Pairwise (fun r s => key r ≠ key s) → a ∈ l → b ∈ l → key a = key b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, a, b, hp, ha, hb, hk => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hk (hp.1 b hb')
    · exact absurd hk.symm (hp.1 a ha')
    · exact key_row_unique hp.2 ha' hb' hk

theorem and3_some (p q : Bool) : and3 (some p) (some q) = some (p && q) := by
  cases p <;> cases q <;> rfl

theorem truthOf_ofBool (b : Bool) : truthOf (some (Scalar.ofBool b : α)) = some b := by
  simp [truthOf, Scalar.truth_ofBool]

/-- Key equality over non-NULL columns is two-valued and decides equality. -/
theorem conjE_eqExprs_some (db : Tables α) (T : Stack α) : ∀ (as bs : List Sql.Expr),
    as.length = bs.length → as ≠ [] → (∀ a ∈ as, (evalExpr db T [] a).isSome) →
    (∀ b ∈ bs, (evalExpr db T [] b).isSome) →
    evalExpr db T [] (conjE (eqExprs as bs)) =
      some (Scalar.ofBool (decide (as.map (evalExpr db T []) = bs.map (evalExpr db T []))))
  | [], _, _, h, _, _ => absurd rfl h
  | [a], [b], _, _, ha, hb => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ha a (by simp))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb b (by simp))
    simp [eqExprs, conjE, evalExpr, hx, hy, cmpCell, cmpVal]
  | a :: a' :: as, b :: b' :: bs, hl, _, ha, hb => by
    have ih := conjE_eqExprs_some db T (a' :: as) (b' :: bs) (by simpa using hl) (by simp)
      (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ha a (by simp))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb b (by simp))
    have hc : conjE (eqExprs (a :: a' :: as) (b :: b' :: bs)) =
        .and (.cmp .eq a b) (conjE (eqExprs (a' :: as) (b' :: bs))) := rfl
    rw [hc, evalExpr, ih]
    simp only [evalExpr, hx, hy, cmpCell, cmpVal, andCell, truthOf_ofBool, boolCell, and3_some, Option.map_some,
      List.map_cons, List.cons.injEq, Option.some.injEq]
    by_cases h1 : x = y <;> simp [h1]
  | [_], [], hl, _, _, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [], hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _, _, _ => by simp at hl

/-- Key equality with one side entirely NULL is NULL. -/
theorem conjE_eqExprs_none (db : Tables α) (T : Stack α) : ∀ (as bs : List Sql.Expr),
    as.length = bs.length → as ≠ [] →
    ((∀ a ∈ as, evalExpr db T [] a = none) ∨ (∀ b ∈ bs, evalExpr db T [] b = none)) →
    evalExpr db T [] (conjE (eqExprs as bs)) = none
  | [], _, _, h, _ => absurd rfl h
  | [a], [b], _, _, h => by
    rcases h with h | h
    · simp [eqExprs, conjE, evalExpr, h a (by simp), cmpCell]
    · simp only [eqExprs, conjE, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, evalExpr,
        h b (by simp)]
      cases evalExpr db T [] a <;> rfl
  | a :: a' :: as, b :: b' :: bs, hl, _, h => by
    have ih := conjE_eqExprs_none db T (a' :: as) (b' :: bs) (by simpa using hl) (by simp)
      (h.imp (fun h x hx => h x (by simp [hx])) (fun h x hx => h x (by simp [hx])))
    have hc : conjE (eqExprs (a :: a' :: as) (b :: b' :: bs)) =
        .and (.cmp .eq a b) (conjE (eqExprs (a' :: as) (b' :: bs))) := rfl
    have h0 : evalExpr db T [] (.cmp .eq a b) = none := by
      rcases h with h | h
      · simp [evalExpr, h a (by simp), cmpCell]
      · simp only [evalExpr, h b (by simp)]; cases evalExpr db T [] a <;> rfl
    rw [hc, evalExpr, ih, h0]; rfl
  | [_], [], hl, _, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _, _ => by simp at hl
  | _ :: _ :: _, [], hl, _, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _, _ => by simp at hl

theorem nodeOf_eq_iff_key {m : Mapping} {db : Tables α} (hv : ValidDb m db) {nm : NodeMapping} (hnm : nm ∈ m.nodes)
    {r₁ r₂ : Row α} (h₁ : r₁ ∈ db nm.table) (h₂ : r₂ ∈ db nm.table) :
    nodeOf nm r₁ = nodeOf nm r₂ ↔ nm.key.map r₁ = nm.key.map r₂ := by
  constructor
  · intro h; have := congrArg GNode.key h; simpa [nodeOf] using this
  · intro h; rw [key_row_unique (hv.1 nm hnm).2 h₁ h₂ h]

/-- Node key columns read from a present node slot. -/
theorem nodeKey_cols_some {m : Mapping} {db : Tables α} (hv : ValidDb m db) {T : Stack α} {l p : Nat}
    {nm : NodeMapping} {pre : String} (hnm : nm ∈ m.nodes) {row : Row α} (hrow : row ∈ db nm.table)
    (hcols : ∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = row c) :
    (nm.key.map fun c => Sql.Expr.col l p (pre ++ c)).map (evalExpr db T []) = nm.key.map row ∧
      ∀ a ∈ nm.key.map (fun c => Sql.Expr.col l p (pre ++ c)), (evalExpr db T [] a).isSome := by
  refine ⟨?_, ?_⟩
  · simp only [List.map_map]
    apply List.map_congr_left
    intro c hc; simp [evalExpr, hcols c (mem_nodeCols_key hc)]
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    simp only [evalExpr, hcols c (mem_nodeCols_key hc)]
    exact (hv.1 nm hnm).1 row hrow c hc

theorem nodeKey_cols_none {T : Stack α} {l p : Nat} {nm : NodeMapping} {pre : String}
    (hcols : ∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = none) :
    ∀ a ∈ nm.key.map (fun c => Sql.Expr.col l p (pre ++ c)), evalExpr (db := db) T [] a = none := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  simp [evalExpr, hcols c (mem_nodeCols_key hc)]

theorem or3_true_r (u : Option Bool) : or3 u (some true) = some true := by
  rcases u with _ | _ | _ <;> rfl

theorem cmpG_null_r (op : CmpOp) (v : GVal α) : cmpG op v .null = .null := by cases v <;> rfl

theorem cmpG_node (op : CmpOp) (a b : GNode α) (h : op = .eq ∨ op = .ne) :
    cmpG op (.node a) (.node b) = .scalar (Scalar.ofBool (if op = .eq then decide (a = b) else !decide (a = b))) := by
  rcases h with rfl | rfl <;> simp [cmpG]

theorem nodeCmp_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) {ctx : Ctx} {name : String}
    {args : List GraphIR.Expr} {r : Except String Sql.Expr} {y : Sql.Expr}
    (hn : nodeCmp ctx name args = some r) (h : r = .ok y) :
    ∃ f, denote (.call name args) = some f ∧ ExprOk m db ctx f y := by
  unfold nodeCmp at hn
  split at hn
  rotate_left
  · cases hn
  rename_i op x z hop
  split at hn
  rotate_left
  · cases hn
  rename_i l₁ p₁ nm₁ pre₁ l₂ p₂ nm₂ pre₂ hx hz
  simp only [Option.some.injEq] at hn
  subst hn
  have hden : denote (α := α) (.call name [.binding x, .binding z]) = some fun r => cmpG op (r x) (r z) := by
    simp [denote, denoteAll, callKind, hop]
  refine ⟨_, hden, fun g T hag => ?_⟩
  have ha := hag x _ (ctxLookup_ok hx)
  have hb := hag z _ (ctxLookup_ok hz)
  unfold nodeCmpSql at h
  by_cases hop' : op = .eq ∨ op = .ne
  rotate_left
  · simp [hop'] at h
  rw [if_pos hop'] at h
  by_cases hsame : nm₁ = nm₂
  · subst hsame
    rw [if_pos rfl] at h
    simp only [ensure, bind_ok] at h
    obtain ⟨_, hk, h⟩ := h
    have hkne : nm₁.key ≠ [] := by
      intro h0; simp [h0, ensure] at hk
    have hlen : (nm₁.key.map fun c => Sql.Expr.col l₁ p₁ (pre₁ ++ c)).length =
        (nm₁.key.map fun c => Sql.Expr.col l₂ p₂ (pre₂ ++ c)).length := by simp
    have hne : (nm₁.key.map fun c => Sql.Expr.col l₁ p₁ (pre₁ ++ c)) ≠ [] := by simpa using hkne
    simp only [pure_ok] at h; subst h
    rcases ha with ⟨hnm, r₁, hr₁, hg₁, hc₁⟩ | ⟨hg₁, hc₁⟩ <;>
      rcases hb with ⟨_, r₂, hr₂, hg₂, hc₂⟩ | ⟨hg₂, hc₂⟩
    · obtain ⟨e₁, s₁⟩ := nodeKey_cols_some hv hnm hr₁ hc₁
      obtain ⟨e₂, s₂⟩ := nodeKey_cols_some hv hnm hr₂ hc₂
      have hc := conjE_eqExprs_some db T _ _ hlen hne s₁ s₂
      rw [e₁, e₂] at hc
      have hiff := nodeOf_eq_iff_key hv hnm hr₁ hr₂
      rw [hg₁, hg₂, cmpG_node op _ _ hop']
      rcases hop' with rfl | rfl
      · simp only [if_true, hc, ofCell]
        congr 2; exact decide_eq_decide.mpr hiff
      · simp only [reduceCtorEq, if_false, evalExpr, hc, notCell, truthOf_ofBool, not3, boolCell,
          Option.map_some, ofCell]
        congr 2; rw [decide_eq_decide.mpr hiff]
    · obtain ⟨e₁, s₁⟩ := nodeKey_cols_some hv hnm hr₁ hc₁
      have hn0 := conjE_eqExprs_none db T _ _ hlen hne (.inr (nodeKey_cols_none (db := db) hc₂))
      rw [hg₂, cmpG_null_r]
      rcases hop' with rfl | rfl <;> simp [hn0, evalExpr, notCell, truthOf, boolCell, not3, ofCell]
    all_goals
      have hn0 := conjE_eqExprs_none db T _ _ hlen hne (.inl (nodeKey_cols_none (db := db) hc₁))
      rw [hg₁]
      rcases hop' with rfl | rfl <;> simp [hn0, evalExpr, notCell, truthOf, boolCell, not3, ofCell, cmpG]
  · rw [if_neg hsame] at h
    by_cases hlab : nm₁.label ≠ nm₂.label
    rotate_left
    · simp [hlab] at h
    rw [if_pos hlab] at h
    split at h
    rotate_left
    · cases h
    rename_i a ta b tb hka hkb
    simp only [pure_ok] at h; subst h
    have ha0 : a ∈ nm₁.key.map (fun c => Sql.Expr.col l₁ p₁ (pre₁ ++ c)) := by rw [hka]; simp
    have hb0 : b ∈ nm₂.key.map (fun c => Sql.Expr.col l₂ p₂ (pre₂ ++ c)) := by rw [hkb]; simp
    rcases ha with ⟨hnm₁, r₁, hr₁, hg₁, hc₁⟩ | ⟨hg₁, hc₁⟩
    · rcases hb with ⟨hnm₂, r₂, hr₂, hg₂, hc₂⟩ | ⟨hg₂, hc₂⟩
      · have sa := (nodeKey_cols_some hv hnm₁ hr₁ hc₁).2 a ha0
        have sb := (nodeKey_cols_some hv hnm₂ hr₂ hc₂).2 b hb0
        have hneq : nodeOf nm₁ r₁ ≠ nodeOf nm₂ r₂ := fun h => hlab (by simpa [nodeOf] using congrArg GNode.label h)
        rw [hg₁, hg₂, cmpG_node op _ _ hop']
        simp only [evalExpr, evalArms, caseCell, orCell, sa, sb, Option.isNone_iff_eq_none,
          truthOf_ofBool, or3, boolCell]
        obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp sa
        obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp sb
        rcases hop' with rfl | rfl <;> simp [hva, hvb, hneq, isTrue, truthOf_ofBool, or3, boolCell, Scalar.ofLit_bool, ofCell]
      · have nb := nodeKey_cols_none (db := db) hc₂ b hb0
        rw [hg₂, cmpG_null_r]
        simp [evalExpr, evalArms, caseCell, orCell, nb, truthOf_ofBool, or3_true_r, boolCell, isTrue, Scalar.ofLit_null, ofCell]
    · have na := nodeKey_cols_none (db := db) hc₁ a ha0
      rw [hg₁]
      simp [cmpG, evalExpr, evalArms, caseCell, orCell, na, truthOf_ofBool, or3, boolCell, isTrue, Scalar.ofLit_null, ofCell]

private theorem hasLabelExpr_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) {ctx : Ctx}
    {name : String} {args : List GraphIR.Expr} {r : Except String Sql.Expr} {y : Sql.Expr}
    (hl : hasLabelExpr ctx name args = some r) (h : r = .ok y) :
    ∃ f, denote (.call name args) = some f ∧ ExprOk m db ctx f y := by
  unfold hasLabelExpr at hl
  split at hl
  · rename_i b lbl
    simp only [Option.some.injEq] at hl
    subst hl
    simp only [bind_ok] at h
    obtain ⟨slot, hslot, h⟩ := h
    cases slot with
    | node l p nm pre =>
      cases hk : nm.key with
      | nil => simp [hk] at h
      | cons c cs =>
        simp only [hk, pure_ok, Except.ok.injEq] at h
        subst h
        refine ⟨fun g => match g b with | .node n => .scalar (Scalar.ofBool (n.hasLabel lbl)) | _ => .null, ?_, ?_⟩
        · have hck : callKind "cypher_has_label" 2 = none := by simp [callKind, cmpOfCall]
          simp [denote, denoteAll, hck]; funext g; cases g b <;> rfl
        · intro g T hag
          have hsa := hag b (.node l p nm pre) (ctxLookup_ok hslot)
          simp only [SlotAgrees] at hsa
          rcases hsa with ⟨hnm, row, hrow, hgb, hcols⟩ | ⟨hgb, hnull⟩
          · have hc : lookupCol T l p (pre ++ c) = row c :=
              hcols c (mem_nodeCols_key (by rw [hk]; simp))
            have hsome : (row c).isSome = true :=
              (hv.1 nm hnm).1 row hrow c (by rw [hk]; simp)
            have hnone : (row c).isNone = false := by cases hrc : row c <;> simp_all
            dsimp only
            rw [hgb]
            have hfalse : isTrue (some (Scalar.ofBool (α := α) false)) = false := by
              simp [isTrue, truthOf, Scalar.truth_ofBool]
            simp only [evalExpr, evalArms, caseCell, hc, hnone, hfalse, Bool.false_eq_true, ↓reduceIte]
            rw [isTrue_singleLabelSql hcols lbl]
            cases (nodeOf nm row).hasLabel lbl <;> simp [Scalar.ofLit_bool, ofCell]
          · have hc : lookupCol T l p (pre ++ c) = none :=
              hnull c (mem_nodeCols_key (by rw [hk]; simp))
            dsimp only
            rw [hgb]
            simp [evalExpr, evalArms, caseCell, hc, isTrue, truthOf, Scalar.truth_ofBool,
              Scalar.ofLit_null, ofCell]
    | rel _ _ _ | val _ | path _ | untracked => simp at h
  · cases hl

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
    simp only [lowerExpr] at h
    cases hl : hasLabelExpr ctx name args with
    | some r => rw [hl] at h; exact hasLabelExpr_ok hv hl h
    | none =>
    rw [hl] at h
    cases hn : nodeCmp ctx name args with
    | some r => rw [hn] at h; exact nodeCmp_ok hv hn h
    | none =>
    rw [hn] at h
    simp only [bind_ok] at h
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
