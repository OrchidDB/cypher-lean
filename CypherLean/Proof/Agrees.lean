import CypherLean.Proof.Frag

/-!
# Graph rows and SQL rows that agree

`Agrees m db ctx g T`: for every binding the lowering context places, the
graph row `g` and the SQL stack `T` hold the same thing:
* a node slot reads the columns of the node's table row (or NULLs when the
  binding is NULL, e.g. an unmatched OPTIONAL MATCH);
* a relationship slot reads its properties and identity;
* a value slot evaluates to the bound value;
* a history slot lists the identities of the relationships traversed so far.
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

def ctxSlot (ctx : Ctx) (b : String) : Option Slot := (ctx.find? (·.1 == b)).map (·.2)

theorem ctxLookup_ok {ctx : Ctx} {b : String} {s : Slot} : ctxLookup ctx b = .ok s → ctxSlot ctx b = some s := by
  unfold ctxLookup ctxSlot
  split <;> simp_all

/-- `e` is a relationship that mapping `r` contributes to the graph of `m`. -/
def EdgeFrom (m : Mapping) (db : Tables α) (r : RelMapping) (e : GEdge α) : Prop :=
  match r with
  | .table em => em ∈ m.edges ∧ ∃ row ∈ db em.table, e = edgeOf em row
  | .computed ce => ce ∈ m.computed ∧ ∃ ns ∈ m.nodes, ns.label = ce.sourceLabel ∧ ∃ nt ∈ m.nodes, nt.label = ce.targetLabel ∧
      ∃ s ∈ db ns.table, ∃ t ∈ rankTargets ce s (db nt.table), e = computedEdgeOf ce ns nt s t

def SlotAgrees (m : Mapping) (db : Tables α) (T : Stack α) (v : GVal α) : Slot → Prop
  | .node l p nm pre =>
    (nm ∈ m.nodes ∧ ∃ row ∈ db nm.table, v = .node (nodeOf nm row) ∧
      ∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = row c) ∨
    (v = .null ∧ ∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = none)
  | .rel r props id =>
    (∃ e, v = .edge e ∧ EdgeFrom m db r e ∧ (∀ q ∈ props, evalExpr db T [] q.2 = lookupProp e.props q.1) ∧
      id.map (evalExpr db T []) = e.id) ∨
    (v = .null ∧ (∀ q ∈ props, evalExpr db T [] q.2 = none) ∧ ∀ x ∈ id, evalExpr db T [] x = none)
  | .val e => v = ofCell (evalExpr db T [] e)
  | .path es =>
    Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id)
      (match v with
       | .path hs => hs
       | _ => []) es
  | .untracked => True

def Agrees (m : Mapping) (db : Tables α) (ctx : Ctx) (g : BRow α) (T : Stack α) : Prop :=
  ∀ b s, ctxSlot ctx b = some s → SlotAgrees m db T (g b) s

theorem cellOf_ofCell (c : Option α) : cellOf (ofCell c) = c := by cases c <;> rfl

theorem cmpG_ofCell (op : CmpOp) (a b : Option α) : cmpG op (ofCell a) (ofCell b) = ofCell (cmpCell op a b) := by
  cases a <;> cases b <;> rfl

theorem lookupProp_unique {props : List (String × String)} {name : String} {p : String × String} {d : String}
    (h : findUnique props (·.1 == name) d = .ok p) (row : Row α) :
    lookupProp (props.map fun q => (q.1, row q.2)) name = row p.2 := by
  have hf := findUnique_filter h
  have : props.find? (·.1 == name) = some p := by rw [← List.head?_filter, hf]; rfl
  simp [lookupProp, List.find?_map, Function.comp_def, this]

theorem mem_nodeCols_prop {nm : NodeMapping} {p : String × String} (hp : p ∈ nm.properties) : p.2 ∈ nodeCols nm := by
  rw [nodeCols, mem_uniqueBy_id]; simp; right; left; exact ⟨p.1, hp⟩

theorem mem_nodeCols_key {nm : NodeMapping} {c : String} (hc : c ∈ nm.key) : c ∈ nodeCols nm := by
  rw [nodeCols, mem_uniqueBy_id]; simp; left; exact hc

theorem mem_nodeCols_subtype {nm : NodeMapping} {sub : SubtypeSpec} (h : nm.subtypes = some sub) :
    sub.column ∈ nodeCols nm := by
  rw [nodeCols, mem_uniqueBy_id]; simp [subtypeCols, h]

theorem isTrue_disjE {db : Tables α} {T : Stack α} :
    ∀ es : List Sql.Expr, isTrue (evalExpr db T [] (disjE es)) = es.any (fun e => isTrue (evalExpr db T [] e))
  | [] => by simp [disjE, evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
  | [e] => by simp [disjE]
  | e :: e2 :: rest => by
    have ih := isTrue_disjE (db := db) (T := T) (e2 :: rest)
    simp only [disjE, evalExpr, List.any_cons]
    have hor : ∀ a b : Option α, isTrue (orCell a b) = (isTrue a || isTrue b) := by
      intro a b
      simp only [orCell, isTrue, boolCell, truthOf, or3]
      cases a.bind Scalar.truth with
      | none =>
        cases b.bind Scalar.truth with
        | none => simp
        | some b2 => cases b2 <;> simp [Scalar.truth_ofBool]
      | some b1 =>
        cases b1 <;> cases b.bind Scalar.truth with
        | none => simp [Scalar.truth_ofBool]
        | some b2 => cases b2 <;> simp [Scalar.truth_ofBool]
    rw [hor, ih, List.any_cons]

theorem isTrue_conjE {db : Tables α} {T : Stack α} :
    ∀ es : List Sql.Expr, isTrue (evalExpr db T [] (conjE es)) = es.all (fun e => isTrue (evalExpr db T [] e))
  | [] => by simp [conjE, evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
  | [e] => by simp [conjE]
  | e :: e2 :: rest => by
    have ih := isTrue_conjE (db := db) (T := T) (e2 :: rest)
    simp only [conjE, evalExpr, List.all_cons]
    have hand : ∀ a b : Option α, isTrue (andCell a b) = (isTrue a && isTrue b) := by
      intro a b
      simp only [andCell, isTrue, boolCell, truthOf, and3]
      cases a.bind Scalar.truth with
      | none =>
        cases b.bind Scalar.truth with
        | none => simp
        | some b2 => cases b2 <;> simp [Scalar.truth_ofBool]
      | some b1 =>
        cases b1 <;> cases b.bind Scalar.truth with
        | none => simp [Scalar.truth_ofBool]
        | some b2 => cases b2 <;> simp [Scalar.truth_ofBool]
    rw [hand, ih, List.all_cons]

theorem isTrue_singleLabelSql {db : Tables α} {T : Stack α} {nm : NodeMapping} {l p : Nat}
    {pre : String} {row : Row α}
    (hcols : ∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = row c) (lbl : String) :
    isTrue (evalExpr db T [] (singleLabelSql nm l p pre lbl)) = (nodeOf nm row).hasLabel lbl := by
  unfold singleLabelSql GNode.hasLabel nodeOf NodeMapping.extraLabelsOf
  by_cases hlbl : lbl = nm.label
  · subst hlbl
    simp [evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
  · have h1 : (lbl == nm.label) = false := by simp [beq_iff_eq, hlbl]
    have h2 : (nm.label == lbl) = false := by simp [beq_iff_eq, Ne.symm hlbl]
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    cases hsub : nm.subtypes with
    | none => simp [evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
    | some sub =>
      have hcol : lookupCol T l p (pre ++ sub.column) = row sub.column :=
        hcols sub.column (mem_nodeCols_subtype hsub)
      rw [isTrue_disjE]
      simp only [List.any_map, List.any_filter]
      have hgo : ∀ vs : List (String × String),
          vs.any (fun x => (x.1 == lbl) && isTrue (evalExpr db T [] (.cmp .eq (.col l p (pre ++ sub.column)) (.lit (.string x.2))))) =
          (vs.filterMap fun x => if isTrue (cmpCell .eq (row sub.column) (Scalar.ofLit (.string x.2))) then some x.1 else none).contains lbl := by
        intro vs
        induction vs with
        | nil => simp
        | cons x xs ih =>
          rw [List.any_cons, List.filterMap_cons]
          have hx : evalExpr db T [] (.cmp .eq (.col l p (pre ++ sub.column)) (.lit (.string x.2))) =
              cmpCell .eq (row sub.column) (Scalar.ofLit (.string x.2)) := by
            simp [evalExpr, hcol]
          rw [hx]
          cases hc : isTrue (cmpCell .eq (row sub.column) (Scalar.ofLit (.string x.2))) with
          | false => simp [hc, ih]
          | true =>
            simp only [hc, ↓reduceIte, Bool.and_true, List.contains_cons]
            rw [ih, show (x.1 == lbl) = (lbl == x.1) by
              by_cases h : x.1 = lbl
              · subst h; simp
              · have h1 : (x.1 == lbl) = false := beq_false_of_ne h
                have h2 : (lbl == x.1) = false := beq_false_of_ne (Ne.symm h)
                rw [h1, h2]]
      exact hgo sub.values

theorem isTrue_labelExprSql {db : Tables α} {T : Stack α} {nm : NodeMapping} {l p : Nat}
    {pre : String} {row : Row α}
    (hcols : ∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = row c) :
    ∀ ls : LabelExpr,
      isTrue (evalExpr db T [] (labelExprSql nm l p pre ls)) = nodeLabelMatch ls (nodeOf nm row)
  | .any => by simp [labelExprSql, nodeLabelMatch, evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
  | .anyOf ls => by
    simp only [labelExprSql, nodeLabelMatch, isTrue_disjE, List.any_map]
    congr 1; funext lbl; exact isTrue_singleLabelSql hcols lbl
  | .allOf ls => by
    simp only [labelExprSql, nodeLabelMatch, isTrue_conjE, List.all_map]
    congr 1; funext lbl; exact isTrue_singleLabelSql hcols lbl
  | .not inner => by
    simp only [labelExprSql, nodeLabelMatch, evalExpr, evalArms, caseCell]
    rw [isTrue_labelExprSql (db := db) hcols inner]
    cases nodeLabelMatch inner (nodeOf nm row) <;>
      simp [isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]

theorem nodeLabelMatch_of_subtypes_none {nm : NodeMapping} (h : nm.subtypes = none) (row : Row α) :
    ∀ ls : LabelExpr, nodeLabelMatch ls (nodeOf nm row) = labelMatch ls nm.label
  | .any => rfl
  | .anyOf ls => by
    simp only [nodeLabelMatch, labelMatch, GNode.hasLabel, nodeOf, NodeMapping.extraLabelsOf, h,
      List.contains_nil, Bool.or_false]
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.any_cons, List.contains_cons, ih]
  | .allOf ls => by
    simp only [nodeLabelMatch, labelMatch]
    congr 1; funext l
    simp only [GNode.hasLabel, nodeOf, NodeMapping.extraLabelsOf, h, List.contains_nil, Bool.or_false]
    by_cases h1 : nm.label = l
    · subst h1; simp
    · rw [beq_false_of_ne h1, beq_false_of_ne (Ne.symm h1)]
  | .not inner => by
    simp only [nodeLabelMatch, labelMatch, nodeLabelMatch_of_subtypes_none h row inner]

theorem canMatch_of_subtypes_none {nm : NodeMapping} (hs : nm.subtypes = none) :
    ∀ e : LabelExpr, nm.canMatch e = labelMatch e nm.label
  | .any => rfl
  | .anyOf xs => by
    simp only [NodeMapping.canMatch, labelMatch, NodeMapping.allLabels, hs]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.any_cons, List.contains_cons, ih]
      simp only [List.contains_cons, List.contains_nil, Bool.or_false]
      by_cases h1 : nm.label = x
      · subst h1; simp
      · rw [beq_false_of_ne h1, beq_false_of_ne (Ne.symm h1)]
  | .allOf xs => by
    simp only [NodeMapping.canMatch, labelMatch, NodeMapping.allLabels, hs]
    congr 1; funext l
    simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  | .not e' => by simp [NodeMapping.canMatch, hs, labelMatch, canMatch_of_subtypes_none hs e']

theorem nodeLabelMatch_of_not_canMatch {nm : NodeMapping} {ls : LabelExpr}
    (h : nm.canMatch ls = false) (row : Row α) :
    nodeLabelMatch ls (nodeOf nm row) = false := by
  have hmem_all : ∀ l, (nodeOf nm row).hasLabel l = true → nm.allLabels.contains l = true := by
    intro l hl
    simp only [GNode.hasLabel, nodeOf, NodeMapping.extraLabelsOf, Bool.or_eq_true, beq_iff_eq,
      List.contains_eq_mem, decide_eq_true_eq] at hl
    simp only [NodeMapping.allLabels, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons]
    rcases hl with rfl | hsub
    · left; rfl
    · right
      cases hs : nm.subtypes with
      | none => simp [hs] at hsub
      | some sub =>
        simp only [hs, List.mem_filterMap] at hsub ⊢
        obtain ⟨⟨k, v⟩, hkv, hif⟩ := hsub
        split at hif
        · simp only [Option.some.injEq] at hif; subst hif
          exact List.mem_map.mpr ⟨(k, v), hkv, rfl⟩
        · cases hif
  cases ls with
  | any => simp [NodeMapping.canMatch] at h
  | anyOf xs =>
    simp only [NodeMapping.canMatch, List.any_eq_false] at h
    simp only [nodeLabelMatch, List.any_eq_false]
    intro l hl
    cases hlab : (nodeOf nm row).hasLabel l with
    | false => simp
    | true => exact absurd (hmem_all l hlab) (h l hl)
  | allOf xs =>
    simp only [NodeMapping.canMatch, List.all_eq_false] at h
    obtain ⟨l, hl, hnot⟩ := h
    simp only [nodeLabelMatch, List.all_eq_false]
    refine ⟨l, hl, ?_⟩
    cases hlab : (nodeOf nm row).hasLabel l with
    | false => simp
    | true => exact absurd (hmem_all l hlab) hnot
  | not inner =>
    unfold NodeMapping.canMatch at h
    cases hs : nm.subtypes with
    | some _ => simp [hs] at h
    | none =>
      simp only [hs, Bool.not_eq_false'] at h
      rw [nodeLabelMatch_of_subtypes_none hs row (.not inner), labelMatch,
        ← canMatch_of_subtypes_none hs inner, h]; rfl

theorem holdsAll_labelConds {db : Tables α} {T : Stack α} {nm : NodeMapping} {l p : Nat}
    {pre : String} {row : Row α} {ls : LabelExpr}
    (hcols : ∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = row c)
    (hcan : nm.canMatch ls = true) :
    holdsAll db T (labelConds nm l p pre ls) = nodeLabelMatch ls (nodeOf nm row) := by
  unfold labelConds
  cases hs : nm.subtypes with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte, holdsAll]
    rw [nodeLabelMatch_of_subtypes_none hs row ls, ← canMatch_of_subtypes_none hs ls, hcan]
  | some sub =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have hev := isTrue_labelExprSql (db := db) hcols ls
    rw [← hev]
    cases he : labelExprSql nm l p pre ls with
    | lit v =>
      cases v with
      | bool b =>
        cases b <;> simp [holdsAll, evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
      | _ => simp [holdsAll]
    | _ => simp [holdsAll]

end CypherLean
