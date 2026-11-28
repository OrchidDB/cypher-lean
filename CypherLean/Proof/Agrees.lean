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
  rw [nodeCols, mem_uniqueBy_id]; simp; right; exact ⟨p.1, hp⟩

theorem mem_nodeCols_key {nm : NodeMapping} {c : String} (hc : c ∈ nm.key) : c ∈ nodeCols nm := by
  rw [nodeCols, mem_uniqueBy_id]; simp; left; exact hc

end CypherLean
