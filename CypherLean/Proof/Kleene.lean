import CypherLean.Basic

/-
  Adapted from Pierre Senellart's Provenance/Util/Kleene.lean at
  https://github.com/PierreSenellart/provenance-lean/blob/e129074e768f217dda611fda43fb47741d868af1/Provenance/Util/Kleene.lean
  Copyright (c) 2025 Pierre Senellart.
  Released under the MIT license in LICENSES/provenance-lean-MIT.txt.
-/

namespace CypherLean

/-- A three-valued truth value. -/
inductive Kleene where
  /-- Definitely false. -/
  | false
  /-- Neither: a comparison with a `NULL` operand. -/
  | unknown
  /-- Definitely true. -/
  | true
  deriving DecidableEq, Repr

namespace Kleene

/-- A two-valued truth value read as a three-valued one. -/
def ofBool : Bool → Kleene
  | Bool.false => Kleene.false
  | Bool.true => Kleene.true

/-- Whether the value is definitely true. This is the reading a selection
takes: a row on which the predicate is unknown is not selected. -/
def isTrue : Kleene → Bool
  | Kleene.true => Bool.true
  | _ => Bool.false

/-- Kleene conjunction: the minimum in `false < unknown < true`. -/
def and : Kleene → Kleene → Kleene
  | Kleene.false, _ => Kleene.false
  | _, Kleene.false => Kleene.false
  | Kleene.unknown, _ => Kleene.unknown
  | _, Kleene.unknown => Kleene.unknown
  | Kleene.true, Kleene.true => Kleene.true

@[simp] private theorem and_eq_true_iff (a b : Kleene) :
    a.and b = Kleene.true ↔ a = Kleene.true ∧ b = Kleene.true := by
  cases a <;> cases b <;> simp [and]

/-- Convert the truth values used by the SQL and Graph IR evaluators. -/
def ofOption : Option Bool → Kleene
  | none => .unknown
  | some b => ofBool b

theorem isTrue_ofOption (a : Option Bool) : (ofOption a).isTrue = (a == some Bool.true) := by
  rcases a with _ | _ | _ <;> rfl

theorem ofOption_and (a b : Option Bool) : ofOption (and3 a b) = (ofOption a).and (ofOption b) := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rfl

private theorem isTrue_eq_decide (a : Kleene) : a.isTrue = decide (a = .true) := by
  cases a <;> rfl

theorem isTrue_and (a b : Kleene) : (a.and b).isTrue = (a.isTrue && b.isTrue) := by
  simp only [isTrue_eq_decide, and_eq_true_iff, Bool.decide_and]

end Kleene

end CypherLean
