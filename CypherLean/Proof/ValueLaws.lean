import CypherLean.Cypher.Value
import CypherLean.Basic

/-!
# Algebraic Laws for openCypher Values

Zero-`sorry`, zero-custom-axiom formalization of the algebraic laws of
`CypherLean.Cypher.Value`:

1. **Three-valued Kleene logic** (`and3`, `or3`, `not3`, `xor3`, `truth`, `ofTruth`):
   commutativity, associativity, idempotence, identity, annihilation, absorption,
   distributivity, De Morgan laws, double negation, XOR identities, round-trips,
   and exact agreement with `CypherLean.Basic` truth operators.
2. **Checked 64-bit integers, literals, negation, and arithmetic** (`checkInt`,
   `ofLiteral`, `neg`, `arith`, `isNull`): exact iff characterizations, bounds
   soundness, overflow characterization, null propagation, and commutativity.
3. **Structural value fragments** (`FloatFree`, `UniqueKeys`, `NullFree`, `CoreValue`,
   `ComparableFree`): precise predicates isolating where Lean's opaque `Float`
   primitives, duplicate map keys, `null`, or `DateTime` offset/zone distinctions
   affect algebraic laws.
4. **Total-preorder comparison framework** (`StrictWeakCmp`): reflexivity,
   orientation/duality, and full transitivity for `Nat`, `Int`, `String`,
   `compareStrs`, and all `Temporal` comparison/ordering functions.
5. **Global sort order (`Value.order`)**: reflexivity, duality (`lt ↔ gt`,
   `eq ↔ eq`), full transitivity on `FloatFree`, rank monotonicity, `null` as
   universal maximum, and unconditional mixed `int`/`float` duality.
6. **Three-valued equality (`Value.eq3`)**: unconditional null absorption,
   NaN inequality, exact `eqMap` characterization, symmetry on `FloatFree ∧ UniqueKeys`,
   reflexivity on `FloatFree ∧ NullFree ∧ UniqueKeys`, unconditional `int`/`float`
   symmetry, and an explicit duplicate-key counterexample.
7. **Equivalence (`Value.equiv`)**: reflexivity, symmetry, and transitivity on
   `FloatFree ∧ UniqueKeys`, unconditional `int`/`float` symmetry and
   `int`-`float`-`int` transitivity, exact consistency `eq3 x y = some (equiv x y)`
   on `FloatFree ∧ NullFree ∧ UniqueKeys`, compatibility with `Value.order`
   (including exact iff on `CoreValue`), and explicit counterexamples for duplicate
   map keys, unordered maps, and `DateTime` offsets/zones.
8. **Comparability (`Value.cmp3`, `Value.cmpOp`) and list membership (`Value.listMembership`)**:
   null absorption, NaN semantics, swap-duality, partial strict weak order laws,
   negation dualities (`ne = ¬eq`, `lt = ¬ge`, `gt = ¬le`), order compatibility,
   and full `or3`-homomorphism laws for `listMembership`.
-/

namespace CypherLean.Cypher.Value

/-! ## 1. Three-Valued Kleene Logic -/

theorem truth_ext {a b : Truth}
    (ht : a = some true ↔ b = some true)
    (hf : a = some false ↔ b = some false) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some bv =>
      cases bv
      · exact absurd (hf.mpr rfl) (by simp)
      · exact absurd (ht.mpr rfl) (by simp)
  | some av =>
    cases av
    · exact (hf.mp rfl).symm
    · exact (ht.mp rfl).symm

@[simp] theorem not3_none : not3 none = none := rfl
@[simp] theorem not3_some (b : Bool) : not3 (some b) = some (!b) := rfl

@[simp] theorem not3_not3 (a : Truth) : not3 (not3 a) = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem not3_inj {a b : Truth} (h : not3 a = not3 b) : a = b := by
  have := congrArg not3 h
  simpa using this

theorem and3_comm (a b : Truth) : and3 a b = and3 b a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem and3_assoc (a b c : Truth) : and3 (and3 a b) c = and3 a (and3 b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

@[simp] theorem and3_idem (a : Truth) : and3 a a = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem and3_true_left (a : Truth) : and3 (some true) a = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem and3_true_right (a : Truth) : and3 a (some true) = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem and3_false_left (a : Truth) : and3 (some false) a = some false := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem and3_false_right (a : Truth) : and3 a (some false) = some false := by
  rcases a with _ | (_ | _) <;> rfl

theorem and3_eq_true_iff (a b : Truth) :
    and3 a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp [and3]

theorem and3_eq_false_iff (a b : Truth) :
    and3 a b = some false ↔ a = some false ∨ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp [and3]

theorem and3_some (a b : Bool) : and3 (some a) (some b) = some (a && b) := by
  cases a <;> cases b <;> rfl

theorem or3_comm (a b : Truth) : or3 a b = or3 b a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem or3_assoc (a b c : Truth) : or3 (or3 a b) c = or3 a (or3 b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

@[simp] theorem or3_idem (a : Truth) : or3 a a = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem or3_false_left (a : Truth) : or3 (some false) a = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem or3_false_right (a : Truth) : or3 a (some false) = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem or3_true_left (a : Truth) : or3 (some true) a = some true := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem or3_true_right (a : Truth) : or3 a (some true) = some true := by
  rcases a with _ | (_ | _) <;> rfl

theorem or3_eq_true_iff (a b : Truth) :
    or3 a b = some true ↔ a = some true ∨ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp [or3]

theorem or3_eq_false_iff (a b : Truth) :
    or3 a b = some false ↔ a = some false ∧ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp [or3]

theorem or3_some (a b : Bool) : or3 (some a) (some b) = some (a || b) := by
  cases a <;> cases b <;> rfl

theorem and3_or3_absorb (a b : Truth) : and3 a (or3 a b) = a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem or3_and3_absorb (a b : Truth) : or3 a (and3 a b) = a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem and3_or3_distrib_left (a b c : Truth) :
    and3 a (or3 b c) = or3 (and3 a b) (and3 a c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

theorem or3_and3_distrib_left (a b c : Truth) :
    or3 a (and3 b c) = and3 (or3 a b) (or3 a c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

theorem not3_and3 (a b : Truth) : not3 (and3 a b) = or3 (not3 a) (not3 b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem not3_or3 (a b : Truth) : not3 (or3 a b) = and3 (not3 a) (not3 b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem xor3_comm (a b : Truth) : xor3 a b = xor3 b a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem xor3_assoc (a b c : Truth) : xor3 (xor3 a b) c = xor3 a (xor3 b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

@[simp] theorem xor3_false_left (a : Truth) : xor3 (some false) a = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem xor3_false_right (a : Truth) : xor3 a (some false) = a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem xor3_true_left (a : Truth) : xor3 (some true) a = not3 a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem xor3_true_right (a : Truth) : xor3 a (some true) = not3 a := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem xor3_none_left (a : Truth) : xor3 none a = none := by
  rcases a with _ | (_ | _) <;> rfl

@[simp] theorem xor3_none_right (a : Truth) : xor3 a none = none := by
  rcases a with _ | (_ | _) <;> rfl

theorem xor3_self_some (b : Bool) : xor3 (some b) (some b) = some false := by
  cases b <;> rfl

theorem xor3_not3_left (a b : Truth) : xor3 (not3 a) b = not3 (xor3 a b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem xor3_not3_right (a b : Truth) : xor3 a (not3 b) = not3 (xor3 a b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem xor3_eq_and3_or3 (a b : Truth) :
    xor3 a b = and3 (or3 a b) (not3 (and3 a b)) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

@[simp] theorem truth_ofTruth (t : Truth) : truth (ofTruth t) = .ok t := by
  cases t <;> rfl

theorem truth_ok_iff (v : Value) (t : Truth) : truth v = .ok t ↔ v = ofTruth t := by
  cases v <;> cases t <;> simp [truth, ofTruth]

theorem and3_eq_basic (a b : Truth) : Value.and3 a b = CypherLean.and3 a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem or3_eq_basic (a b : Truth) : Value.or3 a b = CypherLean.or3 a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem not3_eq_basic (a : Truth) : Value.not3 a = CypherLean.not3 a := by
  rcases a with _ | (_ | _) <;> rfl

theorem xor3_eq_basic (a b : Truth) : Value.xor3 a b = CypherLean.xor3 a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

/-! ## 2. `checkInt`, `ofLiteral`, `isNull`, `neg`, and Arithmetic Basics -/

theorem int64Min_lt_int64Max : int64Min < int64Max := by
  decide

theorem checkInt_ok_iff (i : Int) (v : Value) :
    checkInt i = .ok v ↔ ∃ j, v = .int j ∧ j = i ∧ int64Min ≤ i ∧ i ≤ int64Max := by
  unfold checkInt
  split
  · rename_i h
    constructor
    · intro hok
      cases hok
      exact ⟨i, rfl, rfl, h.1, h.2⟩
    · rintro ⟨j, rfl, rfl, _, _⟩
      rfl
  · rename_i h
    constructor
    · intro hok; cases hok
    · rintro ⟨_, _, _, h1, h2⟩
      exact absurd ⟨h1, h2⟩ h

theorem checkInt_ok_iff_eq (i : Int) (v : Value) :
    checkInt i = .ok v ↔ v = .int i ∧ int64Min ≤ i ∧ i ≤ int64Max := by
  rw [checkInt_ok_iff]
  constructor
  · rintro ⟨_, rfl, rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨i, rfl, rfl, h1, h2⟩

theorem checkInt_bounds {i : Int} {v : Value} (h : checkInt i = .ok v) :
    int64Min ≤ i ∧ i ≤ int64Max :=
  ((checkInt_ok_iff_eq i v).mp h).2

theorem checkInt_val {i : Int} {v : Value} (h : checkInt i = .ok v) :
    v = .int i :=
  ((checkInt_ok_iff_eq i v).mp h).1

theorem checkInt_error_iff (i : Int) (e : Err) :
    checkInt i = .error e ↔ e = "integer overflow" ∧ (i < int64Min ∨ int64Max < i) := by
  unfold checkInt
  split
  · rename_i h
    constructor
    · intro herr; cases herr
    · rintro ⟨_, hlt | hgt⟩ <;> omega
  · rename_i h
    constructor
    · intro herr
      cases herr
      refine ⟨rfl, ?_⟩
      omega
    · rintro ⟨rfl, _⟩
      rfl

theorem checkInt_zero : checkInt 0 = .ok (.int 0) := by
  rw [checkInt_ok_iff_eq]
  refine ⟨rfl, ?_, ?_⟩ <;> decide

@[simp] theorem isNull_iff (v : Value) : v.isNull = true ↔ v = .null := by
  cases v <;> simp [isNull]

@[simp] theorem ofLiteral_null : ofLiteral .null = .ok .null := rfl
@[simp] theorem ofLiteral_bool (b : Bool) : ofLiteral (.bool b) = .ok (.bool b) := rfl
@[simp] theorem ofLiteral_float (f : Float) : ofLiteral (.float f) = .ok (.float f) := rfl
@[simp] theorem ofLiteral_string (s : String) : ofLiteral (.string s) = .ok (.string s) := rfl
@[simp] theorem ofLiteral_int (i : Int) : ofLiteral (.int i) = checkInt i := rfl

theorem ofLiteral_int_ok_iff (i : Int) (v : Value) :
    ofLiteral (.int i) = .ok v ↔ v = .int i ∧ int64Min ≤ i ∧ i ≤ int64Max :=
  checkInt_ok_iff_eq i v

theorem ofLiteral_isNull_iff {l : Literal} {v : Value} (h : ofLiteral l = .ok v) :
    v.isNull = true ↔ l = .null := by
  cases l with
  | null => cases h; simp [isNull]
  | bool b => cases h; simp [isNull]
  | int i =>
    have hv := checkInt_val h
    subst hv
    simp [isNull]
  | float f => cases h; simp [isNull]
  | string s => cases h; simp [isNull]

@[simp] theorem neg_null : neg .null = .ok .null := rfl

theorem neg_int_ok_iff (i : Int) (v : Value) :
    neg (.int i) = .ok v ↔ v = .int (-i) ∧ int64Min ≤ -i ∧ -i ≤ int64Max :=
  checkInt_ok_iff_eq (-i) v

theorem neg_int_min_overflow : neg (.int int64Min) = .error "integer overflow" := by
  rw [neg, checkInt_error_iff]
  refine ⟨rfl, Or.inr ?_⟩
  decide

theorem neg_int_involutive {i : Int} (hlo : int64Min < i) (hhi : i ≤ int64Max) :
    neg (.int i) = .ok (.int (-i)) ∧ neg (.int (-i)) = .ok (.int i) := by
  have h1 : int64Min ≤ -i ∧ -i ≤ int64Max := by
    simp only [int64Min, int64Max] at hlo hhi ⊢
    omega
  have h2 : int64Min ≤ i ∧ i ≤ int64Max := ⟨Int.le_of_lt hlo, hhi⟩
  exact ⟨(neg_int_ok_iff i (.int (-i))).mpr ⟨rfl, h1⟩,
    by rw [neg_int_ok_iff, Int.neg_neg]; exact ⟨rfl, h2⟩⟩

theorem arith_null_left (op : ArithOp) (v : Value) : arith op .null v = .ok .null := by
  cases v <;> rfl

theorem arith_null_right (op : ArithOp) (v : Value) : arith op v .null = .ok .null := by
  cases v <;> rfl

theorem arith_int_div_zero (a : Int) :
    arith .div (.int a) (.int 0) = .error "division by zero" := rfl

theorem arith_int_mod_zero (a : Int) :
    arith .mod (.int a) (.int 0) = .error "division by zero" := rfl

theorem arith_int_add_comm (a b : Int) :
    arith .add (.int a) (.int b) = arith .add (.int b) (.int a) := by
  simp [arith, Int.add_comm]

theorem arith_int_mul_comm (a b : Int) :
    arith .mul (.int a) (.int b) = arith .mul (.int b) (.int a) := by
  simp [arith, Int.mul_comm]

/-! ## 3. Structural Value Predicates & List Helpers -/

private theorem list_sizeOf_lt {x : Value} {xs : List Value} (hx : x ∈ xs) :
    sizeOf x < sizeOf (Value.list xs) := by
  have h1 : sizeOf x < sizeOf xs := List.sizeOf_lt_of_mem hx
  simp only [Value.list.sizeOf_spec]
  omega

private theorem map_val_sizeOf_lt {p : String × Value} {entries : List (String × Value)}
    (hp : p ∈ entries) : sizeOf p.2 < sizeOf (Value.map entries) := by
  have h1 : sizeOf p < sizeOf entries := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp; omega
  simp only [Value.map.sizeOf_spec]
  omega

private theorem value_strong_ind {P : Value → Prop}
    (h : ∀ x, (∀ y, sizeOf y < sizeOf x → P y) → P x) (x : Value) : P x :=
  WellFounded.fix (InvImage.wf sizeOf Nat.lt_wfRel.wf) (fun x ih => h x ih) x

/-- Values containing no `.float` anywhere (including inside lists and maps).
Lean's `Float` comparisons (`==`, `<`, `isNaN`) are opaque extern primitives,
so unconditional algebraic laws apply to this fragment (while mixed `int`/`float`
and NaN laws are proved separately). -/
def FloatFree : Value → Prop
  | .float _ => False
  | .list xs => ∀ x ∈ xs, FloatFree x
  | .map entries => ∀ p ∈ entries, FloatFree p.2
  | _ => True
termination_by v => sizeOf v
decreasing_by
  · exact list_sizeOf_lt ‹_›
  · exact map_val_sizeOf_lt ‹_›

/-- Values whose maps recursively have distinct keys. Duplicate map keys break
both reflexivity of `equiv` and symmetry of `eq3`/`equiv` (proved below). -/
def UniqueKeys : Value → Prop
  | .list xs => ∀ x ∈ xs, UniqueKeys x
  | .map entries => (entries.map Prod.fst).Nodup ∧ ∀ p ∈ entries, UniqueKeys p.2
  | _ => True
termination_by v => sizeOf v
decreasing_by
  · exact list_sizeOf_lt ‹_›
  · exact map_val_sizeOf_lt ‹_›

/-- Values containing no `.null` anywhere (including inside lists and maps). -/
def NullFree : Value → Prop
  | .null => False
  | .list xs => ∀ x ∈ xs, NullFree x
  | .map entries => ∀ p ∈ entries, NullFree p.2
  | _ => True
termination_by v => sizeOf v
decreasing_by
  · exact list_sizeOf_lt ‹_›
  · exact map_val_sizeOf_lt ‹_›

/-- Core fragment where `order x y = .eq ↔ equiv x y = true` (no floats, maps,
paths, or temporal types whose equality and ordering differ). -/
def CoreValue : Value → Prop
  | .null | .bool _ | .int _ | .string _ | .node _ | .rel _ | .date _ | .duration _ => True
  | .list xs => ∀ x ∈ xs, CoreValue x
  | _ => False
termination_by v => sizeOf v
decreasing_by
  exact list_sizeOf_lt ‹_›

theorem CoreValue.floatFree {v : Value} (h : CoreValue v) : FloatFree v := by
  induction v using value_strong_ind with
  | h v ih =>
    cases v with
    | list xs =>
      simp only [CoreValue] at h
      simp only [FloatFree]
      exact fun x hx => ih x (list_sizeOf_lt hx) (h x hx)
    | _ => simp [CoreValue, FloatFree] at h ⊢

theorem CoreValue.uniqueKeys {v : Value} (h : CoreValue v) : UniqueKeys v := by
  induction v using value_strong_ind with
  | h v ih =>
    cases v with
    | list xs =>
      simp only [CoreValue] at h
      simp only [UniqueKeys]
      exact fun x hx => ih x (list_sizeOf_lt hx) (h x hx)
    | _ => simp [CoreValue, UniqueKeys] at h ⊢

/-- Values comparable by `cmp3` (excluding `.float`). -/
def ComparableFree : Value → Prop
  | .bool _ | .int _ | .string _ | .date _ | .localTime _ | .time _
  | .localDateTime _ | .dateTime _ => True
  | .list xs => ∀ x ∈ xs, ComparableFree x
  | _ => False
termination_by v => sizeOf v
decreasing_by
  exact list_sizeOf_lt ‹_›

theorem ComparableFree.floatFree {v : Value} (h : ComparableFree v) : FloatFree v := by
  induction v using value_strong_ind with
  | h v ih =>
    cases v with
    | list xs =>
      simp only [ComparableFree] at h
      simp only [FloatFree]
      exact fun x hx => ih x (list_sizeOf_lt hx) (h x hx)
    | _ => simp [ComparableFree, FloatFree] at h ⊢

/-- Helper: under unique keys, `find?` on a key matches membership exactly. -/
private theorem find?_eq_some_iff_mem_of_nodup {α : Type} :
    ∀ {xs : List (String × α)}, (xs.map Prod.fst).Nodup →
      ∀ {k : String} {p : String × α},
        xs.find? (·.1 == k) = some p ↔ p ∈ xs ∧ p.1 = k
  | [], _, _, _ => by simp
  | (k', v') :: rest, hnd, k, p => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons, List.mem_cons]
    by_cases hkk : k' = k
    · subst hkk
      simp only [beq_self_eq_true]
      constructor
      · intro h
        injection h with hp
        subst hp
        exact ⟨Or.inl rfl, rfl⟩
      · rintro ⟨rfl | hmem, hp1⟩
        · rfl
        · exfalso
          have hmk : p.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨p, hmem, rfl⟩
          rw [hp1] at hmk
          exact hnd.1 hmk
    · have hbeq : (k' == k) = false := beq_false_of_ne hkk
      simp only [hbeq]
      rw [find?_eq_some_iff_mem_of_nodup hnd.2]
      constructor
      · rintro ⟨hmem, hp1⟩
        exact ⟨Or.inr hmem, hp1⟩
      · rintro ⟨rfl | hmem, hp1⟩
        · exact absurd hp1 hkk
        · exact ⟨hmem, hp1⟩

/-- Helper: `find?` returning `some` always returns an entry in the list with matching key. -/
private theorem find?_eq_some_imp {α : Type} :
    ∀ {xs : List (String × α)} {k : String} {p : String × α},
      xs.find? (·.1 == k) = some p → p ∈ xs ∧ p.1 = k
  | [], _, _, h => by simp at h
  | (k', v') :: rest, k, p, h => by
    simp only [List.find?_cons] at h
    cases hk : (k' == k) with
    | true =>
      rw [hk] at h
      injection h with hp
      subst hp
      exact ⟨List.mem_cons_self .., eq_of_beq hk⟩
    | false =>
      rw [hk] at h
      obtain ⟨hmem, hp1⟩ := find?_eq_some_imp h
      exact ⟨List.mem_cons_of_mem _ hmem, hp1⟩

private theorem find?_eq_none_iff_not_mem_keys {α : Type} :
    ∀ {xs : List (String × α)} {k : String},
      xs.find? (·.1 == k) = none ↔ k ∉ xs.map Prod.fst
  | [], _ => by simp
  | (k', v') :: rest, k => by
    simp only [List.find?_cons, List.map_cons, List.mem_cons, not_or]
    by_cases hkk : k' = k
    · subst hkk
      simp
    · have hbeq : (k' == k) = false := beq_false_of_ne hkk
      rw [hbeq]
      simp only [find?_eq_none_iff_not_mem_keys]
      exact ⟨fun h => ⟨Ne.symm hkk, h⟩, fun h => h.2⟩

private theorem nodup_length_le_of_subset {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem ha
    have hsub' : ∀ x ∈ as, x ∈ pre ++ suf := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hx2 : x ∈ pre ++ a :: suf := hsub x (List.mem_cons_of_mem _ hx)
      rw [List.mem_append, List.mem_cons] at hx2
      rw [List.mem_append]
      rcases hx2 with h | rfl | h
      · exact Or.inl h
      · exact absurd rfl hne
      · exact Or.inr h
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at ih ⊢
    omega

private theorem nodup_subset_symm_of_length_eq {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁.length = l₂.length →
      (∀ x ∈ l₁, x ∈ l₂) → ∀ x ∈ l₂, x ∈ l₁
  | [], l₂, _, hlen, _ => by
    cases l₂ with
    | nil => intro _ hx; exact hx
    | cons _ _ => simp at hlen
  | a :: as, l₂, hnd, hlen, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem ha
    have hsub' : ∀ x ∈ as, x ∈ pre ++ suf := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hx2 : x ∈ pre ++ a :: suf := hsub x (List.mem_cons_of_mem _ hx)
      rw [List.mem_append, List.mem_cons] at hx2
      rw [List.mem_append]
      rcases hx2 with h | rfl | h
      · exact Or.inl h
      · exact absurd rfl hne
      · exact Or.inr h
    have hlen' : as.length = (pre ++ suf).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    have ih := nodup_subset_symm_of_length_eq hnd.2 hlen' hsub'
    intro x hx
    rw [List.mem_append, List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact List.mem_cons_of_mem _ (ih x (List.mem_append_left _ h))
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih x (List.mem_append_right _ h))

private theorem nodup_length_eq_of_mem_iff {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 fun x hx => (hiff x).mp hx)
    (nodup_length_le_of_subset h2 fun x hx => (hiff x).mpr hx)

/-! ## 4. Total-Preorder Comparison Infrastructure & Temporal Order Laws -/

/-- Axioms of a total preorder represented as an `Ordering`-valued comparator. -/
structure StrictWeakCmp {α : Type} (cmp : α → α → Ordering) : Prop where
  refl : ∀ x, cmp x x = .eq
  swap : ∀ x y, cmp y x = (cmp x y).swap
  trans_lt : ∀ x y z, cmp x y = .lt → cmp y z = .lt → cmp x z = .lt
  trans_eq : ∀ x y z, cmp x y = .eq → cmp y z = .eq → cmp x z = .eq
  trans_lt_eq : ∀ x y z, cmp x y = .lt → cmp y z = .eq → cmp x z = .lt
  trans_eq_lt : ∀ x y z, cmp x y = .eq → cmp y z = .lt → cmp x z = .lt

namespace StrictWeakCmp

theorem lt_iff_gt_swap {α : Type} {cmp : α → α → Ordering} (h : StrictWeakCmp cmp) (x y : α) :
    cmp x y = .lt ↔ cmp y x = .gt := by
  rw [h.swap x y]
  cases cmp x y <;> simp

theorem eq_iff_eq_swap {α : Type} {cmp : α → α → Ordering} (h : StrictWeakCmp cmp) (x y : α) :
    cmp x y = .eq ↔ cmp y x = .eq := by
  rw [h.swap x y]
  cases cmp x y <;> simp

theorem trans_gt {α : Type} {cmp : α → α → Ordering} (h : StrictWeakCmp cmp)
    {x y z : α} (h1 : cmp x y = .gt) (h2 : cmp y z = .gt) : cmp x z = .gt :=
  (h.lt_iff_gt_swap z x).mp (h.trans_lt z y x ((h.lt_iff_gt_swap z y).mpr h2) ((h.lt_iff_gt_swap y x).mpr h1))

theorem trans_le {α : Type} {cmp : α → α → Ordering} (h : StrictWeakCmp cmp)
    {x y z : α} (h1 : cmp x y ≠ .gt) (h2 : cmp y z ≠ .gt) : cmp x z ≠ .gt := by
  cases hxy : cmp x y <;> cases hyz : cmp y z
  · rw [h.trans_lt x y z hxy hyz]; decide
  · rw [h.trans_lt_eq x y z hxy hyz]; decide
  · exact absurd hyz h2
  · rw [h.trans_eq_lt x y z hxy hyz]; decide
  · rw [h.trans_eq x y z hxy hyz]; decide
  · exact absurd hyz h2
  · exact absurd hxy h1
  · exact absurd hxy h1
  · exact absurd hxy h1

theorem ofCompare {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] [DecidableEq α]
    (irrefl : ∀ x : α, ¬(x < x))
    (asymm : ∀ {x y : α}, x < y → ¬(y < x))
    (trans : ∀ {x y z : α}, x < y → y < z → x < z)
    (trich : ∀ x y : α, x < y ∨ x = y ∨ y < x) :
    StrictWeakCmp (fun x y : α => compareOfLessAndEq x y) where
  refl x := by
    simp [compareOfLessAndEq, irrefl]
  swap x y := by
    simp only [compareOfLessAndEq]
    rcases trich x y with hxy | rfl | hyx
    · have hne : y ≠ x := fun h => irrefl x (h ▸ hxy)
      rw [if_pos hxy, if_neg (asymm hxy), if_neg hne]; rfl
    · simp [irrefl]
    · have hne : x ≠ y := fun h => irrefl y (h ▸ hyx)
      rw [if_pos hyx, if_neg (asymm hyx), if_neg hne]; rfl
  trans_lt x y z hxy hyz := by
    simp only [compareOfLessAndEq] at hxy hyz ⊢
    split at hxy
    · split at hyz
      · rename_i h1 h2; rw [if_pos (trans h1 h2)]
      · split at hyz <;> cases hyz
    · split at hxy <;> cases hxy
  trans_eq x y z hxy hyz := by
    simp only [compareOfLessAndEq] at hxy hyz ⊢
    split at hxy
    · cases hxy
    · split at hxy
      · subst_vars
        split at hyz
        · cases hyz
        · split at hyz
          · subst_vars; simp [irrefl]
          · cases hyz
      · cases hxy
  trans_lt_eq x y z hxy hyz := by
    simp only [compareOfLessAndEq] at hxy hyz ⊢
    split at hxy
    · split at hyz
      · cases hyz
      · split at hyz
        · subst_vars; rw [if_pos ‹_›]
        · cases hyz
    · split at hxy <;> cases hxy
  trans_eq_lt x y z hxy hyz := by
    simp only [compareOfLessAndEq] at hxy hyz ⊢
    split at hxy
    · cases hxy
    · split at hxy
      · subst_vars
        split at hyz
        · rw [if_pos ‹_›]
        · split at hyz <;> cases hyz
      · cases hxy

theorem comap {α β : Type} {cmp : α → α → Ordering} (h : StrictWeakCmp cmp) (f : β → α) :
    StrictWeakCmp (fun x y => cmp (f x) (f y)) where
  refl x := h.refl (f x)
  swap x y := h.swap (f x) (f y)
  trans_lt x y z := h.trans_lt (f x) (f y) (f z)
  trans_eq x y z := h.trans_eq (f x) (f y) (f z)
  trans_lt_eq x y z := h.trans_lt_eq (f x) (f y) (f z)
  trans_eq_lt x y z := h.trans_eq_lt (f x) (f y) (f z)

theorem lex {α : Type} {c₁ c₂ : α → α → Ordering}
    (h₁ : StrictWeakCmp c₁) (h₂ : StrictWeakCmp c₂) :
    StrictWeakCmp (fun x y => (c₁ x y).then (c₂ x y)) where
  refl x := by simp [h₁.refl x, h₂.refl x]
  swap x y := by rw [Ordering.swap_then, h₁.swap x y, h₂.swap x y]
  trans_lt x y z hxy hyz := by
    cases h1 : c₁ x y <;> cases h2 : c₁ y z
    · simp [h₁.trans_lt x y z h1 h2]
    · simp [h₁.trans_lt_eq x y z h1 h2]
    · rw [h2] at hyz; cases hyz
    · simp [h₁.trans_eq_lt x y z h1 h2]
    · rw [h1, Ordering.eq_then] at hxy
      rw [h2, Ordering.eq_then] at hyz
      simp [h₁.trans_eq x y z h1 h2, h₂.trans_lt x y z hxy hyz]
    · rw [h2] at hyz; cases hyz
    · rw [h1] at hxy; cases hxy
    · rw [h1] at hxy; cases hxy
    · rw [h1] at hxy; cases hxy
  trans_eq x y z hxy hyz := by
    rw [Ordering.then_eq_eq] at hxy hyz ⊢
    exact ⟨h₁.trans_eq x y z hxy.1 hyz.1, h₂.trans_eq x y z hxy.2 hyz.2⟩
  trans_lt_eq x y z hxy hyz := by
    rw [Ordering.then_eq_eq] at hyz
    cases h1 : c₁ x y
    · simp [h₁.trans_lt_eq x y z h1 hyz.1]
    · rw [h1, Ordering.eq_then] at hxy
      simp [h₁.trans_eq x y z h1 hyz.1, h₂.trans_lt_eq x y z hxy hyz.2]
    · rw [h1] at hxy; cases hxy
  trans_eq_lt x y z hxy hyz := by
    rw [Ordering.then_eq_eq] at hxy
    cases h2 : c₁ y z
    · simp [h₁.trans_eq_lt x y z hxy.1 h2]
    · rw [h2, Ordering.eq_then] at hyz
      simp [h₁.trans_eq x y z hxy.1 h2, h₂.trans_eq_lt x y z hxy.2 hyz]
    · rw [h2] at hyz; cases hyz

end StrictWeakCmp

private theorem list_char_lt_trichotomous : ∀ (a b : List Char), a < b ∨ a = b ∨ b < a
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl List.Lex.nil
  | _ :: _, [] => Or.inr (Or.inr List.Lex.nil)
  | x :: xs, y :: ys => by
    by_cases hxy : x.val < y.val
    · exact Or.inl (List.Lex.rel (Char.lt_iff_val_lt_val.mpr hxy))
    · by_cases hyx : y.val < x.val
      · exact Or.inr (Or.inr (List.Lex.rel (Char.lt_iff_val_lt_val.mpr hyx)))
      · have hval : x.val = y.val := UInt32.le_antisymm (UInt32.not_lt.mp hyx) (UInt32.not_lt.mp hxy)
        have hch : x = y := by cases x; cases y; simp_all
        subst hch
        rcases list_char_lt_trichotomous xs ys with h | rfl | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))

theorem string_lt_trichotomous (a b : String) : a < b ∨ a = b ∨ b < a := by
  rcases list_char_lt_trichotomous a.data b.data with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (String.ext h))
  · exact Or.inr (Or.inr h)

theorem strictWeakCmp_nat : StrictWeakCmp (compare : Nat → Nat → Ordering) :=
  StrictWeakCmp.ofCompare Nat.lt_irrefl Nat.lt_asymm Nat.lt_trans Nat.lt_trichotomy

theorem strictWeakCmp_int : StrictWeakCmp (compare : Int → Int → Ordering) :=
  StrictWeakCmp.ofCompare Int.lt_irrefl (fun {a b} _ => by omega) Int.lt_trans (fun a b => by omega)

theorem strictWeakCmp_string : StrictWeakCmp (compare : String → String → Ordering) :=
  StrictWeakCmp.ofCompare String.lt_irrefl String.lt_asymm String.lt_trans string_lt_trichotomous

theorem compare_nat_eq_iff (a b : Nat) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  split
  · rename_i h
    constructor
    · intro he; cases he
    · intro he; omega
  · split <;> simp_all

theorem compare_int_eq_iff (a b : Int) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  split
  · rename_i h
    constructor
    · intro he; cases he
    · intro he; omega
  · split <;> simp_all

theorem compare_string_eq_iff (a b : String) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  split
  · rename_i h
    constructor
    · intro he; cases he
    · intro he; exact absurd (he ▸ h) (String.lt_irrefl _)
  · split <;> simp_all

theorem strictWeakCmp_compareStrs : StrictWeakCmp compareStrs where
  refl := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [compareStrs, strictWeakCmp_string.refl, ih]
  swap := by
    intro xs
    induction xs with
    | nil => intro ys; cases ys <;> rfl
    | cons x xs ih =>
      intro ys
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [compareStrs, Ordering.swap_then]
        rw [strictWeakCmp_string.swap x y, ih ys]
  trans_lt := by
    intro xs
    induction xs with
    | nil =>
      intro ys zs h1 h2
      cases ys with
      | nil => cases h1
      | cons y ys =>
        cases zs with
        | nil => cases h2
        | cons z zs => rfl
    | cons x xs ih =>
      intro ys zs h1 h2
      cases ys with
      | nil => cases h1
      | cons y ys =>
        cases zs with
        | nil => cases h2
        | cons z zs =>
          simp only [compareStrs] at h1 h2 ⊢
          cases hc1 : compare x y <;> cases hc2 : compare y z
          · simp [strictWeakCmp_string.trans_lt x y z hc1 hc2]
          · simp [strictWeakCmp_string.trans_lt_eq x y z hc1 hc2]
          · rw [hc2] at h2; cases h2
          · simp [strictWeakCmp_string.trans_eq_lt x y z hc1 hc2]
          · rw [hc1, Ordering.eq_then] at h1
            rw [hc2, Ordering.eq_then] at h2
            simp [strictWeakCmp_string.trans_eq x y z hc1 hc2, ih ys zs h1 h2]
          · rw [hc2] at h2; cases h2
          · rw [hc1] at h1; cases h1
          · rw [hc1] at h1; cases h1
          · rw [hc1] at h1; cases h1
  trans_eq := by
    intro xs
    induction xs with
    | nil =>
      intro ys zs h1 h2
      cases ys with
      | nil => exact h2
      | cons _ _ => cases h1
    | cons x xs ih =>
      intro ys zs h1 h2
      cases ys with
      | nil => cases h1
      | cons y ys =>
        cases zs with
        | nil => cases h2
        | cons z zs =>
          simp only [compareStrs, Ordering.then_eq_eq] at h1 h2 ⊢
          exact ⟨strictWeakCmp_string.trans_eq x y z h1.1 h2.1, ih ys zs h1.2 h2.2⟩
  trans_lt_eq := by
    intro xs
    induction xs with
    | nil =>
      intro ys zs h1 h2
      cases ys with
      | nil => cases h1
      | cons _ _ =>
        cases zs with
        | nil => cases h2
        | cons _ _ => rfl
    | cons x xs ih =>
      intro ys zs h1 h2
      cases ys with
      | nil => cases h1
      | cons y ys =>
        cases zs with
        | nil => cases h2
        | cons z zs =>
          simp only [compareStrs, Ordering.then_eq_eq] at h2
          simp only [compareStrs] at h1 ⊢
          cases hc1 : compare x y
          · simp [strictWeakCmp_string.trans_lt_eq x y z hc1 h2.1]
          · rw [hc1, Ordering.eq_then] at h1
            simp [strictWeakCmp_string.trans_eq x y z hc1 h2.1, ih ys zs h1 h2.2]
          · rw [hc1] at h1; cases h1
  trans_eq_lt := by
    intro xs
    induction xs with
    | nil =>
      intro ys zs h1 h2
      cases ys with
      | nil => exact h2
      | cons _ _ => cases h1
    | cons x xs ih =>
      intro ys zs h1 h2
      cases ys with
      | nil => cases h1
      | cons y ys =>
        cases zs with
        | nil => cases h2
        | cons z zs =>
          simp only [compareStrs, Ordering.then_eq_eq] at h1
          simp only [compareStrs] at h2 ⊢
          cases hc2 : compare y z
          · simp [strictWeakCmp_string.trans_eq_lt x y z h1.1 hc2]
          · rw [hc2, Ordering.eq_then] at h2
            simp [strictWeakCmp_string.trans_eq x y z h1.1 hc2, ih ys zs h1.2 h2]
          · rw [hc2] at h2; cases h2

theorem compareStrs_eq_iff : ∀ (xs ys : List String), compareStrs xs ys = .eq ↔ xs = ys
  | [], [] => by simp [compareStrs]
  | [], _ :: _ => by simp [compareStrs]
  | _ :: _, [] => by simp [compareStrs]
  | x :: xs, y :: ys => by
    simp only [compareStrs, Ordering.then_eq_eq, compare_string_eq_iff,
      compareStrs_eq_iff xs ys, List.cons.injEq]

theorem strictWeakCmp_cmpDate : StrictWeakCmp Temporal.cmpDate :=
  StrictWeakCmp.lex (strictWeakCmp_int.comap fun d : CypherDate => d.year)
    (StrictWeakCmp.lex (strictWeakCmp_nat.comap fun d : CypherDate => d.month)
      (strictWeakCmp_nat.comap fun d : CypherDate => d.day))

theorem cmpDate_eq_iff (a b : CypherDate) : Temporal.cmpDate a b = .eq ↔ a = b := by
  cases a; cases b
  simp [Temporal.cmpDate, Ordering.then_eq_eq, compare_int_eq_iff, compare_nat_eq_iff]

theorem strictWeakCmp_cmpLocalTime : StrictWeakCmp Temporal.cmpLocalTime :=
  strictWeakCmp_int.comap Temporal.localTimeToNanos

theorem strictWeakCmp_cmpTime : StrictWeakCmp Temporal.cmpTime := by
  have h := strictWeakCmp_int.comap
    (fun t : CypherTime => Temporal.localTimeToNanos t.localTime - t.offsetSeconds * 1000000000)
  exact {
    refl := fun x => h.refl x
    swap := fun x y => h.swap x y
    trans_lt := fun x y z => h.trans_lt x y z
    trans_eq := fun x y z => h.trans_eq x y z
    trans_lt_eq := fun x y z => h.trans_lt_eq x y z
    trans_eq_lt := fun x y z => h.trans_eq_lt x y z
  }

theorem strictWeakCmp_orderTime : StrictWeakCmp Temporal.orderTime :=
  StrictWeakCmp.lex strictWeakCmp_cmpTime (strictWeakCmp_int.comap fun t : CypherTime => t.offsetSeconds)

theorem strictWeakCmp_cmpLocalDateTime : StrictWeakCmp Temporal.cmpLocalDateTime :=
  StrictWeakCmp.lex (strictWeakCmp_cmpDate.comap fun dt : CypherLocalDateTime => dt.date)
    (strictWeakCmp_cmpLocalTime.comap fun dt : CypherLocalDateTime => dt.time)

theorem strictWeakCmp_cmpDateTime : StrictWeakCmp Temporal.cmpDateTime :=
  strictWeakCmp_int.comap Temporal.dateTimeToEpochNanos

theorem strictWeakCmp_orderDateTime : StrictWeakCmp Temporal.orderDateTime :=
  StrictWeakCmp.lex strictWeakCmp_cmpDateTime
    (StrictWeakCmp.lex (strictWeakCmp_int.comap fun dt : CypherDateTime => dt.offsetSeconds)
      (strictWeakCmp_string.comap fun dt : CypherDateTime => dt.zone.getD ""))

theorem strictWeakCmp_orderDuration : StrictWeakCmp Temporal.orderDuration :=
  StrictWeakCmp.lex (strictWeakCmp_int.comap fun d : CypherDuration => d.months)
    (StrictWeakCmp.lex (strictWeakCmp_int.comap fun d : CypherDuration => d.days)
      (StrictWeakCmp.lex (strictWeakCmp_int.comap fun d : CypherDuration => d.seconds)
        (strictWeakCmp_int.comap fun d : CypherDuration => d.nanoseconds)))

theorem orderDuration_eq_iff (a b : CypherDuration) : Temporal.orderDuration a b = .eq ↔ a = b := by
  cases a; cases b
  simp [Temporal.orderDuration, Ordering.then_eq_eq, compare_int_eq_iff]

/-! ## 5. Global Sort Order (`Value.order`) -/

theorem rank_lt_null {v : Value} (h : v ≠ .null) : v.rank < Value.null.rank := by
  cases v <;> simp [rank] at h ⊢

theorem order_of_rank_ne {a b : Value} (h : a.rank ≠ b.rank) :
    order a b = compare a.rank b.rank := by
  cases a <;> cases b <;> simp [rank] at h <;> simp [order, rank, h]

theorem order_null_null : order .null .null = .eq := rfl

theorem order_lt_null {v : Value} (h : v ≠ .null) : order v .null = .lt := by
  have hlt := rank_lt_null h
  rw [order_of_rank_ne (Nat.ne_of_lt hlt)]
  simp [compare, compareOfLessAndEq, hlt]

theorem order_null_gt {v : Value} (h : v ≠ .null) : order .null v = .gt := by
  have hlt := rank_lt_null h
  rw [order_of_rank_ne (Nat.ne_of_gt hlt)]
  simp [compare, compareOfLessAndEq, Nat.not_lt.mpr (Nat.le_of_lt hlt), Nat.ne_of_gt hlt]

/-- Mixed `int`/`float` ordering duality holds unconditionally (even with opaque `Float`). -/
theorem order_int_float_swap (i : Int) (f : Float) :
    order (.float f) (.int i) = (order (.int i) (.float f)).swap := by
  simp only [order, rank, isNumber, orderNum, cmpNum, bne_self_eq_false]
  cases hf : f.isNaN with
  | true => rfl
  | false =>
    cases cmpIntFloat i f with
    | none => rfl
    | some o => rfl

/-- `NaN` is the greatest number in `ORDER BY`, equal to itself. -/
theorem order_nan_nan {a b : Float} (ha : a.isNaN = true) (hb : b.isNaN = true) :
    order (.float a) (.float b) = .eq := by
  simp [order, rank, isNumber, orderNum, ha, hb]

theorem order_int_lt_nan (i : Int) {f : Float} (hf : f.isNaN = true) :
    order (.int i) (.float f) = .lt := by
  simp [order, rank, isNumber, orderNum, hf]

theorem order_nan_gt_int {f : Float} (hf : f.isNaN = true) (i : Int) :
    order (.float f) (.int i) = .gt := by
  simp [order, rank, isNumber, orderNum, hf]

/-- On `FloatFree` values, equal rank implies matching constructor. -/
theorem rank_eq_cases_floatFree {a b : Value} (ha : FloatFree a) (hb : FloatFree b)
    (hr : a.rank = b.rank) :
    (a = .null ∧ b = .null) ∨
    (∃ x y, a = .bool x ∧ b = .bool y) ∨
    (∃ x y, a = .int x ∧ b = .int y) ∨
    (∃ x y, a = .string x ∧ b = .string y) ∨
    (∃ x y, a = .list x ∧ b = .list y) ∨
    (∃ x y, a = .map x ∧ b = .map y) ∨
    (∃ x y, a = .node x ∧ b = .node y) ∨
    (∃ x y, a = .rel x ∧ b = .rel y) ∨
    (∃ s₁ t₁ s₂ t₂, a = .path s₁ t₁ ∧ b = .path s₂ t₂) ∨
    (∃ x y, a = .date x ∧ b = .date y) ∨
    (∃ x y, a = .localTime x ∧ b = .localTime y) ∨
    (∃ x y, a = .time x ∧ b = .time y) ∨
    (∃ x y, a = .localDateTime x ∧ b = .localDateTime y) ∨
    (∃ x y, a = .dateTime x ∧ b = .dateTime y) ∨
    (∃ x y, a = .duration x ∧ b = .duration y) := by
  cases a <;> cases b <;> simp_all [FloatFree, rank]

theorem order_refl : ∀ {x : Value}, FloatFree x → order x x = .eq := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro hx
    cases x with
    | null => rfl
    | bool b => exact strictWeakCmp_nat.refl b.toNat
    | int i =>
      simp only [order, rank, isNumber, orderNum, cmpNum, bne_self_eq_false]
      simp [strictWeakCmp_int.refl i]
    | float _ => simp [FloatFree] at hx
    | string s => exact strictWeakCmp_string.refl s
    | node n => exact strictWeakCmp_nat.refl n
    | rel n => exact strictWeakCmp_nat.refl n
    | path s t =>
      simp only [order, strictWeakCmp_nat.refl, strictWeakCmp_compareStrs.refl, Ordering.eq_then]
    | date d => exact strictWeakCmp_cmpDate.refl d
    | localTime t => exact strictWeakCmp_cmpLocalTime.refl t
    | time t => exact strictWeakCmp_orderTime.refl t
    | localDateTime dt => exact strictWeakCmp_cmpLocalDateTime.refl dt
    | dateTime dt => exact strictWeakCmp_orderDateTime.refl dt
    | duration d => exact strictWeakCmp_orderDuration.refl d
    | list xs =>
      simp only [FloatFree] at hx
      simp only [order]
      have hlist : ∀ ys : List Value, (∀ y ∈ ys, y ∈ xs) → orderList ys ys = .eq := by
        intro ys hmem
        induction ys with
        | nil => rfl
        | cons y ys' ihy =>
          have hyxs : y ∈ xs := hmem y (List.mem_cons_self ..)
          simp only [orderList, ih y (list_sizeOf_lt hyxs) (hx y hyxs),
            ihy (fun z hz => hmem z (List.mem_cons_of_mem _ hz)), Ordering.eq_then]
      exact hlist xs (fun _ h => h)
    | map entries =>
      simp only [FloatFree] at hx
      simp only [order, strictWeakCmp_compareStrs.refl, Ordering.eq_then]
      have hent : ∀ es : List (String × Value), (∀ p ∈ es, p ∈ entries) →
          orderEntries es es = .eq := by
        intro es hmem
        induction es with
        | nil => rfl
        | cons p es' ihe =>
          cases p with
          | mk k v =>
            have hpe : (k, v) ∈ entries := hmem (k, v) (List.mem_cons_self ..)
            simp only [orderEntries, ih v (map_val_sizeOf_lt hpe) (hx (k, v) hpe),
              ihe (fun q hq => hmem q (List.mem_cons_of_mem _ hq)), Ordering.eq_then]
      exact hent entries (fun _ h => h)

theorem order_swap : ∀ {x y : Value}, FloatFree x → FloatFree y →
    order y x = (order x y).swap := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy
    by_cases hr : x.rank = y.rank
    · rcases rank_eq_cases_floatFree hx hy hr with
        ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
        ⟨xs, ys, rfl, rfl⟩ | ⟨xs, ys, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
        ⟨s₁, t₁, s₂, t₂, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
        ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
      · rfl
      · exact strictWeakCmp_nat.swap a.toNat b.toNat
      · simp only [order, rank, isNumber, orderNum, cmpNum, bne_self_eq_false, Option.getD_some]
        exact strictWeakCmp_int.swap a b
      · exact strictWeakCmp_string.swap a b
      · simp only [FloatFree] at hx hy
        simp only [order]
        have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) → (∀ b ∈ bs, FloatFree b) →
            orderList bs as = (orderList as bs).swap := by
          intro as
          induction as with
          | nil => intro bs _ _; cases bs <;> rfl
          | cons a as' iha =>
            intro bs hsub hbs
            cases bs with
            | nil => rfl
            | cons b bs' =>
              have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
              simp only [orderList, Ordering.swap_then]
              rw [ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..)),
                iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hbs z (List.mem_cons_of_mem _ hz))]
        exact hlist xs ys (fun _ h => h) hy
      · simp only [FloatFree] at hx hy
        simp only [order, Ordering.swap_then]
        rw [strictWeakCmp_compareStrs.swap]
        congr 1
        have hent : ∀ as bs : List (String × Value), (∀ p ∈ as, p ∈ xs) →
            (∀ q ∈ bs, FloatFree q.2) → orderEntries bs as = (orderEntries as bs).swap := by
          intro as
          induction as with
          | nil => intro bs _ _; cases bs <;> rfl
          | cons p as' iha =>
            intro bs hsub hbs
            cases bs with
            | nil => rfl
            | cons q bs' =>
              cases p with | mk k₁ v₁ =>
              cases q with | mk k₂ v₂ =>
              have hpx : (k₁, v₁) ∈ xs := hsub (k₁, v₁) (List.mem_cons_self ..)
              simp only [orderEntries, Ordering.swap_then]
              rw [ih v₁ (map_val_sizeOf_lt hpx) (hx (k₁, v₁) hpx) (hbs (k₂, v₂) (List.mem_cons_self ..)),
                iha bs' (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
                  (fun r hr => hbs r (List.mem_cons_of_mem _ hr))]
        exact hent xs ys (fun _ h => h) hy
      · exact strictWeakCmp_nat.swap a b
      · exact strictWeakCmp_nat.swap a b
      · simp only [order, Ordering.swap_then]
        rw [strictWeakCmp_nat.swap, strictWeakCmp_compareStrs.swap]
      · exact strictWeakCmp_cmpDate.swap a b
      · exact strictWeakCmp_cmpLocalTime.swap a b
      · exact strictWeakCmp_orderTime.swap a b
      · exact strictWeakCmp_cmpLocalDateTime.swap a b
      · exact strictWeakCmp_orderDateTime.swap a b
      · exact strictWeakCmp_orderDuration.swap a b
    · rw [order_of_rank_ne hr, order_of_rank_ne (Ne.symm hr)]
      exact strictWeakCmp_nat.swap x.rank y.rank

theorem order_lt_iff_gt {x y : Value} (hx : FloatFree x) (hy : FloatFree y) :
    order x y = .lt ↔ order y x = .gt := by
  rw [order_swap hx hy]
  cases order x y <;> simp

theorem order_eq_iff_eq_swap {x y : Value} (hx : FloatFree x) (hy : FloatFree y) :
    order x y = .eq ↔ order y x = .eq := by
  rw [order_swap hx hy]
  cases order x y <;> simp

/-- Combined transitivity of `Value.order` on `FloatFree` values: covers all four
strict-weak-order transitivity clauses simultaneously by well-founded induction. -/
private theorem order_trans_aux : ∀ (x y z : Value),
    FloatFree x → FloatFree y → FloatFree z →
    (order x y = .lt → order y z = .lt → order x z = .lt) ∧
    (order x y = .eq → order y z = .eq → order x z = .eq) ∧
    (order x y = .lt → order y z = .eq → order x z = .lt) ∧
    (order x y = .eq → order y z = .lt → order x z = .lt) := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y z hx hy hz
    by_cases hxy : x.rank = y.rank
    · by_cases hyz : y.rank = z.rank
      · rcases rank_eq_cases_floatFree hx hy hxy with
          ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
          ⟨xs, ys, rfl, rfl⟩ | ⟨xs, ys, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
          ⟨s₁, t₁, s₂, t₂, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
          ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
        cases z <;> simp only [FloatFree, rank] at hz hyz <;> try (first | exact False.elim hz | contradiction)
        · refine ⟨fun h _ => by simp [order, isNumber] at h,
            fun _ _ => by simp [order, isNumber],
            fun h _ => by simp [order, isNumber] at h,
            fun _ h => by simp [order, isNumber] at h⟩
        · exact ⟨strictWeakCmp_nat.trans_lt _ _ _, strictWeakCmp_nat.trans_eq _ _ _,
            strictWeakCmp_nat.trans_lt_eq _ _ _, strictWeakCmp_nat.trans_eq_lt _ _ _⟩
        · simp only [order, rank, isNumber, orderNum, cmpNum, bne_self_eq_false, Option.getD_some]
          exact ⟨strictWeakCmp_int.trans_lt _ _ _, strictWeakCmp_int.trans_eq _ _ _,
            strictWeakCmp_int.trans_lt_eq _ _ _, strictWeakCmp_int.trans_eq_lt _ _ _⟩
        · exact ⟨strictWeakCmp_string.trans_lt _ _ _, strictWeakCmp_string.trans_eq _ _ _,
            strictWeakCmp_string.trans_lt_eq _ _ _, strictWeakCmp_string.trans_eq_lt _ _ _⟩
        · rename_i zs
          simp only [FloatFree] at hx hy
          simp only [order]
          have hlist : ∀ as bs cs : List Value,
              (∀ a ∈ as, a ∈ xs) → (∀ b ∈ bs, FloatFree b) → (∀ c ∈ cs, FloatFree c) →
              (orderList as bs = .lt → orderList bs cs = .lt → orderList as cs = .lt) ∧
              (orderList as bs = .eq → orderList bs cs = .eq → orderList as cs = .eq) ∧
              (orderList as bs = .lt → orderList bs cs = .eq → orderList as cs = .lt) ∧
              (orderList as bs = .eq → orderList bs cs = .lt → orderList as cs = .lt) := by
            intro as
            induction as with
            | nil =>
              intro bs cs _ _ _
              cases bs <;> cases cs <;> simp [orderList]
            | cons a as' iha =>
              intro bs cs hsub hbs hcs
              cases bs with
              | nil => cases cs <;> simp [orderList]
              | cons b bs' =>
                cases cs with
                | nil => simp [orderList]
                | cons c cs' =>
                  have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
                  have hhead := ih a (list_sizeOf_lt hax) b c (hx a hax)
                    (hbs b (List.mem_cons_self ..)) (hcs c (List.mem_cons_self ..))
                  have htail := iha bs' cs'
                    (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
                    (fun w hw => hbs w (List.mem_cons_of_mem _ hw))
                    (fun w hw => hcs w (List.mem_cons_of_mem _ hw))
                  simp only [orderList]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro h1 h2
                    cases ho1 : order a b <;> cases ho2 : order b c
                    · simp [hhead.1 ho1 ho2]
                    · simp [hhead.2.2.1 ho1 ho2]
                    · rw [ho2] at h2; cases h2
                    · simp [hhead.2.2.2 ho1 ho2]
                    · rw [ho1, Ordering.eq_then] at h1
                      rw [ho2, Ordering.eq_then] at h2
                      simp [hhead.2.1 ho1 ho2, htail.1 h1 h2]
                    · rw [ho2] at h2; cases h2
                    · rw [ho1] at h1; cases h1
                    · rw [ho1] at h1; cases h1
                    · rw [ho1] at h1; cases h1
                  · intro h1 h2
                    rw [Ordering.then_eq_eq] at h1 h2 ⊢
                    exact ⟨hhead.2.1 h1.1 h2.1, htail.2.1 h1.2 h2.2⟩
                  · intro h1 h2
                    rw [Ordering.then_eq_eq] at h2
                    cases ho1 : order a b
                    · simp [hhead.2.2.1 ho1 h2.1]
                    · rw [ho1, Ordering.eq_then] at h1
                      simp [hhead.2.1 ho1 h2.1, htail.2.2.1 h1 h2.2]
                    · rw [ho1] at h1; cases h1
                  · intro h1 h2
                    rw [Ordering.then_eq_eq] at h1
                    cases ho2 : order b c
                    · simp [hhead.2.2.2 h1.1 ho2]
                    · rw [ho2, Ordering.eq_then] at h2
                      simp [hhead.2.1 h1.1 ho2, htail.2.2.2 h1.2 h2]
                    · rw [ho2] at h2; cases h2
          exact hlist xs ys zs (fun _ h => h) hy hz
        · rename_i zs
          simp only [FloatFree] at hx hy
          simp only [order]
          have hent : ∀ as bs cs : List (String × Value),
              (∀ p ∈ as, p ∈ xs) → (∀ q ∈ bs, FloatFree q.2) → (∀ r ∈ cs, FloatFree r.2) →
              (orderEntries as bs = .lt → orderEntries bs cs = .lt → orderEntries as cs = .lt) ∧
              (orderEntries as bs = .eq → orderEntries bs cs = .eq → orderEntries as cs = .eq) ∧
              (orderEntries as bs = .lt → orderEntries bs cs = .eq → orderEntries as cs = .lt) ∧
              (orderEntries as bs = .eq → orderEntries bs cs = .lt → orderEntries as cs = .lt) := by
            intro as
            induction as with
            | nil =>
              intro bs cs _ _ _
              cases bs <;> cases cs <;> simp [orderEntries]
            | cons p as' iha =>
              intro bs cs hsub hbs hcs
              cases bs with
              | nil => cases cs <;> simp [orderEntries]
              | cons q bs' =>
                cases cs with
                | nil => simp [orderEntries]
                | cons r cs' =>
                  cases p with | mk k₁ v₁ =>
                  cases q with | mk k₂ v₂ =>
                  cases r with | mk k₃ v₃ =>
                  have hpx : (k₁, v₁) ∈ xs := hsub (k₁, v₁) (List.mem_cons_self ..)
                  have hhead := ih v₁ (map_val_sizeOf_lt hpx) v₂ v₃ (hx (k₁, v₁) hpx)
                    (hbs (k₂, v₂) (List.mem_cons_self ..)) (hcs (k₃, v₃) (List.mem_cons_self ..))
                  have htail := iha bs' cs'
                    (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
                    (fun w hw => hbs w (List.mem_cons_of_mem _ hw))
                    (fun w hw => hcs w (List.mem_cons_of_mem _ hw))
                  simp only [orderEntries]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro h1 h2
                    cases ho1 : order v₁ v₂ <;> cases ho2 : order v₂ v₃
                    · simp [hhead.1 ho1 ho2]
                    · simp [hhead.2.2.1 ho1 ho2]
                    · rw [ho2] at h2; cases h2
                    · simp [hhead.2.2.2 ho1 ho2]
                    · rw [ho1, Ordering.eq_then] at h1
                      rw [ho2, Ordering.eq_then] at h2
                      simp [hhead.2.1 ho1 ho2, htail.1 h1 h2]
                    · rw [ho2] at h2; cases h2
                    · rw [ho1] at h1; cases h1
                    · rw [ho1] at h1; cases h1
                    · rw [ho1] at h1; cases h1
                  · intro h1 h2
                    rw [Ordering.then_eq_eq] at h1 h2 ⊢
                    exact ⟨hhead.2.1 h1.1 h2.1, htail.2.1 h1.2 h2.2⟩
                  · intro h1 h2
                    rw [Ordering.then_eq_eq] at h2
                    cases ho1 : order v₁ v₂
                    · simp [hhead.2.2.1 ho1 h2.1]
                    · rw [ho1, Ordering.eq_then] at h1
                      simp [hhead.2.1 ho1 h2.1, htail.2.2.1 h1 h2.2]
                    · rw [ho1] at h1; cases h1
                  · intro h1 h2
                    rw [Ordering.then_eq_eq] at h1
                    cases ho2 : order v₂ v₃
                    · simp [hhead.2.2.2 h1.1 ho2]
                    · rw [ho2, Ordering.eq_then] at h2
                      simp [hhead.2.1 h1.1 ho2, htail.2.2.2 h1.2 h2]
                    · rw [ho2] at h2; cases h2
          have he := hent xs ys zs (fun _ h => h) hy hz
          have hk := strictWeakCmp_compareStrs
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h1 h2
            cases hc1 : compareStrs (xs.map Prod.fst) (ys.map Prod.fst) <;>
            cases hc2 : compareStrs (ys.map Prod.fst) (zs.map Prod.fst)
            · simp [hk.trans_lt _ _ _ hc1 hc2]
            · simp [hk.trans_lt_eq _ _ _ hc1 hc2]
            · rw [hc2] at h2; cases h2
            · simp [hk.trans_eq_lt _ _ _ hc1 hc2]
            · rw [hc1, Ordering.eq_then] at h1
              rw [hc2, Ordering.eq_then] at h2
              simp [hk.trans_eq _ _ _ hc1 hc2, he.1 h1 h2]
            · rw [hc2] at h2; cases h2
            · rw [hc1] at h1; cases h1
            · rw [hc1] at h1; cases h1
            · rw [hc1] at h1; cases h1
          · intro h1 h2
            rw [Ordering.then_eq_eq] at h1 h2 ⊢
            exact ⟨hk.trans_eq _ _ _ h1.1 h2.1, he.2.1 h1.2 h2.2⟩
          · intro h1 h2
            rw [Ordering.then_eq_eq] at h2
            cases hc1 : compareStrs (xs.map Prod.fst) (ys.map Prod.fst)
            · simp [hk.trans_lt_eq _ _ _ hc1 h2.1]
            · rw [hc1, Ordering.eq_then] at h1
              simp [hk.trans_eq _ _ _ hc1 h2.1, he.2.2.1 h1 h2.2]
            · rw [hc1] at h1; cases h1
          · intro h1 h2
            rw [Ordering.then_eq_eq] at h1
            cases hc2 : compareStrs (ys.map Prod.fst) (zs.map Prod.fst)
            · simp [hk.trans_eq_lt _ _ _ h1.1 hc2]
            · rw [hc2, Ordering.eq_then] at h2
              simp [hk.trans_eq _ _ _ h1.1 hc2, he.2.2.2 h1.2 h2]
            · rw [hc2] at h2; cases h2
        · exact ⟨strictWeakCmp_nat.trans_lt _ _ _, strictWeakCmp_nat.trans_eq _ _ _,
            strictWeakCmp_nat.trans_lt_eq _ _ _, strictWeakCmp_nat.trans_eq_lt _ _ _⟩
        · exact ⟨strictWeakCmp_nat.trans_lt _ _ _, strictWeakCmp_nat.trans_eq _ _ _,
            strictWeakCmp_nat.trans_lt_eq _ _ _, strictWeakCmp_nat.trans_eq_lt _ _ _⟩
        · have hp : StrictWeakCmp (fun p₁ p₂ : Nat × List (Nat × Nat) =>
            (compare p₁.1 p₂.1).then (compareStrs (p₁.2.map (toString ·.1)) (p₂.2.map (toString ·.1)))) :=
            StrictWeakCmp.lex (strictWeakCmp_nat.comap Prod.fst)
              (strictWeakCmp_compareStrs.comap fun p : Nat × List (Nat × Nat) => p.2.map (toString ·.1))
          exact ⟨hp.trans_lt (s₁, t₁) (s₂, t₂) (_, _), hp.trans_eq (s₁, t₁) (s₂, t₂) (_, _),
            hp.trans_lt_eq (s₁, t₁) (s₂, t₂) (_, _), hp.trans_eq_lt (s₁, t₁) (s₂, t₂) (_, _)⟩
        · exact ⟨strictWeakCmp_cmpDate.trans_lt _ _ _, strictWeakCmp_cmpDate.trans_eq _ _ _,
            strictWeakCmp_cmpDate.trans_lt_eq _ _ _, strictWeakCmp_cmpDate.trans_eq_lt _ _ _⟩
        · exact ⟨strictWeakCmp_cmpLocalTime.trans_lt _ _ _, strictWeakCmp_cmpLocalTime.trans_eq _ _ _,
            strictWeakCmp_cmpLocalTime.trans_lt_eq _ _ _, strictWeakCmp_cmpLocalTime.trans_eq_lt _ _ _⟩
        · exact ⟨strictWeakCmp_orderTime.trans_lt _ _ _, strictWeakCmp_orderTime.trans_eq _ _ _,
            strictWeakCmp_orderTime.trans_lt_eq _ _ _, strictWeakCmp_orderTime.trans_eq_lt _ _ _⟩
        · exact ⟨strictWeakCmp_cmpLocalDateTime.trans_lt _ _ _, strictWeakCmp_cmpLocalDateTime.trans_eq _ _ _,
            strictWeakCmp_cmpLocalDateTime.trans_lt_eq _ _ _, strictWeakCmp_cmpLocalDateTime.trans_eq_lt _ _ _⟩
        · exact ⟨strictWeakCmp_orderDateTime.trans_lt _ _ _, strictWeakCmp_orderDateTime.trans_eq _ _ _,
            strictWeakCmp_orderDateTime.trans_lt_eq _ _ _, strictWeakCmp_orderDateTime.trans_eq_lt _ _ _⟩
        · exact ⟨strictWeakCmp_orderDuration.trans_lt _ _ _, strictWeakCmp_orderDuration.trans_eq _ _ _,
            strictWeakCmp_orderDuration.trans_lt_eq _ _ _, strictWeakCmp_orderDuration.trans_eq_lt _ _ _⟩
      · have hxz : x.rank ≠ z.rank := hxy ▸ hyz
        rw [order_of_rank_ne hyz, order_of_rank_ne hxz, hxy]
        have hne : compare y.rank z.rank ≠ .eq := fun he => hyz ((compare_nat_eq_iff _ _).mp he)
        refine ⟨fun _ h2 => h2, fun _ h2 => absurd h2 hne, fun _ h2 => absurd h2 hne, fun _ h2 => h2⟩
    · rw [order_of_rank_ne hxy]
      have hne1 : compare x.rank y.rank ≠ .eq := fun he => hxy ((compare_nat_eq_iff _ _).mp he)
      by_cases hyz : y.rank = z.rank
      · have hxz : x.rank ≠ z.rank := hyz ▸ hxy
        rw [order_of_rank_ne hxz, ← hyz]
        refine ⟨fun h1 _ => h1, fun h1 _ => absurd h1 hne1, fun h1 _ => h1, fun h1 _ => absurd h1 hne1⟩
      · rw [order_of_rank_ne hyz]
        have hne2 : compare y.rank z.rank ≠ .eq := fun he => hyz ((compare_nat_eq_iff _ _).mp he)
        refine ⟨?_, fun h1 _ => absurd h1 hne1, fun _ h2 => absurd h2 hne2, fun h1 _ => absurd h1 hne1⟩
        intro h1 h2
        have hlt := strictWeakCmp_nat.trans_lt x.rank y.rank z.rank h1 h2
        have hxz : x.rank ≠ z.rank := fun he => by
          rw [he, strictWeakCmp_nat.refl] at hlt; cases hlt
        rw [order_of_rank_ne hxz]
        exact hlt

theorem order_trans_lt {x y z : Value} (hx : FloatFree x) (hy : FloatFree y) (hz : FloatFree z) :
    order x y = .lt → order y z = .lt → order x z = .lt :=
  (order_trans_aux x y z hx hy hz).1

theorem order_trans_eq {x y z : Value} (hx : FloatFree x) (hy : FloatFree y) (hz : FloatFree z) :
    order x y = .eq → order y z = .eq → order x z = .eq :=
  (order_trans_aux x y z hx hy hz).2.1

theorem order_trans_lt_eq {x y z : Value} (hx : FloatFree x) (hy : FloatFree y) (hz : FloatFree z) :
    order x y = .lt → order y z = .eq → order x z = .lt :=
  (order_trans_aux x y z hx hy hz).2.2.1

theorem order_trans_eq_lt {x y z : Value} (hx : FloatFree x) (hy : FloatFree y) (hz : FloatFree z) :
    order x y = .eq → order y z = .lt → order x z = .lt :=
  (order_trans_aux x y z hx hy hz).2.2.2

/-- `Value.order` is a full total preorder (`StrictWeakCmp`) on the `FloatFree` subtype. -/
theorem strictWeakCmp_order_floatFree :
    StrictWeakCmp (fun a b : { v : Value // FloatFree v } => order a.1 b.1) where
  refl x := order_refl x.2
  swap x y := order_swap x.2 y.2
  trans_lt x y z := order_trans_lt x.2 y.2 z.2
  trans_eq x y z := order_trans_eq x.2 y.2 z.2
  trans_lt_eq x y z := order_trans_lt_eq x.2 y.2 z.2
  trans_eq_lt x y z := order_trans_eq_lt x.2 y.2 z.2

/-! ## 6. Three-Valued Equality (`Value.eq3`) -/

@[simp] theorem eq3_null_left (x : Value) : eq3 .null x = none := by
  cases x <;> simp [eq3]

@[simp] theorem eq3_null_right (x : Value) : eq3 x .null = none := by
  cases x <;> simp [eq3]

theorem ofTruth_eq3_null_left (x : Value) : ofTruth (eq3 .null x) = .null := by
  rw [eq3_null_left]; rfl

theorem ofTruth_eq3_null_right (x : Value) : ofTruth (eq3 x .null) = .null := by
  rw [eq3_null_right]; rfl

theorem eq3_nan_non_null {f : Float} (hf : f.isNaN = true) {x : Value} (hx : x ≠ .null) :
    eq3 (.float f) x = some false := by
  cases x with
  | null => exact absurd rfl hx
  | int i => simp [eq3, isNumber, cmpNum, cmpIntFloat, hf, Option.orElse]
  | float g => simp [eq3, isNumber, cmpNum, cmpFloat, hf, Option.orElse]
  | bool _ | string _ | list _ | map _ | node _ | rel _ | path _ _
  | date _ | localTime _ | time _ | localDateTime _ | dateTime _ | duration _ =>
    simp [eq3, isNumber]

theorem eq3_non_null_nan {x : Value} (hx : x ≠ .null) {f : Float} (hf : f.isNaN = true) :
    eq3 x (.float f) = some false := by
  cases x with
  | null => exact absurd rfl hx
  | int i => simp [eq3, isNumber, cmpNum, cmpIntFloat, hf, Option.orElse]
  | float g => simp [eq3, isNumber, cmpNum, cmpFloat, hf, Option.orElse]
  | bool _ | string _ | list _ | map _ | node _ | rel _ | path _ _
  | date _ | localTime _ | time _ | localDateTime _ | dateTime _ | duration _ =>
    simp [eq3, isNumber]

/-- Mixed `int`/`float` equality is unconditionally symmetric. -/
theorem eq3_int_float_comm (i : Int) (f : Float) :
    eq3 (.int i) (.float f) = eq3 (.float f) (.int i) := by
  simp only [eq3, isNumber, cmpNum, Bool.and_self]
  cases cmpIntFloat i f with
  | none => rfl
  | some o => cases o <;> rfl

private theorem eqList_cons_eq_and3 (x y : Value) (xs ys : List Value) :
    eqList (x :: xs) (y :: ys) = and3 (eq3 x y) (eqList xs ys) := by
  simp only [eqList]
  cases eq3 x y with
  | none => cases eqList xs ys with
    | none => rfl
    | some b => cases b <;> rfl
  | some a => cases a <;> cases eqList xs ys with
    | none => rfl
    | some b => cases b <;> rfl

private theorem eqMap_cons_eq_and3 (k : String) (v : Value) (rest ys all : List (String × Value)) :
    eqMap ((k, v) :: rest) ys all =
      match ys.find? (·.1 == k) with
      | none => some false
      | some (_, w) => and3 (eq3 v w) (eqMap rest ys (all.filter (·.1 != k))) := by
  rw [eqMap]
  cases ys.find? (·.1 == k) with
  | none => rfl
  | some p =>
    cases p with | mk k' w =>
    dsimp only
    cases eq3 v w with
    | none => cases eqMap rest ys (all.filter (·.1 != k)) with
      | none => rfl
      | some b => cases b <;> rfl
    | some a => cases a <;> cases eqMap rest ys (all.filter (·.1 != k)) with
      | none => rfl
      | some b => cases b <;> rfl

private theorem eqMap_eq_true_iff : ∀ (xs ys all : List (String × Value)),
    eqMap xs ys all = some true ↔
      (∀ p ∈ all, p.1 ∈ xs.map Prod.fst) ∧
      (∀ p ∈ xs, ∃ w, ys.find? (·.1 == p.1) = some (p.1, w) ∧ eq3 p.2 w = some true)
  | [], ys, all => by
    simp only [eqMap, List.map_nil, List.not_mem_nil, imp_false, false_implies, implies_true, and_true]
    cases all with
    | nil => simp
    | cons p rest =>
      constructor
      · intro h; cases h
      · intro h; exact absurd (h p (List.mem_cons_self ..)) (by simp)
  | (k, v) :: rest, ys, all => by
    rw [eqMap_cons_eq_and3]
    cases hf : ys.find? (·.1 == k) with
    | none =>
      constructor
      · intro h; cases h
      · intro ⟨_, hall⟩
        obtain ⟨w, hw, _⟩ := hall (k, v) (List.mem_cons_self ..)
        rw [hf] at hw; cases hw
    | some p =>
      cases p with | mk k' w =>
      have hk' : k' = k := (find?_eq_some_imp hf).2
      subst k'
      rw [and3_eq_true_iff, eqMap_eq_true_iff rest ys (all.filter (·.1 != k))]
      constructor
      · rintro ⟨hv, hall, hrest⟩
        refine ⟨?_, ?_⟩
        · intro q hq
          rw [List.map_cons, List.mem_cons]
          by_cases hqk : q.1 = k
          · exact Or.inl hqk
          · refine Or.inr (hall q ?_)
            rw [List.mem_filter]
            exact ⟨hq, bne_iff_ne.mpr hqk⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact ⟨w, hf, hv⟩
          · exact hrest q hqr
      · rintro ⟨hall, hallxs⟩
        obtain ⟨w', hw', hvw'⟩ := hallxs (k, v) (List.mem_cons_self ..)
        rw [hf] at hw'
        injection hw' with hpair
        injection hpair with _ hww'
        subst hww'
        refine ⟨hvw', ?_, fun q hq => hallxs q (List.mem_cons_of_mem _ hq)⟩
        intro q hq
        rw [List.mem_filter] at hq
        have hqk : q.1 ≠ k := bne_iff_ne.mp hq.2
        have hmem := hall q hq.1
        rw [List.map_cons, List.mem_cons] at hmem
        exact hmem.resolve_left hqk

private theorem eqMap_eq_false_iff : ∀ (xs ys all : List (String × Value)),
    eqMap xs ys all = some false ↔
      (∃ p ∈ all, p.1 ∉ xs.map Prod.fst) ∨
      (∃ p ∈ xs, ys.find? (·.1 == p.1) = none ∨
        ∃ w, ys.find? (·.1 == p.1) = some (p.1, w) ∧ eq3 p.2 w = some false)
  | [], ys, all => by
    simp only [eqMap, List.map_nil, List.not_mem_nil, not_false_eq_true, and_true,
      false_and, exists_false, or_false]
    cases all with
    | nil => simp
    | cons p rest => simp
  | (k, v) :: rest, ys, all => by
    rw [eqMap_cons_eq_and3]
    cases hf : ys.find? (·.1 == k) with
    | none =>
      simp only [true_iff]
      exact Or.inr ⟨(k, v), List.mem_cons_self .., Or.inl hf⟩
    | some p =>
      cases p with | mk k' w =>
      have hk' : k' = k := (find?_eq_some_imp hf).2
      subst k'
      rw [and3_eq_false_iff, eqMap_eq_false_iff rest ys (all.filter (·.1 != k))]
      constructor
      · rintro (hv | ⟨q, hq, hqnot⟩ | ⟨q, hq, hqf⟩)
        · exact Or.inr ⟨(k, v), List.mem_cons_self .., Or.inr ⟨w, hf, hv⟩⟩
        · rw [List.mem_filter] at hq
          refine Or.inl ⟨q, hq.1, ?_⟩
          rw [List.map_cons, List.mem_cons, not_or]
          exact ⟨bne_iff_ne.mp hq.2, hqnot⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqf⟩
      · rintro (⟨q, hq, hqnot⟩ | ⟨q, hq, hqf⟩)
        · rw [List.map_cons, List.mem_cons, not_or] at hqnot
          refine Or.inr (Or.inl ⟨q, ?_, hqnot.2⟩)
          rw [List.mem_filter]
          exact ⟨hq, bne_iff_ne.mpr hqnot.1⟩
        · rcases List.mem_cons.mp hq with rfl | hqr
          · rcases hqf with hnone | ⟨w', hw', hvw'⟩
            · rw [hf] at hnone; cases hnone
            · rw [hf] at hw'
              injection hw' with hpair
              injection hpair with _ hww'
              subst hww'
              exact Or.inl hvw'
          · exact Or.inr (Or.inr ⟨q, hqr, hqf⟩)

theorem eq3_symm : ∀ {x y : Value}, FloatFree x → FloatFree y → UniqueKeys x → UniqueKeys y →
    eq3 x y = eq3 y x := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy ux uy
    cases x <;> cases y
    all_goals try rfl
    all_goals try (simp [FloatFree] at hx hy; done)
    all_goals try (simp [eq3, isNumber]; done)
    · simp [eq3, Bool.beq_comm]
    · rename_i a b
      simp only [eq3, isNumber, cmpNum, Bool.and_self, Option.map_some, Option.orElse]
      congr 1
      rw [strictWeakCmp_int.swap a b]
      cases compare a b <;> rfl
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [UniqueKeys] at ux uy
      simp only [eq3]
      by_cases hlen : xs.length = ys.length
      · simp only [hlen, beq_self_eq_true, ↓reduceIte]
        have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) →
            (∀ b ∈ bs, FloatFree b) → (∀ b ∈ bs, UniqueKeys b) →
            eqList as bs = eqList bs as := by
          intro as
          induction as with
          | nil => intro bs _ _ _; cases bs <;> simp [eqList]
          | cons a as' iha =>
            intro bs hsub hbs ubs
            cases bs with
            | nil => simp [eqList]
            | cons b bs' =>
              have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
              rw [eqList_cons_eq_and3, eqList_cons_eq_and3]
              rw [ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..))
                    (ux a hax) (ubs b (List.mem_cons_self ..)),
                iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                    (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
                    (fun z hz => ubs z (List.mem_cons_of_mem _ hz))]
        exact hlist xs ys (fun _ h => h) hy uy
      · simp [beq_false_of_ne hlen, beq_false_of_ne (Ne.symm hlen)]
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [UniqueKeys] at ux uy
      obtain ⟨hndx, hux⟩ := ux
      obtain ⟨hndy, huy⟩ := uy
      simp only [eq3]
      apply truth_ext
      · rw [eqMap_eq_true_iff, eqMap_eq_true_iff]
        constructor
        · rintro ⟨hyin, hxin⟩
          refine ⟨fun p hp => ?_, fun q hq => ?_⟩
          · obtain ⟨w, hw, _⟩ := hxin p hp
            exact List.mem_map.mpr ⟨(p.1, w), (find?_eq_some_imp hw).1, rfl⟩
          · have hqkey : q.1 ∈ xs.map Prod.fst := hyin q hq
            obtain ⟨p, hpx, hpk⟩ := List.mem_map.mp hqkey
            obtain ⟨w, hw, hpw⟩ := hxin p hpx
            have hqw : (p.1, w) ∈ ys := (find?_eq_some_imp hw).1
            have hqeq : q = (p.1, w) := by
              have h1 := (find?_eq_some_iff_mem_of_nodup hndy).mpr ⟨hq, rfl⟩
              have h2 := (find?_eq_some_iff_mem_of_nodup hndy).mpr ⟨hqw, hpk⟩
              rw [h1] at h2; injection h2
            cases p with | mk pk pv =>
            dsimp only at hpk
            subst hpk
            refine ⟨pv, (find?_eq_some_iff_mem_of_nodup hndx).mpr ⟨hpx, rfl⟩, ?_⟩
            rw [hqeq, ← ih pv (map_val_sizeOf_lt hpx) (hx (q.1, pv) hpx) (hy (q.1, w) hqw)
              (hux (q.1, pv) hpx) (huy (q.1, w) hqw)]
            exact hpw
        · rintro ⟨hxin, hyin⟩
          refine ⟨fun q hq => ?_, fun p hp => ?_⟩
          · obtain ⟨v, hv, _⟩ := hyin q hq
            exact List.mem_map.mpr ⟨(q.1, v), (find?_eq_some_imp hv).1, rfl⟩
          · have hpkey : p.1 ∈ ys.map Prod.fst := hxin p hp
            obtain ⟨q, hqy, hqk⟩ := List.mem_map.mp hpkey
            obtain ⟨v, hv, hqv⟩ := hyin q hqy
            have hpv : (q.1, v) ∈ xs := (find?_eq_some_imp hv).1
            have hpeq : p = (q.1, v) := by
              have h1 := (find?_eq_some_iff_mem_of_nodup hndx).mpr ⟨hp, rfl⟩
              have h2 := (find?_eq_some_iff_mem_of_nodup hndx).mpr ⟨hpv, hqk⟩
              rw [h1] at h2; injection h2
            cases q with | mk qk qv =>
            dsimp only at hqk
            subst hqk
            refine ⟨qv, (find?_eq_some_iff_mem_of_nodup hndy).mpr ⟨hqy, rfl⟩, ?_⟩
            rw [hpeq, ih v (map_val_sizeOf_lt hpv) (hx (p.1, v) hpv) (hy (p.1, qv) hqy)
              (hux (p.1, v) hpv) (huy (p.1, qv) hqy)]
            exact hqv
      · rw [eqMap_eq_false_iff, eqMap_eq_false_iff]
        constructor
        · rintro (⟨q, hqy, hqnot⟩ | ⟨p, hpx, hnone | ⟨w, hw, hpw⟩⟩)
          · exact Or.inr ⟨q, hqy, Or.inl ((find?_eq_none_iff_not_mem_keys).mpr hqnot)⟩
          · exact Or.inl ⟨p, hpx, (find?_eq_none_iff_not_mem_keys).mp hnone⟩
          · have hmem : (p.1, w) ∈ ys := (find?_eq_some_imp hw).1
            refine Or.inr ⟨(p.1, w), hmem, Or.inr ⟨p.2,
              (find?_eq_some_iff_mem_of_nodup hndx).mpr ⟨hpx, rfl⟩, ?_⟩⟩
            rw [← ih p.2 (map_val_sizeOf_lt hpx) (hx p hpx) (hy (p.1, w) hmem)
              (hux p hpx) (huy (p.1, w) hmem)]
            exact hpw
        · rintro (⟨p, hpx, hpnot⟩ | ⟨q, hqy, hnone | ⟨v, hv, hqv⟩⟩)
          · exact Or.inr ⟨p, hpx, Or.inl ((find?_eq_none_iff_not_mem_keys).mpr hpnot)⟩
          · exact Or.inl ⟨q, hqy, (find?_eq_none_iff_not_mem_keys).mp hnone⟩
          · have hmem : (q.1, v) ∈ xs := (find?_eq_some_imp hv).1
            refine Or.inr ⟨(q.1, v), hmem, Or.inr ⟨q.2,
              (find?_eq_some_iff_mem_of_nodup hndy).mpr ⟨hqy, rfl⟩, ?_⟩⟩
            rw [ih v (map_val_sizeOf_lt hmem) (hx (q.1, v) hmem) (hy q hqy)
              (hux (q.1, v) hmem) (huy q hqy)]
            exact hqv
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · rename_i s₁ t₁ s₂ t₂
      simp only [eq3]
      congr 1
      by_cases hs : s₁ = s₂ <;> by_cases ht : t₁ = t₂
      · subst hs; subst ht; simp
      · subst hs; simp [beq_false_of_ne ht, beq_false_of_ne (Ne.symm ht)]
      · subst ht; simp [beq_false_of_ne hs, beq_false_of_ne (Ne.symm hs)]
      · simp [beq_false_of_ne hs, beq_false_of_ne (Ne.symm hs)]
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · rename_i a b
      simp only [eq3]
      congr 1
      rw [strictWeakCmp_cmpDateTime.swap a b]
      cases Temporal.cmpDateTime a b <;> rfl
    · rename_i a b
      simp only [eq3]
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

/-- Counterexample: `UniqueKeys` is genuinely required for `eq3` symmetry on maps. -/
theorem eq3_map_not_symm_dup_keys :
    eq3 (.map [("a", .int 1), ("a", .int 2)]) (.map [("a", .int 1)]) = some false ∧
    eq3 (.map [("a", .int 1)]) (.map [("a", .int 1), ("a", .int 2)]) = some true := by
  simp [eq3, eqMap, isNumber, cmpNum, Option.orElse]
  decide

/-! ## 7. Equivalence (`Value.equiv`) & Consistency with `eq3` and `order` -/

@[simp] theorem equiv_null_null : equiv .null .null = true := rfl

theorem equiv_null_left_iff (x : Value) : equiv .null x = true ↔ x = .null := by
  cases x <;> simp [equiv, eq3]

theorem equiv_null_right_iff (x : Value) : equiv x .null = true ↔ x = .null := by
  cases x <;> simp [equiv, eq3]

theorem equiv_nan_nan {a b : Float} (ha : a.isNaN = true) (hb : b.isNaN = true) :
    equiv (.float a) (.float b) = true := by
  simp [equiv, ha, hb]

/-- Mixed `int`/`float` equivalence is unconditionally symmetric. -/
theorem equiv_int_float_comm (i : Int) (f : Float) :
    equiv (.int i) (.float f) = equiv (.float f) (.int i) := by
  simp [equiv, eq3_int_float_comm]

/-- `cmpIntFloat i f = some .eq` uniquely determines the integer `i` from `f`,
even with opaque `Float`. -/
theorem cmpIntFloat_eq_unique {i j : Int} {f : Float}
    (hi : cmpIntFloat i f = some .eq) (hj : cmpIntFloat j f = some .eq) : i = j := by
  unfold cmpIntFloat at hi hj
  by_cases hnan : f.isNaN = true
  · simp [hnan] at hi
  · by_cases hpinf : (f == Value.posInf) = true
    · simp [hnan, hpinf] at hi
    · by_cases hninf : (f == -Value.posInf) = true
      · simp [hnan, hpinf, hninf] at hi
      · simp only [hnan, hpinf, hninf, ↓reduceIte] at hi hj
        generalize (if f.floor < 0 then -((-f.floor).toUInt64.toNat : Int)
          else (f.floor.toUInt64.toNat : Int)) = n at hi hj
        by_cases hi1 : i < n
        · simp [hi1] at hi
        · by_cases hi2 : i > n
          · simp [hi1, hi2] at hi
          · by_cases hj1 : j < n
            · simp [hj1] at hj
            · by_cases hj2 : j > n
              · simp [hj1, hj2] at hj
              · omega

/-- Unconditional `int`-`float`-`int` transitivity of `Value.equiv`. -/
theorem equiv_int_float_int_trans {i j : Int} {f : Float}
    (h1 : equiv (.int i) (.float f) = true) (h2 : equiv (.float f) (.int j) = true) :
    equiv (.int i) (.int j) = true ∧ i = j := by
  rw [← equiv_int_float_comm] at h2
  simp only [equiv, eq3, isNumber, cmpNum, Bool.and_self, beq_iff_eq] at h1 h2
  have h1' : cmpIntFloat i f = some .eq := by
    cases hc : cmpIntFloat i f with
    | none => simp [hc, Option.orElse] at h1
    | some o => cases o <;> simp [hc, Option.orElse] at h1 ⊢
  have h2' : cmpIntFloat j f = some .eq := by
    cases hc : cmpIntFloat j f with
    | none => simp [hc, Option.orElse] at h2
    | some o => cases o <;> simp [hc, Option.orElse] at h2 ⊢
  have hij : i = j := cmpIntFloat_eq_unique h1' h2'
  subst hij
  exact ⟨by simp [equiv, eq3, isNumber, cmpNum, strictWeakCmp_int.refl, Option.orElse], rfl⟩

/-- Unconditional compatibility of `equiv` and `order` on mixed `int`/`float`. -/
theorem equiv_int_float_order_eq {i : Int} {f : Float} (h : equiv (.int i) (.float f) = true) :
    order (.int i) (.float f) = .eq := by
  simp only [equiv, eq3, isNumber, cmpNum, Bool.and_self, beq_iff_eq] at h
  have hc : cmpIntFloat i f = some .eq := by
    cases h' : cmpIntFloat i f with
    | none => simp [h', Option.orElse] at h
    | some o => cases o <;> simp [h', Option.orElse] at h ⊢
  have hnan : f.isNaN = false := by
    cases hn : f.isNaN
    · rfl
    · simp [cmpIntFloat, hn] at hc
  simp [order, rank, isNumber, orderNum, cmpNum, hnan, hc]

theorem equiv_float_int_order_eq {f : Float} {i : Int} (h : equiv (.float f) (.int i) = true) :
    order (.float f) (.int i) = .eq := by
  rw [order_int_float_swap, equiv_int_float_order_eq ((equiv_int_float_comm i f).trans h)]
  rfl

private theorem equivEntries_eq_true_iff : ∀ (xs ys : List (String × Value)),
    equivEntries xs ys = true ↔
      ∀ p ∈ xs, ∃ w, ys.find? (·.1 == p.1) = some (p.1, w) ∧ equiv p.2 w = true
  | [], _ => by simp [equivEntries]
  | (k, v) :: rest, ys => by
    simp only [equivEntries]
    cases hf : ys.find? (·.1 == k) with
    | none =>
      constructor
      · intro h; cases h
      · intro hall
        obtain ⟨w, hw, _⟩ := hall (k, v) (List.mem_cons_self ..)
        rw [hf] at hw; cases hw
    | some p =>
      cases p with | mk k' w =>
      have hk' : k' = k := (find?_eq_some_imp hf).2
      subst k'
      rw [Bool.and_eq_true, equivEntries_eq_true_iff rest ys]
      constructor
      · rintro ⟨hv, hrest⟩ q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact ⟨w, hf, hv⟩
        · exact hrest q hqr
      · intro hall
        obtain ⟨w', hw', hvw'⟩ := hall (k, v) (List.mem_cons_self ..)
        rw [hf] at hw'
        injection hw' with hpair
        injection hpair with _ hww'
        subst hww'
        exact ⟨hvw', fun q hq => hall q (List.mem_cons_of_mem _ hq)⟩

theorem equiv_refl : ∀ {x : Value}, FloatFree x → UniqueKeys x → equiv x x = true := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro hx ux
    cases x with
    | null => rfl
    | bool b => simp [equiv, eq3]
    | int i => simp [equiv, eq3, isNumber, cmpNum, strictWeakCmp_int.refl, Option.orElse]
    | float _ => simp [FloatFree] at hx
    | string s => simp [equiv, eq3]
    | node n => simp [equiv, eq3]
    | rel n => simp [equiv, eq3]
    | path s t => simp [equiv, eq3]
    | date d => simp [equiv, eq3]
    | localTime t => simp [equiv, eq3]
    | time t => simp [equiv, eq3]
    | localDateTime dt => simp [equiv, eq3]
    | dateTime dt => simp [equiv, eq3, strictWeakCmp_cmpDateTime.refl]
    | duration d => simp [equiv, eq3]
    | list xs =>
      simp only [FloatFree] at hx
      simp only [UniqueKeys] at ux
      simp only [equiv]
      have hlist : ∀ ys : List Value, (∀ y ∈ ys, y ∈ xs) → equivList ys ys = true := by
        intro ys hmem
        induction ys with
        | nil => rfl
        | cons y ys' ihy =>
          have hyxs : y ∈ xs := hmem y (List.mem_cons_self ..)
          simp only [equivList, Bool.and_eq_true]
          exact ⟨ih y (list_sizeOf_lt hyxs) (hx y hyxs) (ux y hyxs),
            ihy (fun z hz => hmem z (List.mem_cons_of_mem _ hz))⟩
      exact hlist xs (fun _ h => h)
    | map entries =>
      simp only [FloatFree] at hx
      simp only [UniqueKeys] at ux
      obtain ⟨hnd, hux⟩ := ux
      simp only [equiv, beq_self_eq_true, Bool.true_and, equivEntries_eq_true_iff]
      intro p hp
      exact ⟨p.2, (find?_eq_some_iff_mem_of_nodup hnd).mpr ⟨hp, rfl⟩,
        ih p.2 (map_val_sizeOf_lt hp) (hx p hp) (hux p hp)⟩

theorem equiv_symm : ∀ {x y : Value}, FloatFree x → FloatFree y →
    UniqueKeys x → UniqueKeys y → equiv x y = equiv y x := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy ux uy
    cases x <;> cases y
    all_goals try rfl
    all_goals try (simp [FloatFree] at hx hy; done)
    all_goals try (simp only [equiv]; rw [eq3_symm hx hy ux uy]; done)
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [UniqueKeys] at ux uy
      simp only [equiv]
      have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) →
          (∀ b ∈ bs, FloatFree b) → (∀ b ∈ bs, UniqueKeys b) →
          equivList as bs = equivList bs as := by
        intro as
        induction as with
        | nil => intro bs _ _ _; cases bs <;> rfl
        | cons a as' iha =>
          intro bs hsub hbs ubs
          cases bs with
          | nil => rfl
          | cons b bs' =>
            have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
            simp only [equivList]
            rw [ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..))
                  (ux a hax) (ubs b (List.mem_cons_self ..)),
              iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
                  (fun z hz => ubs z (List.mem_cons_of_mem _ hz))]
      exact hlist xs ys (fun _ h => h) hy uy
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [UniqueKeys] at ux uy
      obtain ⟨hndx, hux⟩ := ux
      obtain ⟨hndy, huy⟩ := uy
      apply Bool.eq_iff_iff.mpr
      simp only [equiv, Bool.and_eq_true, beq_iff_eq, equivEntries_eq_true_iff]
      constructor
      · rintro ⟨hlen, hxy⟩
        have hsub : ∀ k ∈ xs.map Prod.fst, k ∈ ys.map Prod.fst := by
          intro k hk
          obtain ⟨p, hpx, rfl⟩ := List.mem_map.mp hk
          obtain ⟨w, hw, _⟩ := hxy p hpx
          exact List.mem_map.mpr ⟨(p.1, w), (find?_eq_some_imp hw).1, rfl⟩
        have hlenm : (xs.map Prod.fst).length = (ys.map Prod.fst).length := by simp [hlen]
        have hsub' := nodup_subset_symm_of_length_eq hndx hlenm hsub
        refine ⟨hlen.symm, fun q hqy => ?_⟩
        have hqk : q.1 ∈ xs.map Prod.fst := hsub' q.1 (List.mem_map.mpr ⟨q, hqy, rfl⟩)
        obtain ⟨p, hpx, hpk⟩ := List.mem_map.mp hqk
        obtain ⟨w, hw, hpw⟩ := hxy p hpx
        have hqw : (p.1, w) ∈ ys := (find?_eq_some_imp hw).1
        have hqeq : q = (p.1, w) := by
          have h1 := (find?_eq_some_iff_mem_of_nodup hndy).mpr ⟨hqy, rfl⟩
          have h2 := (find?_eq_some_iff_mem_of_nodup hndy).mpr ⟨hqw, hpk⟩
          rw [h1] at h2; injection h2
        cases p with | mk pk pv =>
        dsimp only at hpk
        subst hpk
        refine ⟨pv, (find?_eq_some_iff_mem_of_nodup hndx).mpr ⟨hpx, rfl⟩, ?_⟩
        rw [hqeq, ← ih pv (map_val_sizeOf_lt hpx) (hx (q.1, pv) hpx) (hy (q.1, w) hqw)
          (hux (q.1, pv) hpx) (huy (q.1, w) hqw)]
        exact hpw
      · rintro ⟨hlen, hyx⟩
        have hsub : ∀ k ∈ ys.map Prod.fst, k ∈ xs.map Prod.fst := by
          intro k hk
          obtain ⟨q, hqy, rfl⟩ := List.mem_map.mp hk
          obtain ⟨v, hv, _⟩ := hyx q hqy
          exact List.mem_map.mpr ⟨(q.1, v), (find?_eq_some_imp hv).1, rfl⟩
        have hlenm : (ys.map Prod.fst).length = (xs.map Prod.fst).length := by simp [hlen]
        have hsub' := nodup_subset_symm_of_length_eq hndy hlenm hsub
        refine ⟨hlen.symm, fun p hpx => ?_⟩
        have hpk : p.1 ∈ ys.map Prod.fst := hsub' p.1 (List.mem_map.mpr ⟨p, hpx, rfl⟩)
        obtain ⟨q, hqy, hqk⟩ := List.mem_map.mp hpk
        obtain ⟨v, hv, hqv⟩ := hyx q hqy
        have hpv : (q.1, v) ∈ xs := (find?_eq_some_imp hv).1
        have hpeq : p = (q.1, v) := by
          have h1 := (find?_eq_some_iff_mem_of_nodup hndx).mpr ⟨hpx, rfl⟩
          have h2 := (find?_eq_some_iff_mem_of_nodup hndx).mpr ⟨hpv, hqk⟩
          rw [h1] at h2; injection h2
        cases q with | mk qk qv =>
        dsimp only at hqk
        subst hqk
        refine ⟨qv, (find?_eq_some_iff_mem_of_nodup hndy).mpr ⟨hqy, rfl⟩, ?_⟩
        rw [hpeq, ih v (map_val_sizeOf_lt hpv) (hx (p.1, v) hpv) (hy (p.1, qv) hqy)
          (hux (p.1, v) hpv) (huy (p.1, qv) hqy)]
        exact hqv

theorem equiv_trans : ∀ {x y z : Value},
    FloatFree x → FloatFree y → FloatFree z →
    UniqueKeys x → UniqueKeys y → UniqueKeys z →
    equiv x y = true → equiv y z = true → equiv x z = true := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y z hx hy hz ux uy uz hxy hyz
    cases x <;> cases y <;> simp only [FloatFree, equiv, eq3, isNumber] at hx hy hxy <;>
      try (first | exact False.elim hx | exact False.elim hy | contradiction | simp at hxy)
    all_goals cases z <;> simp only [FloatFree, equiv, eq3, isNumber] at hz hyz ⊢ <;>
      try (first | exact False.elim hz | contradiction | simp at hyz)
    all_goals try (simp_all; done)
    · rename_i a b c
      simp only [cmpNum, Option.orElse, Option.map_some, Bool.and_self, beq_iff_eq, Option.some.injEq] at hxy hyz ⊢
      have hab : compare a b = .eq := by cases hc : compare a b <;> simp_all
      have hbc : compare b c = .eq := by cases hc : compare b c <;> simp_all
      simp [strictWeakCmp_int.trans_eq a b c hab hbc]
    · rename_i xs ys zs
      simp only [UniqueKeys] at ux uy uz
      have hlist : ∀ as bs cs : List Value, (∀ a ∈ as, a ∈ xs) →
          (∀ b ∈ bs, FloatFree b) → (∀ c ∈ cs, FloatFree c) →
          (∀ b ∈ bs, UniqueKeys b) → (∀ c ∈ cs, UniqueKeys c) →
          equivList as bs = true → equivList bs cs = true → equivList as cs = true := by
        intro as
        induction as with
        | nil =>
          intro bs cs _ _ _ _ _ h1 h2
          cases bs with
          | nil => cases cs with | nil => rfl | cons _ _ => simp [equivList] at h2
          | cons _ _ => simp [equivList] at h1
        | cons a as' iha =>
          intro bs cs hsub hbs hcs ubs ucs h1 h2
          cases bs with
          | nil => simp [equivList] at h1
          | cons b bs' =>
            cases cs with
            | nil => simp [equivList] at h2
            | cons c cs' =>
              have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
              simp only [equivList, Bool.and_eq_true] at h1 h2 ⊢
              exact ⟨ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..))
                  (hcs c (List.mem_cons_self ..)) (ux a hax) (ubs b (List.mem_cons_self ..))
                  (ucs c (List.mem_cons_self ..)) h1.1 h2.1,
                iha bs' cs'
                  (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
                  (fun w hw => hbs w (List.mem_cons_of_mem _ hw))
                  (fun w hw => hcs w (List.mem_cons_of_mem _ hw))
                  (fun w hw => ubs w (List.mem_cons_of_mem _ hw))
                  (fun w hw => ucs w (List.mem_cons_of_mem _ hw))
                  h1.2 h2.2⟩
      exact hlist xs ys zs (fun _ h => h) hy hz uy uz hxy hyz
    · rename_i xs ys zs
      simp only [UniqueKeys] at ux uy uz
      obtain ⟨_, hux⟩ := ux
      obtain ⟨_, huy⟩ := uy
      obtain ⟨_, huz⟩ := uz
      simp only [Bool.and_eq_true, beq_iff_eq, equivEntries_eq_true_iff] at hxy hyz ⊢
      refine ⟨hxy.1.trans hyz.1, fun p hpx => ?_⟩
      obtain ⟨v, hv, hpv⟩ := hxy.2 p hpx
      have hvy : (p.1, v) ∈ ys := (find?_eq_some_imp hv).1
      obtain ⟨w, hw, hvw⟩ := hyz.2 (p.1, v) hvy
      have hwz : (p.1, w) ∈ zs := (find?_eq_some_imp hw).1
      exact ⟨w, hw, ih p.2 (map_val_sizeOf_lt hpx) (hx p hpx) (hy (p.1, v) hvy) (hz (p.1, w) hwz)
        (hux p hpx) (huy (p.1, v) hvy) (huz (p.1, w) hwz) hpv hvw⟩
    · rename_i a b c
      simp only [beq_iff_eq, Option.some.injEq] at hxy hyz ⊢
      exact strictWeakCmp_cmpDateTime.trans_eq a b c hxy hyz

/-- Counterexamples: `UniqueKeys` is required for both reflexivity and symmetry of `equiv`. -/
theorem equiv_map_not_refl_dup_keys :
    equiv (.map [("a", .int 1), ("a", .int 2)]) (.map [("a", .int 1), ("a", .int 2)]) = false := by
  simp [equiv, equivEntries, eq3, isNumber, cmpNum, Option.orElse]
  decide

theorem equiv_map_not_symm_dup_keys :
    equiv (.map [("a", .int 1), ("a", .int 1)]) (.map [("a", .int 1), ("b", .int 2)]) = true ∧
    equiv (.map [("a", .int 1), ("b", .int 2)]) (.map [("a", .int 1), ("a", .int 1)]) = false := by
  simp [equiv, equivEntries, eq3, isNumber, cmpNum, Option.orElse]
  decide

/-- On `FloatFree ∧ NullFree ∧ UniqueKeys`, three-valued equality never returns `none`
and coincides exactly with `Value.equiv`. -/
theorem eq3_eq_some_equiv : ∀ {x y : Value},
    FloatFree x → FloatFree y → NullFree x → NullFree y → UniqueKeys x → UniqueKeys y →
    eq3 x y = some (equiv x y) := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy nx ny ux uy
    cases x <;> cases y
    all_goals try (simp [FloatFree, NullFree] at hx hy nx ny; done)
    all_goals try (simp [equiv, eq3, isNumber]; done)
    · rename_i a b
      simp only [equiv, eq3, isNumber, cmpNum, Bool.and_self, Option.map_some, Option.orElse]
      cases compare a b <;> rfl
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [NullFree] at nx ny
      simp only [UniqueKeys] at ux uy
      simp only [equiv, eq3]
      by_cases hlen : xs.length = ys.length
      · simp only [hlen, beq_self_eq_true, ↓reduceIte]
        have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) →
            (∀ b ∈ bs, FloatFree b) → (∀ b ∈ bs, NullFree b) → (∀ b ∈ bs, UniqueKeys b) →
            eqList as bs = some (equivList as bs) := by
          intro as
          induction as with
          | nil => intro bs _ _ _ _; cases bs <;> simp [eqList, equivList]
          | cons a as' iha =>
            intro bs hsub hbs nbs ubs
            cases bs with
            | nil => simp [eqList, equivList]
            | cons b bs' =>
              have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
              rw [eqList_cons_eq_and3, equivList]
              rw [ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..))
                    (nx a hax) (nbs b (List.mem_cons_self ..))
                    (ux a hax) (ubs b (List.mem_cons_self ..)),
                iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                    (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
                    (fun z hz => nbs z (List.mem_cons_of_mem _ hz))
                    (fun z hz => ubs z (List.mem_cons_of_mem _ hz)),
                and3_some]
        exact hlist xs ys (fun _ h => h) hy ny uy
      · simp only [beq_false_of_ne hlen]
        have hne : equivList xs ys = false := by
          suffices ∀ as bs : List Value, equivList as bs = true → as.length = bs.length by
            cases h : equivList xs ys
            · rfl
            · exact absurd (this xs ys h) hlen
          intro as
          induction as with
          | nil => intro bs h; cases bs <;> simp [equivList] at h ⊢
          | cons a as' iha =>
            intro bs h
            cases bs with
            | nil => simp [equivList] at h
            | cons b bs' =>
              simp only [equivList, Bool.and_eq_true] at h
              simp [iha bs' h.2]
        simp [hne]
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [NullFree] at nx ny
      simp only [UniqueKeys] at ux uy
      obtain ⟨hndx, hux⟩ := ux
      obtain ⟨hndy, huy⟩ := uy
      simp only [equiv, eq3]
      apply truth_ext
      · rw [eqMap_eq_true_iff]
        simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq, equivEntries_eq_true_iff]
        constructor
        · rintro ⟨hyin, hxin⟩
          have hkeyiff : ∀ k, k ∈ xs.map Prod.fst ↔ k ∈ ys.map Prod.fst := by
            intro k
            constructor
            · intro hk
              obtain ⟨p, hpx, rfl⟩ := List.mem_map.mp hk
              obtain ⟨w, hw, _⟩ := hxin p hpx
              exact List.mem_map.mpr ⟨(p.1, w), (find?_eq_some_imp hw).1, rfl⟩
            · intro hk
              obtain ⟨q, hqy, rfl⟩ := List.mem_map.mp hk
              exact hyin q hqy
          have hlen : xs.length = ys.length := by
            have := nodup_length_eq_of_mem_iff hndx hndy hkeyiff
            simpa using this
          refine ⟨hlen, fun p hpx => ?_⟩
          obtain ⟨w, hw, hpw⟩ := hxin p hpx
          have hwy : (p.1, w) ∈ ys := (find?_eq_some_imp hw).1
          rw [ih p.2 (map_val_sizeOf_lt hpx) (hx p hpx) (hy (p.1, w) hwy)
            (nx p hpx) (ny (p.1, w) hwy) (hux p hpx) (huy (p.1, w) hwy)] at hpw
          exact ⟨w, hw, Option.some.inj hpw⟩
        · rintro ⟨hlen, hxin⟩
          have hsub : ∀ k ∈ xs.map Prod.fst, k ∈ ys.map Prod.fst := by
            intro k hk
            obtain ⟨p, hpx, rfl⟩ := List.mem_map.mp hk
            obtain ⟨w, hw, _⟩ := hxin p hpx
            exact List.mem_map.mpr ⟨(p.1, w), (find?_eq_some_imp hw).1, rfl⟩
          have hsub' := nodup_subset_symm_of_length_eq hndx (by simpa using hlen) hsub
          refine ⟨fun q hqy => hsub' q.1 (List.mem_map.mpr ⟨q, hqy, rfl⟩), fun p hpx => ?_⟩
          obtain ⟨w, hw, hpw⟩ := hxin p hpx
          have hwy : (p.1, w) ∈ ys := (find?_eq_some_imp hw).1
          refine ⟨w, hw, ?_⟩
          rw [ih p.2 (map_val_sizeOf_lt hpx) (hx p hpx) (hy (p.1, w) hwy)
            (nx p hpx) (ny (p.1, w) hwy) (hux p hpx) (huy (p.1, w) hwy), hpw]
      · rw [eqMap_eq_false_iff]
        simp only [Option.some.injEq]
        rw [← Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq, equivEntries_eq_true_iff]
        constructor
        · rintro (⟨q, hqy, hqnot⟩ | ⟨p, hpx, hnone | ⟨w, hw, hpw⟩⟩) ⟨hlen, hall⟩
          · have hsub : ∀ k ∈ xs.map Prod.fst, k ∈ ys.map Prod.fst := by
              intro k hk
              obtain ⟨p, hpx, rfl⟩ := List.mem_map.mp hk
              obtain ⟨w, hw, _⟩ := hall p hpx
              exact List.mem_map.mpr ⟨(p.1, w), (find?_eq_some_imp hw).1, rfl⟩
            exact hqnot (nodup_subset_symm_of_length_eq hndx (by simpa using hlen) hsub q.1
              (List.mem_map.mpr ⟨q, hqy, rfl⟩))
          · obtain ⟨w, hw, _⟩ := hall p hpx
            rw [hnone] at hw; cases hw
          · obtain ⟨w', hw', hpw'⟩ := hall p hpx
            rw [hw] at hw'
            injection hw' with hpair
            injection hpair with _ hww'
            subst hww'
            have hwy : (p.1, w) ∈ ys := (find?_eq_some_imp hw).1
            rw [ih p.2 (map_val_sizeOf_lt hpx) (hx p hpx) (hy (p.1, w) hwy)
              (nx p hpx) (ny (p.1, w) hwy) (hux p hpx) (huy (p.1, w) hwy), hpw'] at hpw
            cases hpw
        · intro hnot
          by_cases hex : ∃ p ∈ xs, ys.find? (·.1 == p.1) = none ∨
              ∃ w, ys.find? (·.1 == p.1) = some (p.1, w) ∧ eq3 p.2 w = some false
          · exact Or.inr hex
          · have hsub : ∀ k ∈ xs.map Prod.fst, k ∈ ys.map Prod.fst := by
              intro k hk
              obtain ⟨p, hpx, rfl⟩ := List.mem_map.mp hk
              cases hf : ys.find? (·.1 == p.1) with
              | none => exact absurd ⟨p, hpx, Or.inl hf⟩ hex
              | some q =>
                have hq := find?_eq_some_imp hf
                exact List.mem_map.mpr ⟨q, hq.1, hq.2⟩
            have hall : ∀ p ∈ xs, ∃ w, ys.find? (·.1 == p.1) = some (p.1, w) ∧ equiv p.2 w = true := by
              intro p hpx
              cases hf : ys.find? (·.1 == p.1) with
              | none => exact absurd ⟨p, hpx, Or.inl hf⟩ hex
              | some q =>
                cases q with | mk k' w =>
                have hk' : k' = p.1 := (find?_eq_some_imp hf).2
                subst hk'
                have hwy : (p.1, w) ∈ ys := (find?_eq_some_imp hf).1
                have heq := ih p.2 (map_val_sizeOf_lt hpx) (hx p hpx) (hy (p.1, w) hwy)
                  (nx p hpx) (ny (p.1, w) hwy) (hux p hpx) (huy (p.1, w) hwy)
                cases hv : equiv p.2 w with
                | true => exact ⟨w, rfl, hv⟩
                | false =>
                  rw [hv] at heq
                  exact absurd ⟨p, hpx, Or.inr ⟨w, hf, heq⟩⟩ hex
            have hle : xs.length ≤ ys.length := by
              have := nodup_length_le_of_subset hndx hsub
              simpa using this
            have hlt : xs.length < ys.length := by
              by_cases heq : xs.length = ys.length
              · exact absurd ⟨heq, hall⟩ hnot
              · omega
            refine Or.inl ?_
            have : ¬(∀ q ∈ ys, q.1 ∈ xs.map Prod.fst) := by
              intro hallin
              have hsub2 : ∀ k ∈ ys.map Prod.fst, k ∈ xs.map Prod.fst := by
                intro k hk
                obtain ⟨q, hqy, rfl⟩ := List.mem_map.mp hk
                exact hallin q hqy
              have hle2 : ys.length ≤ xs.length := by
                have := nodup_length_le_of_subset hndy hsub2
                simpa using this
              omega
            exact Classical.byContradiction fun hno => this fun q hqy =>
              Classical.byContradiction fun hnotin => hno ⟨q, hqy, hnotin⟩

theorem eq3_eq_true_iff_equiv {x y : Value}
    (hx : FloatFree x) (hy : FloatFree y) (nx : NullFree x) (ny : NullFree y)
    (ux : UniqueKeys x) (uy : UniqueKeys y) :
    eq3 x y = some true ↔ equiv x y = true := by
  rw [eq3_eq_some_equiv hx hy nx ny ux uy]
  simp

theorem eq3_refl_nullFree {x : Value} (hx : FloatFree x) (nx : NullFree x) (ux : UniqueKeys x) :
    eq3 x x = some true := by
  rw [eq3_eq_some_equiv hx hx nx nx ux ux, equiv_refl hx ux]

/-- Even when values contain `null`, `eq3 x y = some true` still implies `equiv x y = true`. -/
theorem eq3_true_imp_equiv : ∀ {x y : Value},
    FloatFree x → FloatFree y → UniqueKeys x → UniqueKeys y →
    eq3 x y = some true → equiv x y = true := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy ux uy h
    cases x <;> cases y
    all_goals try (simp [FloatFree] at hx hy; done)
    all_goals try (simp [eq3] at h; done)
    all_goals try (simp [equiv, h]; done)
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [UniqueKeys] at ux uy
      simp only [equiv]
      simp only [eq3] at h
      split at h
      · have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) →
            (∀ b ∈ bs, FloatFree b) → (∀ b ∈ bs, UniqueKeys b) →
            eqList as bs = some true → equivList as bs = true := by
          intro as
          induction as with
          | nil =>
            intro bs _ _ _ h1
            cases bs with | nil => rfl | cons _ _ => simp [eqList] at h1
          | cons a as' iha =>
            intro bs hsub hbs ubs h1
            cases bs with
            | nil => simp [eqList] at h1
            | cons b bs' =>
              have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
              rw [eqList_cons_eq_and3, and3_eq_true_iff] at h1
              simp only [equivList, Bool.and_eq_true]
              exact ⟨ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..))
                  (ux a hax) (ubs b (List.mem_cons_self ..)) h1.1,
                iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
                  (fun z hz => ubs z (List.mem_cons_of_mem _ hz)) h1.2⟩
        exact hlist xs ys (fun _ h => h) hy uy h
      · cases h
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [UniqueKeys] at ux uy
      obtain ⟨hndx, hux⟩ := ux
      obtain ⟨hndy, huy⟩ := uy
      simp only [eq3, eqMap_eq_true_iff] at h
      obtain ⟨hyin, hxin⟩ := h
      have hkeyiff : ∀ k, k ∈ xs.map Prod.fst ↔ k ∈ ys.map Prod.fst := by
        intro k
        constructor
        · intro hk
          obtain ⟨p, hpx, rfl⟩ := List.mem_map.mp hk
          obtain ⟨w, hw, _⟩ := hxin p hpx
          exact List.mem_map.mpr ⟨(p.1, w), (find?_eq_some_imp hw).1, rfl⟩
        · intro hk
          obtain ⟨q, hqy, rfl⟩ := List.mem_map.mp hk
          exact hyin q hqy
      have hlen : xs.length = ys.length := by
        have := nodup_length_eq_of_mem_iff hndx hndy hkeyiff
        simpa using this
      simp only [equiv, Bool.and_eq_true, beq_iff_eq, equivEntries_eq_true_iff]
      refine ⟨hlen, fun p hpx => ?_⟩
      obtain ⟨w, hw, hpw⟩ := hxin p hpx
      have hwy : (p.1, w) ∈ ys := (find?_eq_some_imp hw).1
      exact ⟨w, hw, ih p.2 (map_val_sizeOf_lt hpx) (hx p hpx) (hy (p.1, w) hwy)
        (hux p hpx) (huy (p.1, w) hwy) hpw⟩

/-- On the core scalar/list fragment (`CoreValue`), `equiv` coincides with structural equality. -/
theorem coreValue_equiv_iff_eq : ∀ {x y : Value}, CoreValue x → CoreValue y →
    (equiv x y = true ↔ x = y) := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy
    cases x <;> cases y <;> simp [CoreValue, equiv, eq3, isNumber] at hx hy ⊢
    · rename_i a b
      simp only [cmpNum, Option.map_some, Option.orElse]
      rw [← compare_int_eq_iff a b]
      cases compare a b <;> simp
    · rename_i xs ys
      have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) → (∀ b ∈ bs, CoreValue b) →
          (equivList as bs = true ↔ as = bs) := by
        intro as
        induction as with
        | nil => intro bs _ _; cases bs <;> simp [equivList]
        | cons a as' iha =>
          intro bs hsub hbs
          cases bs with
          | nil => simp [equivList]
          | cons b bs' =>
            have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
            simp only [equivList, Bool.and_eq_true, List.cons.injEq]
            rw [ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..)),
              iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                (fun z hz => hbs z (List.mem_cons_of_mem _ hz))]
      exact hlist xs ys (fun _ h => h) hy

/-- On `CoreValue`, `order x y = .eq` also coincides with structural equality, and hence
with `equiv x y = true`. -/
theorem coreValue_order_eq_iff_eq : ∀ {x y : Value}, CoreValue x → CoreValue y →
    (order x y = .eq ↔ x = y) := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy
    by_cases hr : x.rank = y.rank
    · rcases rank_eq_cases_floatFree hx.floatFree hy.floatFree hr with
        ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
        ⟨xs, ys, rfl, rfl⟩ | ⟨xs, ys, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
        ⟨s₁, t₁, s₂, t₂, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
        ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
      all_goals try (simp [CoreValue] at hx hy; done)
      · simp [order, isNumber]
      · simp only [order, compare_nat_eq_iff, Value.bool.injEq]
        cases a <;> cases b <;> simp
      · simp [order, rank, isNumber, orderNum, cmpNum, compare_int_eq_iff]
      · simp only [order, compare_string_eq_iff, Value.string.injEq]
      · simp only [CoreValue] at hx hy
        simp only [order, Value.list.injEq]
        have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) → (∀ b ∈ bs, CoreValue b) →
            (orderList as bs = .eq ↔ as = bs) := by
          intro as
          induction as with
          | nil => intro bs _ _; cases bs <;> simp [orderList]
          | cons a as' iha =>
            intro bs hsub hbs
            cases bs with
            | nil => simp [orderList]
            | cons b bs' =>
              have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
              simp only [orderList, Ordering.then_eq_eq, List.cons.injEq]
              rw [ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..)),
                iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hbs z (List.mem_cons_of_mem _ hz))]
        exact hlist xs ys (fun _ h => h) hy
      · simp only [order, compare_nat_eq_iff, Value.node.injEq]
      · simp only [order, compare_nat_eq_iff, Value.rel.injEq]
      · simp only [order, cmpDate_eq_iff, Value.date.injEq]
      · simp only [order, orderDuration_eq_iff, Value.duration.injEq]
    · rw [order_of_rank_ne hr]
      constructor
      · intro h; exact absurd ((compare_nat_eq_iff _ _).mp h) hr
      · intro h; subst h; exact absurd rfl hr

/-- Exact compatibility between `Value.equiv` and `Value.order` on `CoreValue`. -/
theorem coreValue_order_eq_iff_equiv {x y : Value} (hx : CoreValue x) (hy : CoreValue y) :
    order x y = .eq ↔ equiv x y = true := by
  rw [coreValue_order_eq_iff_eq hx hy, coreValue_equiv_iff_eq hx hy]

/-- Compatibility on maps with identical key ordering and `CoreValue` entries. -/
theorem map_equiv_imp_order_eq {xs ys : List (String × Value)}
    (hkeys : xs.map Prod.fst = ys.map Prod.fst)
    (hnd : (ys.map Prod.fst).Nodup)
    (hxs : ∀ p ∈ xs, CoreValue p.2) (hys : ∀ q ∈ ys, CoreValue q.2)
    (heq : equiv (.map xs) (.map ys) = true) :
    order (.map xs) (.map ys) = .eq := by
  simp only [order, hkeys, strictWeakCmp_compareStrs.refl, Ordering.eq_then]
  simp only [equiv, Bool.and_eq_true, beq_iff_eq, equivEntries_eq_true_iff] at heq
  obtain ⟨_, hent⟩ := heq
  have haux : ∀ as bs : List (String × Value),
      as.map Prod.fst = bs.map Prod.fst →
      (∀ p ∈ as, CoreValue p.2) → (∀ q ∈ bs, CoreValue q.2) →
      (∀ p ∈ as, ∃ w, ys.find? (·.1 == p.1) = some (p.1, w) ∧ equiv p.2 w = true) →
      (∀ q ∈ bs, q ∈ ys) →
      orderEntries as bs = .eq := by
    intro as
    induction as with
    | nil =>
      intro bs hkm _ _ _ _
      cases bs with
      | nil => rfl
      | cons _ _ => simp at hkm
    | cons p as' iha =>
      intro bs hkm has hbs haent hbsub
      cases bs with
      | nil => simp at hkm
      | cons q bs' =>
        cases p with | mk k₁ v₁ =>
        cases q with | mk k₂ v₂ =>
        simp only [List.map_cons, List.cons.injEq] at hkm
        obtain ⟨rfl, hkmt⟩ := hkm
        obtain ⟨w, hw, hvw⟩ := haent (k₁, v₁) (List.mem_cons_self ..)
        have hqy : (k₁, v₂) ∈ ys := hbsub (k₁, v₂) (List.mem_cons_self ..)
        have hfind : ys.find? (·.1 == k₁) = some (k₁, v₂) :=
          (find?_eq_some_iff_mem_of_nodup hnd).mpr ⟨hqy, rfl⟩
        rw [hfind] at hw
        injection hw with hpair
        injection hpair with _ hwv
        subst hwv
        simp only [orderEntries, Ordering.then_eq_eq]
        exact ⟨(coreValue_order_eq_iff_equiv (has (k₁, v₁) (List.mem_cons_self ..))
            (hbs (k₁, v₂) (List.mem_cons_self ..))).mpr hvw,
          iha bs' hkmt
            (fun r hr => has r (List.mem_cons_of_mem _ hr))
            (fun r hr => hbs r (List.mem_cons_of_mem _ hr))
            (fun r hr => haent r (List.mem_cons_of_mem _ hr))
            (fun r hr => hbsub r (List.mem_cons_of_mem _ hr))⟩
  exact haux xs ys hkeys hxs hys hent (fun _ h => h)

/-- Counterexample: two `DateTime` values at the same UTC instant with different offsets
are `equiv` (and `eq3`-equal) but NOT equal under `order` (which breaks ties by offset). -/
theorem equiv_dateTime_not_order_eq :
    let dt1 : CypherDateTime := ⟨⟨2024, 1, 1⟩, ⟨12, 0, 0, 0⟩, 0, none⟩
    let dt2 : CypherDateTime := ⟨⟨2024, 1, 1⟩, ⟨13, 0, 0, 0⟩, 3600, none⟩
    equiv (.dateTime dt1) (.dateTime dt2) = true ∧
    order (.dateTime dt1) (.dateTime dt2) = .lt := by
  simp [equiv, eq3, order, Temporal.orderDateTime, Temporal.cmpDateTime,
    Temporal.dateTimeToEpochNanos, Temporal.dateToEpochDays, Temporal.localTimeToNanos]
  decide

/-- Counterexample: two maps with the same entries in different key orders are `equiv`
but NOT equal under `order`. -/
theorem equiv_map_not_order_eq :
    equiv (.map [("a", .int 1), ("b", .int 2)]) (.map [("b", .int 2), ("a", .int 1)]) = true ∧
    order (.map [("a", .int 1), ("b", .int 2)]) (.map [("b", .int 2), ("a", .int 1)]) = .lt := by
  simp [equiv, equivEntries, eq3, isNumber, cmpNum, Option.orElse, order, orderEntries,
    compareStrs]
  decide

/-! ## 8. Comparability (`cmp3`, `cmpOp`) & List Membership (`listMembership`) -/

@[simp] theorem cmp3_null_left (x : Value) : cmp3 .null x = none := by
  cases x <;> rfl

@[simp] theorem cmp3_null_right (x : Value) : cmp3 x .null = none := by
  cases x <;> rfl

/-- Mixed `int`/`float` comparability duality holds unconditionally. -/
theorem cmp3_int_float_swap (i : Int) (f : Float) :
    cmp3 (.float f) (.int i) = (cmp3 (.int i) (.float f)).map Ordering.swap := rfl

theorem cmp3_float_int_swap (f : Float) (i : Int) :
    cmp3 (.int i) (.float f) = (cmp3 (.float f) (.int i)).map Ordering.swap := by
  simp only [cmp3, cmpNum, Option.map_map]
  cases cmpIntFloat i f with
  | none => rfl
  | some o => simp [Function.comp_def, Ordering.swap_swap]

theorem cmp3_refl : ∀ {x : Value}, ComparableFree x → cmp3 x x = some .eq := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro hx
    cases x with
    | bool b => exact congrArg some (strictWeakCmp_nat.refl b.toNat)
    | int i => exact congrArg some (strictWeakCmp_int.refl i)
    | string s => exact congrArg some (strictWeakCmp_string.refl s)
    | date d => exact congrArg some (strictWeakCmp_cmpDate.refl d)
    | localTime t => exact congrArg some (strictWeakCmp_cmpLocalTime.refl t)
    | time t => exact congrArg some (strictWeakCmp_cmpTime.refl t)
    | localDateTime dt => exact congrArg some (strictWeakCmp_cmpLocalDateTime.refl dt)
    | dateTime dt => exact congrArg some (strictWeakCmp_cmpDateTime.refl dt)
    | list xs =>
      simp only [ComparableFree] at hx
      simp only [cmp3]
      have hlist : ∀ ys : List Value, (∀ y ∈ ys, y ∈ xs) → cmpList ys ys = some .eq := by
        intro ys hmem
        induction ys with
        | nil => rfl
        | cons y ys' ihy =>
          have hyxs : y ∈ xs := hmem y (List.mem_cons_self ..)
          simp only [cmpList, ih y (list_sizeOf_lt hyxs) (hx y hyxs),
            ihy (fun z hz => hmem z (List.mem_cons_of_mem _ hz))]
      exact hlist xs (fun _ h => h)
    | null | float _ | map _ | node _ | rel _ | path _ _ | duration _ =>
      simp [ComparableFree] at hx

theorem cmp3_swap : ∀ {x y : Value}, FloatFree x → FloatFree y →
    cmp3 y x = (cmp3 x y).map Ordering.swap := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y hx hy
    cases x <;> cases y
    all_goals try rfl
    all_goals try (simp [FloatFree] at hx hy; done)
    all_goals try (simp [cmp3, cmpNum]; done)
    · exact congrArg some (strictWeakCmp_nat.swap _ _)
    · exact congrArg some (strictWeakCmp_int.swap _ _)
    · exact congrArg some (strictWeakCmp_string.swap _ _)
    · rename_i xs ys
      simp only [FloatFree] at hx hy
      simp only [cmp3]
      have hlist : ∀ as bs : List Value, (∀ a ∈ as, a ∈ xs) → (∀ b ∈ bs, FloatFree b) →
          cmpList bs as = (cmpList as bs).map Ordering.swap := by
        intro as
        induction as with
        | nil => intro bs _ _; cases bs <;> rfl
        | cons a as' iha =>
          intro bs hsub hbs
          cases bs with
          | nil => rfl
          | cons b bs' =>
            have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
            simp only [cmpList]
            rw [ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..))]
            cases hcmp : cmp3 a b with
            | none => rfl
            | some o =>
              cases o with
              | lt => rfl
              | gt => rfl
              | eq =>
                exact iha bs' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
      exact hlist xs ys (fun _ h => h) hy
    · exact congrArg some (strictWeakCmp_cmpDate.swap _ _)
    · exact congrArg some (strictWeakCmp_cmpLocalTime.swap _ _)
    · exact congrArg some (strictWeakCmp_cmpTime.swap _ _)
    · exact congrArg some (strictWeakCmp_cmpLocalDateTime.swap _ _)
    · exact congrArg some (strictWeakCmp_cmpDateTime.swap _ _)

private theorem cmp3_trans_of_none_left {x y z : Value} (h : cmp3 x y = none) :
    (cmp3 x y = some .lt → cmp3 y z = some .lt → cmp3 x z = some .lt) ∧
    (cmp3 x y = some .eq → cmp3 y z = some .eq → cmp3 x z = some .eq) ∧
    (cmp3 x y = some .lt → cmp3 y z = some .eq → cmp3 x z = some .lt) ∧
    (cmp3 x y = some .eq → cmp3 y z = some .lt → cmp3 x z = some .lt) := by
  rw [h]; simp

private theorem cmp3_trans_of_none_right {x y z : Value} (h : cmp3 y z = none) :
    (cmp3 x y = some .lt → cmp3 y z = some .lt → cmp3 x z = some .lt) ∧
    (cmp3 x y = some .eq → cmp3 y z = some .eq → cmp3 x z = some .eq) ∧
    (cmp3 x y = some .lt → cmp3 y z = some .eq → cmp3 x z = some .lt) ∧
    (cmp3 x y = some .eq → cmp3 y z = some .lt → cmp3 x z = some .lt) := by
  rw [h]; simp

private theorem cmp3_trans_aux : ∀ (x y z : Value),
    FloatFree x → FloatFree y → FloatFree z →
    (cmp3 x y = some .lt → cmp3 y z = some .lt → cmp3 x z = some .lt) ∧
    (cmp3 x y = some .eq → cmp3 y z = some .eq → cmp3 x z = some .eq) ∧
    (cmp3 x y = some .lt → cmp3 y z = some .eq → cmp3 x z = some .lt) ∧
    (cmp3 x y = some .eq → cmp3 y z = some .lt → cmp3 x z = some .lt) := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y z hx hy hz
    cases x with
    | bool a =>
      cases y with
      | bool b =>
        cases z with
        | bool c =>
          simp only [cmp3, Option.some.injEq]
          exact ⟨strictWeakCmp_nat.trans_lt _ _ _, strictWeakCmp_nat.trans_eq _ _ _,
            strictWeakCmp_nat.trans_lt_eq _ _ _, strictWeakCmp_nat.trans_eq_lt _ _ _⟩
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | int a =>
      cases y with
      | int b =>
        cases z with
        | int c =>
          simp only [cmp3, cmpNum, Option.some.injEq]
          exact ⟨strictWeakCmp_int.trans_lt _ _ _, strictWeakCmp_int.trans_eq _ _ _,
            strictWeakCmp_int.trans_lt_eq _ _ _, strictWeakCmp_int.trans_eq_lt _ _ _⟩
        | float _ => simp [FloatFree] at hz
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | float _ => simp [FloatFree] at hy
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | string a =>
      cases y with
      | string b =>
        cases z with
        | string c =>
          simp only [cmp3, Option.some.injEq]
          exact ⟨strictWeakCmp_string.trans_lt _ _ _, strictWeakCmp_string.trans_eq _ _ _,
            strictWeakCmp_string.trans_lt_eq _ _ _, strictWeakCmp_string.trans_eq_lt _ _ _⟩
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | list xs =>
      cases y with
      | list ys =>
        cases z with
        | list zs =>
          simp only [FloatFree] at hx hy hz
          simp only [cmp3]
          have hlist : ∀ as bs cs : List Value,
              (∀ a ∈ as, a ∈ xs) → (∀ b ∈ bs, FloatFree b) → (∀ c ∈ cs, FloatFree c) →
              (cmpList as bs = some .lt → cmpList bs cs = some .lt → cmpList as cs = some .lt) ∧
              (cmpList as bs = some .eq → cmpList bs cs = some .eq → cmpList as cs = some .eq) ∧
              (cmpList as bs = some .lt → cmpList bs cs = some .eq → cmpList as cs = some .lt) ∧
              (cmpList as bs = some .eq → cmpList bs cs = some .lt → cmpList as cs = some .lt) := by
            intro as
            induction as with
            | nil => intro bs cs _ _ _; cases bs <;> cases cs <;> simp [cmpList]
            | cons a as' iha =>
              intro bs cs hsub hbs hcs
              cases bs with
              | nil => cases cs <;> simp [cmpList]
              | cons b bs' =>
                cases cs with
                | nil => simp [cmpList]
                | cons c cs' =>
                  have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
                  have hhead := ih a (list_sizeOf_lt hax) b c (hx a hax)
                    (hbs b (List.mem_cons_self ..)) (hcs c (List.mem_cons_self ..))
                  have htail := iha bs' cs'
                    (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
                    (fun w hw => hbs w (List.mem_cons_of_mem _ hw))
                    (fun w hw => hcs w (List.mem_cons_of_mem _ hw))
                  simp only [cmpList]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro h1 h2
                    cases ho1 : cmp3 a b with
                    | none => rw [ho1] at h1; cases h1
                    | some o1 =>
                      cases o1 with
                      | lt =>
                        cases ho2 : cmp3 b c with
                        | none => rw [ho2] at h2; cases h2
                        | some o2 =>
                          cases o2 with
                          | lt => simp [hhead.1 ho1 ho2]
                          | eq => simp [hhead.2.2.1 ho1 ho2]
                          | gt => rw [ho2] at h2; cases h2
                      | eq =>
                        rw [ho1] at h1
                        cases ho2 : cmp3 b c with
                        | none => rw [ho2] at h2; cases h2
                        | some o2 =>
                          cases o2 with
                          | lt => simp [hhead.2.2.2 ho1 ho2]
                          | eq =>
                            rw [ho2] at h2
                            simp [hhead.2.1 ho1 ho2, htail.1 h1 h2]
                          | gt => rw [ho2] at h2; cases h2
                      | gt => rw [ho1] at h1; cases h1
                  · intro h1 h2
                    cases ho1 : cmp3 a b with
                    | none => rw [ho1] at h1; cases h1
                    | some o1 =>
                      cases o1 with
                      | lt => rw [ho1] at h1; cases h1
                      | gt => rw [ho1] at h1; cases h1
                      | eq =>
                        rw [ho1] at h1
                        cases ho2 : cmp3 b c with
                        | none => rw [ho2] at h2; cases h2
                        | some o2 =>
                          cases o2 with
                          | lt => rw [ho2] at h2; cases h2
                          | gt => rw [ho2] at h2; cases h2
                          | eq =>
                            rw [ho2] at h2
                            simp [hhead.2.1 ho1 ho2, htail.2.1 h1 h2]
                  · intro h1 h2
                    cases ho2 : cmp3 b c with
                    | none => rw [ho2] at h2; cases h2
                    | some o2 =>
                      cases o2 with
                      | lt => rw [ho2] at h2; cases h2
                      | gt => rw [ho2] at h2; cases h2
                      | eq =>
                        rw [ho2] at h2
                        cases ho1 : cmp3 a b with
                        | none => rw [ho1] at h1; cases h1
                        | some o1 =>
                          cases o1 with
                          | lt => simp [hhead.2.2.1 ho1 ho2]
                          | gt => rw [ho1] at h1; cases h1
                          | eq =>
                            rw [ho1] at h1
                            simp [hhead.2.1 ho1 ho2, htail.2.2.1 h1 h2]
                  · intro h1 h2
                    cases ho1 : cmp3 a b with
                    | none => rw [ho1] at h1; cases h1
                    | some o1 =>
                      cases o1 with
                      | lt => rw [ho1] at h1; cases h1
                      | gt => rw [ho1] at h1; cases h1
                      | eq =>
                        rw [ho1] at h1
                        cases ho2 : cmp3 b c with
                        | none => rw [ho2] at h2; cases h2
                        | some o2 =>
                          cases o2 with
                          | lt => simp [hhead.2.2.2 ho1 ho2]
                          | gt => rw [ho2] at h2; cases h2
                          | eq =>
                            rw [ho2] at h2
                            simp [hhead.2.1 ho1 ho2, htail.2.2.2 h1 h2]
          exact hlist xs ys zs (fun _ h => h) hy hz
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | date a =>
      cases y with
      | date b =>
        cases z with
        | date c =>
          simp only [cmp3, Option.some.injEq]
          exact ⟨strictWeakCmp_cmpDate.trans_lt _ _ _, strictWeakCmp_cmpDate.trans_eq _ _ _,
            strictWeakCmp_cmpDate.trans_lt_eq _ _ _, strictWeakCmp_cmpDate.trans_eq_lt _ _ _⟩
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | localTime a =>
      cases y with
      | localTime b =>
        cases z with
        | localTime c =>
          simp only [cmp3, Option.some.injEq]
          exact ⟨strictWeakCmp_cmpLocalTime.trans_lt _ _ _, strictWeakCmp_cmpLocalTime.trans_eq _ _ _,
            strictWeakCmp_cmpLocalTime.trans_lt_eq _ _ _, strictWeakCmp_cmpLocalTime.trans_eq_lt _ _ _⟩
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | time a =>
      cases y with
      | time b =>
        cases z with
        | time c =>
          simp only [cmp3, Option.some.injEq]
          exact ⟨strictWeakCmp_cmpTime.trans_lt _ _ _, strictWeakCmp_cmpTime.trans_eq _ _ _,
            strictWeakCmp_cmpTime.trans_lt_eq _ _ _, strictWeakCmp_cmpTime.trans_eq_lt _ _ _⟩
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | localDateTime a =>
      cases y with
      | localDateTime b =>
        cases z with
        | localDateTime c =>
          simp only [cmp3, Option.some.injEq]
          exact ⟨strictWeakCmp_cmpLocalDateTime.trans_lt _ _ _, strictWeakCmp_cmpLocalDateTime.trans_eq _ _ _,
            strictWeakCmp_cmpLocalDateTime.trans_lt_eq _ _ _, strictWeakCmp_cmpLocalDateTime.trans_eq_lt _ _ _⟩
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | dateTime a =>
      cases y with
      | dateTime b =>
        cases z with
        | dateTime c =>
          simp only [cmp3, Option.some.injEq]
          exact ⟨strictWeakCmp_cmpDateTime.trans_lt _ _ _, strictWeakCmp_cmpDateTime.trans_eq _ _ _,
            strictWeakCmp_cmpDateTime.trans_lt_eq _ _ _, strictWeakCmp_cmpDateTime.trans_eq_lt _ _ _⟩
        | _ => exact cmp3_trans_of_none_right (by simp [cmp3, cmpNum])
      | _ => exact cmp3_trans_of_none_left (by simp [cmp3, cmpNum])
    | float _ => simp [FloatFree] at hx
    | null | map _ | node _ | rel _ | path _ _ | duration _ =>
      exact cmp3_trans_of_none_left (by cases y <;> simp [cmp3, cmpNum])

theorem cmp3_trans_lt {x y z : Value} (hx : FloatFree x) (hy : FloatFree y) (hz : FloatFree z) :
    cmp3 x y = some .lt → cmp3 y z = some .lt → cmp3 x z = some .lt :=
  (cmp3_trans_aux x y z hx hy hz).1

theorem cmp3_trans_eq {x y z : Value} (hx : FloatFree x) (hy : FloatFree y) (hz : FloatFree z) :
    cmp3 x y = some .eq → cmp3 y z = some .eq → cmp3 x z = some .eq :=
  (cmp3_trans_aux x y z hx hy hz).2.1

/-- On `CoreValue`, whenever `cmp3` succeeds it agrees with `Value.order`. -/
theorem coreValue_cmp3_eq_order : ∀ {x y : Value} {o : Ordering},
    CoreValue x → CoreValue y → cmp3 x y = some o → order x y = o := by
  intro x
  induction x using value_strong_ind with
  | h x ih =>
    intro y o hx hy h
    cases x <;> cases y
    all_goals try (simp [CoreValue] at hx hy; done)
    all_goals try (simp [cmp3, cmpNum] at h; done)
    · simp only [cmp3, Option.some.injEq] at h; exact h
    · simp only [cmp3, cmpNum, Option.some.injEq] at h
      simp [order, rank, isNumber, orderNum, cmpNum, h]
    · simp only [cmp3, Option.some.injEq] at h; exact h
    · rename_i xs ys
      simp only [CoreValue] at hx hy
      simp only [cmp3] at h
      simp only [order]
      have hlist : ∀ as bs : List Value, ∀ o' : Ordering,
          (∀ a ∈ as, a ∈ xs) → (∀ b ∈ bs, CoreValue b) →
          cmpList as bs = some o' → orderList as bs = o' := by
        intro as
        induction as with
        | nil =>
          intro bs o' _ _ h1
          cases bs <;> simp [cmpList] at h1 <;> subst h1 <;> rfl
        | cons a as' iha =>
          intro bs o' hsub hbs h1
          cases bs with
          | nil => simp [cmpList] at h1; subst h1; rfl
          | cons b bs' =>
            have hax : a ∈ xs := hsub a (List.mem_cons_self ..)
            simp only [cmpList] at h1
            simp only [orderList]
            cases hc : cmp3 a b with
            | none => rw [hc] at h1; cases h1
            | some oa =>
              rw [hc] at h1
              have hoa := ih a (list_sizeOf_lt hax) (hx a hax) (hbs b (List.mem_cons_self ..)) hc
              rw [hoa]
              cases oa with
              | lt => cases h1; rfl
              | gt => cases h1; rfl
              | eq =>
                exact iha bs' o' (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hbs z (List.mem_cons_of_mem _ hz)) h1
      exact hlist xs ys o (fun _ h => h) hy h
    · simp only [cmp3, Option.some.injEq] at h; exact h

@[simp] theorem isNaN_of_floatFree {x : Value} (hx : FloatFree x) : x.isNaN = false := by
  cases x with
  | float _ => simp [FloatFree] at hx
  | _ => rfl

@[simp] theorem cmpOp_null_left (op : CmpOp) (b : Value) : cmpOp op .null b = none := by
  simp [cmpOp, isNaN, isNumber]
  cases op <;> simp [eq3_null_left, cmp3_null_left]

@[simp] theorem cmpOp_null_right (op : CmpOp) (a : Value) : cmpOp op a .null = none := by
  simp [cmpOp, isNaN, isNumber]
  cases op <;> simp [eq3_null_right, cmp3_null_right]

theorem cmpOp_nan_number (op : CmpOp) {a b : Value} (ha : a.isNaN = true) (hb : b.isNumber = true) :
    cmpOp op a b = some (op == .ne) := by
  simp [cmpOp, ha, hb]

theorem cmpOp_number_nan (op : CmpOp) {a b : Value} (ha : a.isNumber = true) (hb : b.isNaN = true) :
    cmpOp op a b = some (op == .ne) := by
  simp [cmpOp, ha, hb]

/-- `!=` is unconditionally the Kleene negation of `=`, even for `NaN` and `null`. -/
theorem cmpOp_ne_eq_not3_eq (a b : Value) : cmpOp .ne a b = not3 (cmpOp .eq a b) := by
  unfold cmpOp
  split <;> rfl

theorem cmpOp_lt_gt_swap {a b : Value} (ha : FloatFree a) (hb : FloatFree b) :
    cmpOp .lt a b = cmpOp .gt b a := by
  simp only [cmpOp, isNaN_of_floatFree ha, isNaN_of_floatFree hb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  rw [cmp3_swap ha hb, Option.map_map]
  cases cmp3 a b with
  | none => rfl
  | some o => cases o <;> rfl

theorem cmpOp_le_ge_swap {a b : Value} (ha : FloatFree a) (hb : FloatFree b) :
    cmpOp .le a b = cmpOp .ge b a := by
  simp only [cmpOp, isNaN_of_floatFree ha, isNaN_of_floatFree hb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  rw [cmp3_swap ha hb, Option.map_map]
  cases cmp3 a b with
  | none => rfl
  | some o => cases o <;> rfl

theorem cmpOp_lt_not_ge {a b : Value} (ha : FloatFree a) (hb : FloatFree b) :
    cmpOp .lt a b = not3 (cmpOp .ge a b) := by
  simp only [cmpOp, isNaN_of_floatFree ha, isNaN_of_floatFree hb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  cases cmp3 a b with
  | none => rfl
  | some o => cases o <;> rfl

theorem cmpOp_gt_not_le {a b : Value} (ha : FloatFree a) (hb : FloatFree b) :
    cmpOp .gt a b = not3 (cmpOp .le a b) := by
  simp only [cmpOp, isNaN_of_floatFree ha, isNaN_of_floatFree hb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  cases cmp3 a b with
  | none => rfl
  | some o => cases o <;> rfl

theorem cmpOp_eq_comm {a b : Value} (ha : FloatFree a) (hb : FloatFree b)
    (ua : UniqueKeys a) (ub : UniqueKeys b) :
    cmpOp .eq a b = cmpOp .eq b a := by
  simp only [cmpOp, isNaN_of_floatFree ha, isNaN_of_floatFree hb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  exact eq3_symm ha hb ua ub

theorem cmpOp_ne_comm {a b : Value} (ha : FloatFree a) (hb : FloatFree b)
    (ua : UniqueKeys a) (ub : UniqueKeys b) :
    cmpOp .ne a b = cmpOp .ne b a := by
  rw [cmpOp_ne_eq_not3_eq, cmpOp_ne_eq_not3_eq, cmpOp_eq_comm ha hb ua ub]

theorem cmpOp_lt_irrefl {a : Value} (ha : FloatFree a) : cmpOp .lt a a ≠ some true := by
  simp only [cmpOp, isNaN_of_floatFree ha, Bool.false_and, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  have hswap := cmp3_swap ha ha
  cases hc : cmp3 a a with
  | none => simp
  | some o =>
    rw [hc] at hswap
    cases o with
    | lt => simp at hswap
    | eq => simp
    | gt => simp

theorem cmpOp_lt_asymm {a b : Value} (ha : FloatFree a) (hb : FloatFree b)
    (h : cmpOp .lt a b = some true) : cmpOp .lt b a = some false := by
  simp only [cmpOp, isNaN_of_floatFree ha, isNaN_of_floatFree hb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at h ⊢
  rw [cmp3_swap ha hb]
  cases hc : cmp3 a b with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at h
    cases o with
    | lt => rfl
    | eq => cases h
    | gt => cases h

theorem cmpOp_lt_trans {a b c : Value} (ha : FloatFree a) (hb : FloatFree b) (hc : FloatFree c)
    (h1 : cmpOp .lt a b = some true) (h2 : cmpOp .lt b c = some true) :
    cmpOp .lt a c = some true := by
  simp only [cmpOp, isNaN_of_floatFree ha, isNaN_of_floatFree hb, isNaN_of_floatFree hc,
    Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  have hab : cmp3 a b = some .lt := by
    cases h : cmp3 a b with
    | none => simp [h] at h1
    | some o => cases o <;> simp [h] at h1 ⊢
  have hbc : cmp3 b c = some .lt := by
    cases h : cmp3 b c with
    | none => simp [h] at h2
    | some o => cases o <;> simp [h] at h2 ⊢
  simp [cmp3_trans_lt ha hb hc hab hbc]

@[simp] theorem listMembership_nil (x : Value) : listMembership x [] = some false := rfl

theorem listMembership_cons (x y : Value) (ys : List Value) :
    listMembership x (y :: ys) = or3 (eq3 x y) (listMembership x ys) := by
  simp only [listMembership, List.map_cons, List.contains_cons]
  cases hhit : (ys.map (eq3 x)).contains (some true) <;>
  cases hnone : (ys.map (eq3 x)).contains none <;>
  rcases eq3 x y with _ | (_ | _) <;>
  simp [hhit, hnone, or3]

theorem listMembership_append (x : Value) (xs ys : List Value) :
    listMembership x (xs ++ ys) = or3 (listMembership x xs) (listMembership x ys) := by
  induction xs with
  | nil => simp [listMembership_nil]
  | cons a xs ih =>
    rw [List.cons_append, listMembership_cons, listMembership_cons, ih, or3_assoc]

theorem listMembership_null_cons (y : Value) (ys : List Value) :
    listMembership .null (y :: ys) = none := by
  induction ys generalizing y with
  | nil => simp [listMembership_cons, listMembership_nil, eq3_null_left, or3]
  | cons z zs ih =>
    rw [listMembership_cons, eq3_null_left, ih z]
    rfl

theorem listMembership_eq_true_iff (x : Value) (xs : List Value) :
    listMembership x xs = some true ↔ ∃ y ∈ xs, eq3 x y = some true := by
  induction xs with
  | nil => simp [listMembership_nil]
  | cons y ys ih =>
    rw [listMembership_cons, or3_eq_true_iff, ih]
    simp

theorem listMembership_eq_false_iff (x : Value) (xs : List Value) :
    listMembership x xs = some false ↔ ∀ y ∈ xs, eq3 x y = some false := by
  induction xs with
  | nil => simp [listMembership_nil]
  | cons y ys ih =>
    rw [listMembership_cons, or3_eq_false_iff, ih]
    simp

theorem listMembership_eq_none_iff (x : Value) (xs : List Value) :
    listMembership x xs = none ↔
      (∀ y ∈ xs, eq3 x y ≠ some true) ∧ (∃ y ∈ xs, eq3 x y = none) := by
  induction xs with
  | nil => simp [listMembership_nil]
  | cons y ys ih =>
    rw [listMembership_cons]
    cases hy : eq3 x y with
    | none =>
      cases hm : listMembership x ys with
      | none =>
        have ⟨hnt, _⟩ := ih.mp hm
        simp only [or3, true_iff, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, hy,
          ne_eq, reduceCtorEq, not_false_eq_true, true_and, true_or, and_true]
        exact hnt
      | some b =>
        cases b with
        | false =>
          have hmf := (listMembership_eq_false_iff x ys).mp hm
          simp only [or3, true_iff, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, hy,
            ne_eq, reduceCtorEq, not_false_eq_true, true_and, true_or, and_true]
          intro z hz
          rw [hmf z hz]
          decide
        | true =>
          have ⟨z, hz, hzt⟩ := (listMembership_eq_true_iff x ys).mp hm
          simp only [or3, reduceCtorEq, false_iff, not_and]
          intro hall
          exact absurd hzt (hall z (List.mem_cons_of_mem _ hz))
    | some b =>
      cases b with
      | true =>
        simp only [or3_true_left, reduceCtorEq, false_iff, not_and]
        intro hall
        exact absurd hy (hall y (List.mem_cons_self ..))
      | false =>
        rw [or3_false_left, ih]
        simp [hy]

end CypherLean.Cypher.Value
