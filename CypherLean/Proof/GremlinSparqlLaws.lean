import Std.Data.HashMap.Lemmas
import CypherLean.Sparql.Term
import CypherLean.Sparql.Algebra
import CypherLean.Sparql.Functions
import CypherLean.Sparql.Eval
import CypherLean.Gremlin.Value
import CypherLean.Gremlin.Graph
import CypherLean.Gremlin.Core
import CypherLean.Gremlin.Semantics

/-!
# Algebraic and Structural Invariants for SPARQL 1.1 and Gremlin

This module proves zero-`sorry`, zero-custom-axiom algebraic, relational, and structural
invariants for the SPARQL 1.1 (`CypherLean.Sparql`) and Gremlin (`CypherLean.Gremlin`)
reference evaluators.

## Contents

1. **Shared key-deduplication specification (`dedupBy`)**:
   Idempotence, key-uniqueness (`Nodup`), subset preservation, key completeness, and length
   bounds — instantiated for both SPARQL `DISTINCT` (by `Sol.key`) and Gremlin `dedup`
   (by `Value.hashKey`).

2. **SPARQL 1.1 Term, Numeric, EBV, Comparison & 3-Valued Logic Laws (`SparqlLaws`)**:
   - `Term.beq` and `Functions.sameTerm` equivalence relation; `Term` kind partition.
   - `Dec` and `Num` arithmetic and ordering laws (`pow10_pos`, `Dec.cmp` reflexivity,
     antisymmetry, and transitivity; `Num` integer ring/order properties).
   - `Functions.ebv` characterization and full Kleene 3-valued logic algebra
     (`sparqlAnd`, `sparqlOr`, `sparqlNot`, matching `evalE`).
   - `Functions.valueCmp`, `eq`, `lessThan`, `lessEq`, `compareTerms`, `lexCmp`, `orderCmp`,
     `langEq`, `langMatches`, and `joinAlg` laws.

3. **SPARQL 1.1 Solution Mapping (`Sol`) & Relational Algebra Laws (`SparqlLaws`)**:
   - `SolWellFormed` (functional association list, unique variable bindings).
   - `Sol.compatible` reflexivity and symmetry on well-formed bindings; unconditional empty
     binding compatibility and `Sol.merge` left/right identity, associativity, idempotence,
     pointwise lookup, and pairwise-compatibility characterization.
   - `matchPT` soundness, well-formedness preservation, monotonicity, and `evalBgp` base laws.
   - Total multiset/sequence algebra combinators mirroring `evalAlg`:
     - `FILTER(true)`, `FILTER(false)`, fusion, commutativity, idempotence, distributivity over `UNION`.
     - `JOIN` unit table `[[]]` left/right identity, zero annihilation, distributivity over `UNION`
       (exact on left, multiset permutation on right), length bound, well-formedness preservation,
       and exact associativity on well-formed solution sequences.
     - `LEFTJOIN` (OPTIONAL) empty/false identities, unit-table law, non-shrinking length, union dist.
     - `UNION` monoid laws (identity, associativity, length, multiset commutativity).
     - `MINUS` empty/unit-table laws, union distributivity, length bound.
     - `PROJECT` length preservation, domain restriction, well-formedness, and idempotence.
     - `DISTINCT` idempotence, key uniqueness, subset & key-completeness, length bound.
     - `SLICE` `0 none` identity, limit zero annihilation, length bounds.
     - `ORDER BY` length preservation and multiset permutation preservation.

4. **Gremlin `GraphWellFormed`, Adjacency & Traversal Laws (`GremlinLaws`)**:
   - `GraphWellFormed`: vertex/edge index soundness & completeness, valid edge endpoints,
     and exact adjacency consistency with `outE`/`inE`.
   - Preservation under empty graph, `bumpId`, `freshId`, `addVertex`, `addEdge`, `setEdgeProp`.
   - `vertex?`/`edge?` lookup consistency and unique vertex/edge IDs.
   - `outEdges`/`inEdges`/`bothEdges`/`outVertices`/`inVertices`/`bothVertices` soundness,
     completeness, endpoint membership, and out/in handshaking duality.
   - `hasLabel`, `filter`, `dedup` (idempotence), `range`, `limit`, `skip`, and `tail` laws.

5. **Gremlin `Value`, `Num`, `Core` & `Semantics` Combinator Laws (`GremlinLaws`)**:
   - TinkerGraph `idKey` integer width coercion law vs. Java `equals` width distinction.
   - `Num.javaEq`, `Num.compare`, `Num.totalCompare`, `Num.commonClass`, `Num.add`/`mul`/`neg`.
   - `Value.isElement`/`elementId?`, `Value.typeRank`, `Value.cmpStr`, `setInsert`, `mapPut`.
   - `Core.lean` ternary logic (`tand`/`tor` Kleene algebra + equivalence with SPARQL 3VL),
     `textTest` negation duality, `mkToken`, `Traverser`, `propKeyOf`/`propValueOf`, `burn`.
   - `Semantics.lean` total combinators: `expand`, `asList?`, `scopeArgs`, and `opApply`.
-/

namespace CypherLean.Proof.GremlinSparqlLaws

/-! ## Section 1: Shared Generic Helpers & Key-Deduplication -/

section Helpers

private theorem beq_symm_of_lawful [BEq α] [LawfulBEq α] (a b : α) :
    (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_eq_false_iff_ne.mpr h
    have h2 : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

private theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem char_lt_irrefl (c : Char) : ¬(c < c) := by
  change ¬(c.val < c.val)
  exact Nat.lt_irrefl _

private theorem char_lt_asymm {a b : Char} (h : a < b) : ¬(b < a) := by
  change a.val.toNat < b.val.toNat at h
  change ¬(b.val.toNat < a.val.toNat)
  omega

private theorem char_lt_trichotomy (a b : Char) : a < b ∨ a = b ∨ b < a := by
  rcases Nat.lt_trichotomy a.val.toNat b.val.toNat with h | h | h
  · exact Or.inl h
  · right; left
    cases a with | mk av _ => cases b with | mk bv _ =>
    cases av with | ofBitVec ab => cases bv with | ofBitVec bb =>
    congr
    exact BitVec.eq_of_toNat_eq h
  · exact Or.inr (Or.inr h)

private theorem list_char_lt_irrefl (xs : List Char) : ¬(List.lt xs xs) := by
  induction xs with
  | nil => intro h; cases h
  | cons c cs ih =>
    intro h
    cases h with
    | rel hlt => exact char_lt_irrefl c hlt
    | cons hlt => exact ih hlt

private theorem list_char_lt_asymm {xs ys : List Char} (h : List.lt xs ys) : ¬(List.lt ys xs) := by
  induction h with
  | nil => intro h2; cases h2
  | rel hlt =>
    intro h2
    cases h2 with
    | rel hlt2 => exact char_lt_asymm hlt hlt2
    | cons _ => exact char_lt_irrefl _ hlt
  | cons _ ih =>
    intro h2
    cases h2 with
    | rel hlt2 => exact char_lt_irrefl _ hlt2
    | cons h2' => exact ih h2'

private theorem list_char_lt_trichotomy (xs ys : List Char) :
    List.lt xs ys ∨ xs = ys ∨ List.lt ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b bs => exact Or.inl (List.Lex.nil)
  | cons a as ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr (List.Lex.nil))
    | cons b bs =>
      rcases char_lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (List.Lex.rel hlt)
      · subst heq
        rcases ih bs with h1 | h2 | h3
        · exact Or.inl (List.Lex.cons h1)
        · subst h2; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h3))
      · exact Or.inr (Or.inr (List.Lex.rel hgt))

private theorem string_lt_irrefl (s : String) : ¬(s < s) :=
  list_char_lt_irrefl s.data

private theorem string_lt_asymm {a b : String} (h : a < b) : ¬(b < a) :=
  list_char_lt_asymm h

private theorem string_lt_trichotomy (a b : String) : a < b ∨ a = b ∨ b < a := by
  rcases list_char_lt_trichotomy a.data b.data with h | h | h
  · exact Or.inl h
  · right; left; cases a; cases b; cases h; rfl
  · exact Or.inr (Or.inr h)

private theorem list_flatMap_congr {α β : Type _} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem list_filterMap_congr {α β : Type _} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

end Helpers

section DedupBy

/-- Order-preserving deduplication keyed by `key : α → κ`, keeping the first occurrence
    of each distinct key. -/
def dedupByAux [DecidableEq κ] (key : α → κ) (seen : List κ) : List α → List α
  | [] => []
  | x :: xs =>
    let k := key x
    if k ∈ seen then dedupByAux key seen xs
    else x :: dedupByAux key (k :: seen) xs

def dedupBy [DecidableEq κ] (key : α → κ) (xs : List α) : List α :=
  dedupByAux key [] xs

theorem dedupByAux_length_le [DecidableEq κ] (key : α → κ) (seen : List κ) (xs : List α) :
    (dedupByAux key seen xs).length ≤ xs.length := by
  induction xs generalizing seen with
  | nil => simp [dedupByAux]
  | cons x xs ih =>
    simp only [dedupByAux]
    split
    · exact Nat.le_trans (ih seen) (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih (key x :: seen))

theorem dedupBy_length_le [DecidableEq κ] (key : α → κ) (xs : List α) :
    (dedupBy key xs).length ≤ xs.length :=
  dedupByAux_length_le key [] xs

theorem dedupByAux_mem_subset [DecidableEq κ] (key : α → κ) (seen : List κ) (xs : List α)
    {y : α} (hy : y ∈ dedupByAux key seen xs) : y ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [dedupByAux] at hy
  | cons x xs ih =>
    simp only [dedupByAux] at hy
    split at hy
    · exact List.mem_cons_of_mem x (ih seen hy)
    · cases List.mem_cons.mp hy with
      | inl h => subst h; exact List.mem_cons_self
      | inr h => exact List.mem_cons_of_mem x (ih (key x :: seen) h)

theorem dedupBy_mem_subset [DecidableEq κ] (key : α → κ) (xs : List α)
    {y : α} (hy : y ∈ dedupBy key xs) : y ∈ xs :=
  dedupByAux_mem_subset key [] xs hy

theorem dedupByAux_key_not_mem_seen [DecidableEq κ] (key : α → κ) (seen : List κ) (xs : List α)
    {y : α} (hy : y ∈ dedupByAux key seen xs) : key y ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupByAux] at hy
  | cons x xs ih =>
    simp only [dedupByAux] at hy
    split at hy
    · exact ih seen hy
    · rename_i hnot
      cases List.mem_cons.mp hy with
      | inl h => subst h; exact hnot
      | inr h =>
        have h' := ih (key x :: seen) h
        exact fun hmem => h' (List.mem_cons_of_mem (key x) hmem)

theorem dedupByAux_nodup_keys [DecidableEq κ] (key : α → κ) (seen : List κ) (xs : List α) :
    ((dedupByAux key seen xs).map key).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupByAux]
  | cons x xs ih =>
    simp only [dedupByAux]
    split
    · exact ih seen
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (key x :: seen)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hyk⟩
      have hnot := dedupByAux_key_not_mem_seen key (key x :: seen) xs hy
      rw [hyk] at hnot
      exact hnot List.mem_cons_self

theorem dedupBy_nodup_keys [DecidableEq κ] (key : α → κ) (xs : List α) :
    ((dedupBy key xs).map key).Nodup :=
  dedupByAux_nodup_keys key [] xs

theorem dedupByAux_key_complete [DecidableEq κ] (key : α → κ) (seen : List κ) (xs : List α)
    {x : α} (hx : x ∈ xs) (hnot : key x ∉ seen) :
    ∃ y ∈ dedupByAux key seen xs, key y = key x := by
  induction xs generalizing seen with
  | nil => cases hx
  | cons a xs ih =>
    simp only [dedupByAux]
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      rw [if_neg hnot]
      exact ⟨x, List.mem_cons_self, rfl⟩
    | inr h =>
      by_cases ha : key a ∈ seen
      · rw [if_pos ha]
        exact ih seen h hnot
      · rw [if_neg ha]
        by_cases heq : key x = key a
        · exact ⟨a, List.mem_cons_self, heq.symm⟩
        · have hnot' : key x ∉ key a :: seen := by
            intro hm
            cases List.mem_cons.mp hm with
            | inl h1 => exact heq h1
            | inr h2 => exact hnot h2
          rcases ih (key a :: seen) h hnot' with ⟨y, hy, hyk⟩
          exact ⟨y, List.mem_cons_of_mem a hy, hyk⟩

theorem dedupBy_key_complete [DecidableEq κ] (key : α → κ) (xs : List α)
    {x : α} (hx : x ∈ xs) : ∃ y ∈ dedupBy key xs, key y = key x :=
  dedupByAux_key_complete key [] xs hx (by simp)

theorem dedupByAux_eq_self_of_nodup [DecidableEq κ] (key : α → κ) (seen : List κ) (xs : List α)
    (hnodup : (xs.map key).Nodup) (hdisj : ∀ x ∈ xs, key x ∉ seen) :
    dedupByAux key seen xs = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hxnot : key x ∉ seen := hdisj x List.mem_cons_self
    simp only [dedupByAux, if_neg hxnot]
    congr 1
    apply ih (key x :: seen) hnodup.2
    intro y hy hmem
    cases List.mem_cons.mp hmem with
    | inl heq =>
      exact hnodup.1 (List.mem_map.mpr ⟨y, hy, heq⟩)
    | inr hseen =>
      exact hdisj y (List.mem_cons_of_mem x hy) hseen

theorem dedupBy_eq_self_of_nodup [DecidableEq κ] (key : α → κ) (xs : List α)
    (hnodup : (xs.map key).Nodup) : dedupBy key xs = xs :=
  dedupByAux_eq_self_of_nodup key [] xs hnodup (fun _ _ => by simp)

theorem dedupBy_idem [DecidableEq κ] (key : α → κ) (xs : List α) :
    dedupBy key (dedupBy key xs) = dedupBy key xs :=
  dedupBy_eq_self_of_nodup key (dedupBy key xs) (dedupBy_nodup_keys key xs)

theorem dedupBy_nil [DecidableEq κ] (key : α → κ) : dedupBy key ([] : List α) = [] := rfl

theorem dedupBy_singleton [DecidableEq κ] (key : α → κ) (x : α) :
    dedupBy key [x] = [x] := by
  simp [dedupBy, dedupByAux]

end DedupBy

/-! ## Section 2: SPARQL 1.1 Term, Decimal, Numeric, EBV & Comparison Laws -/

namespace SparqlLaws

open CypherLean.Sparql
open CypherLean.Sparql.Functions

/-! ### Term Equality and Kind Partition -/

theorem term_beq_refl (t : Term) : (t == t) = true := by
  change Term.beq t t = true
  cases t <;> simp [Term.beq]

theorem term_beq_symm (a b : Term) : (a == b) = (b == a) := by
  change Term.beq a b = Term.beq b a
  cases a with
  | iri x => cases b with | iri y => exact beq_symm_of_lawful x y | _ => rfl
  | bnode x => cases b with | bnode y => exact beq_symm_of_lawful x y | _ => rfl
  | lit l1 d1 g1 =>
    cases b with
    | lit l2 d2 g2 =>
      simp only [Term.beq]
      rw [beq_symm_of_lawful l1 l2, beq_symm_of_lawful d1 d2, beq_symm_of_lawful g1.toLower g2.toLower]
    | _ => rfl

theorem term_beq_trans {a b c : Term} (hab : (a == b) = true) (hbc : (b == c) = true) :
    (a == c) = true := by
  change Term.beq a b = true at hab
  change Term.beq b c = true at hbc
  change Term.beq a c = true
  cases a <;> cases b <;> cases c <;> simp [Term.beq] at hab hbc ⊢
  · exact hab.trans hbc
  · exact hab.trans hbc
  · exact ⟨⟨hab.1.1.trans hbc.1.1, hab.1.2.trans hbc.1.2⟩, hab.2.trans hbc.2⟩

theorem term_kind_partition (t : Term) :
    (t.isIri = true ∧ t.isBnode = false ∧ t.isLit = false) ∨
    (t.isIri = false ∧ t.isBnode = true ∧ t.isLit = false) ∨
    (t.isIri = false ∧ t.isBnode = false ∧ t.isLit = true) := by
  cases t <;> simp [Term.isIri, Term.isBnode, Term.isLit]

theorem langEq_refl (a : String) : langEq a a = true := by
  simp [langEq]

theorem langEq_symm (a b : String) : langEq a b = langEq b a :=
  beq_symm_of_lawful a.toLower b.toLower

theorem langEq_trans {a b c : String} (hab : langEq a b = true) (hbc : langEq b c = true) :
    langEq a c = true := by
  simp only [langEq, beq_iff_eq] at hab hbc ⊢
  exact hab.trans hbc

theorem sameTerm_eq_beq (a b : Term) : sameTerm a b = (a == b) := by
  change sameTerm a b = Term.beq a b
  cases a <;> cases b <;> simp [sameTerm, Term.beq, langEq, BEq.beq]

theorem sameTerm_refl (t : Term) : sameTerm t t = true := by
  rw [sameTerm_eq_beq]; exact term_beq_refl t

theorem sameTerm_symm (a b : Term) : sameTerm a b = sameTerm b a := by
  rw [sameTerm_eq_beq, sameTerm_eq_beq]; exact term_beq_symm a b

theorem sameTerm_trans {a b c : Term} (hab : sameTerm a b = true) (hbc : sameTerm b c = true) :
    sameTerm a c = true := by
  rw [sameTerm_eq_beq] at hab hbc ⊢
  exact term_beq_trans hab hbc

theorem strArg_compatible_empty (a : String × String) (s : String) :
    Functions.compatible a (s, "") = true := by
  unfold Functions.compatible
  have h : ("" : String).isEmpty = true := rfl
  simp [h]

theorem strArg_compatible_refl (a : String × String) :
    Functions.compatible a a = true := by
  simp [Functions.compatible, langEq_refl]

theorem langMatches_star_empty : langMatches "" "*" = false := rfl

theorem langMatches_star_nonempty (t : String) (h : t.isEmpty = false) :
    langMatches t "*" = true := by
  unfold langMatches
  simp [h]

theorem langMatches_refl (t : String) : langMatches t t = true := by
  unfold langMatches
  by_cases h : t = "*"
  · subst h; decide
  · have hne : (t == "*") = false := beq_eq_false_iff_ne.mpr h
    simp [hne]

/-! ### Exact Decimal (`Dec`) and Numeric (`Num`) Laws -/

theorem dec_pow10_pos (n : Nat) : 0 < Dec.pow10 n := by
  induction n with
  | zero => simp [Dec.pow10]
  | succ k ih =>
    simp only [Dec.pow10] at ih ⊢
    rw [Int.pow_succ]
    omega

theorem dec_neg_neg (d : Dec) : d.neg.neg = d := by
  cases d; simp [Dec.neg]

theorem dec_isZero_neg (d : Dec) : d.neg.isZero = d.isZero := by
  cases d with
  | mk m s =>
    simp only [Dec.neg, Dec.isZero]
    by_cases hm : m = 0
    · subst hm; rfl
    · have h1 : (-m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : (m == 0) = false := beq_eq_false_iff_ne.mpr hm
      rw [h1, h2]

theorem dec_cmp_refl (d : Dec) : d.cmp d = .eq := by
  simp [Dec.cmp, Dec.align, compare, compareOfLessAndEq]

private theorem int_compare_swap (x y : Int) :
    (compare x y).swap = compare y x := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : x < y
  · have h2 : ¬(y < x) := by omega
    have h3 : ¬(y = x) := by omega
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : x = y
    · subst h2; simp [Ordering.swap]
    · have h3 : y < x := by omega
      simp [h1, h2, h3, Ordering.swap]

theorem dec_cmp_antisymm (a b : Dec) : a.cmp b = (b.cmp a).swap := by
  simp only [Dec.cmp, Dec.align, Nat.max_comm a.s b.s]
  exact (int_compare_swap _ _).symm

private theorem int_compare_eq_lt {x y : Int} : compare x y = .lt ↔ x < y := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : x < y
  · simp [h1]
  · by_cases h2 : x = y <;> simp [h1, h2]

private theorem dec_pow10_add (m n : Nat) : Dec.pow10 (m + n) = Dec.pow10 m * Dec.pow10 n :=
  int_pow_add 10 m n

private theorem dec_cmp_iff_scaled_lt (a b : Dec) :
    a.cmp b = .lt ↔ a.m * Dec.pow10 b.s < b.m * Dec.pow10 a.s := by
  simp only [Dec.cmp, Dec.align, int_compare_eq_lt]
  have h1 : 0 < Dec.pow10 a.s := dec_pow10_pos a.s
  have h2 : 0 < Dec.pow10 b.s := dec_pow10_pos b.s
  by_cases hle : a.s ≤ b.s
  · have hmax : max a.s b.s = b.s := Nat.max_eq_right hle
    rw [hmax, Nat.sub_self]
    have hp0 : Dec.pow10 0 = 1 := rfl
    rw [hp0, Int.mul_one]
    have hsplit : b.s = (b.s - a.s) + a.s := (Nat.sub_add_cancel hle).symm
    have hpow : Dec.pow10 b.s = Dec.pow10 (b.s - a.s) * Dec.pow10 a.s := by
      conv => lhs; rw [hsplit]
      exact dec_pow10_add (b.s - a.s) a.s
    rw [hpow, ← Int.mul_assoc]
    constructor
    · intro hlt; exact Int.mul_lt_mul_of_pos_right hlt h1
    · intro hlt; exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt h1)
  · have hge : b.s ≤ a.s := Nat.le_of_not_le hle
    have hmax : max a.s b.s = a.s := Nat.max_eq_left hge
    rw [hmax, Nat.sub_self]
    have hp0 : Dec.pow10 0 = 1 := rfl
    rw [hp0, Int.mul_one]
    have hsplit : a.s = (a.s - b.s) + b.s := (Nat.sub_add_cancel hge).symm
    have hpow : Dec.pow10 a.s = Dec.pow10 (a.s - b.s) * Dec.pow10 b.s := by
      conv => lhs; rw [hsplit]
      exact dec_pow10_add (a.s - b.s) b.s
    rw [hpow, ← Int.mul_assoc]
    constructor
    · intro hlt; exact Int.mul_lt_mul_of_pos_right hlt h2
    · intro hlt; exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt h2)

theorem dec_cmp_lt_trans {a b c : Dec} (hab : a.cmp b = .lt) (hbc : b.cmp c = .lt) :
    a.cmp c = .lt := by
  rw [dec_cmp_iff_scaled_lt] at hab hbc ⊢
  have hp_a : 0 < Dec.pow10 a.s := dec_pow10_pos a.s
  have hp_b : 0 < Dec.pow10 b.s := dec_pow10_pos b.s
  have hp_c : 0 < Dec.pow10 c.s := dec_pow10_pos c.s
  have h1 : a.m * Dec.pow10 b.s * Dec.pow10 c.s < b.m * Dec.pow10 a.s * Dec.pow10 c.s :=
    Int.mul_lt_mul_of_pos_right hab hp_c
  have h2 : b.m * Dec.pow10 c.s * Dec.pow10 a.s < c.m * Dec.pow10 b.s * Dec.pow10 a.s :=
    Int.mul_lt_mul_of_pos_right hbc hp_a
  have hmid : b.m * Dec.pow10 a.s * Dec.pow10 c.s = b.m * Dec.pow10 c.s * Dec.pow10 a.s := by
    rw [Int.mul_assoc, Int.mul_comm (Dec.pow10 a.s), ← Int.mul_assoc]
  have hlt : a.m * Dec.pow10 c.s * Dec.pow10 b.s < c.m * Dec.pow10 a.s * Dec.pow10 b.s := by
    have hl : a.m * Dec.pow10 b.s * Dec.pow10 c.s = a.m * Dec.pow10 c.s * Dec.pow10 b.s := by
      rw [Int.mul_assoc, Int.mul_comm (Dec.pow10 b.s), ← Int.mul_assoc]
    have hr : c.m * Dec.pow10 b.s * Dec.pow10 a.s = c.m * Dec.pow10 a.s * Dec.pow10 b.s := by
      rw [Int.mul_assoc, Int.mul_comm (Dec.pow10 b.s), ← Int.mul_assoc]
    omega
  exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hp_b)

theorem dec_cmp_ofInt (x y : Int) : (Dec.ofInt x).cmp (Dec.ofInt y) = compare x y := by
  simp [Dec.ofInt, Dec.cmp, Dec.align, Dec.pow10]

theorem num_neg_neg_int (i : Int) : (Num.int i).neg.neg = .int i := by
  simp [Num.neg]

theorem num_neg_neg_dec (d : Dec) : (Num.dec d).neg.neg = .dec d := by
  simp [Num.neg, dec_neg_neg]

theorem num_add_int (x y : Int) : Num.add (.int x) (.int y) = some (.int (x + y)) := rfl

theorem num_add_int_comm (x y : Int) :
    Num.add (.int x) (.int y) = Num.add (.int y) (.int x) := by
  simp [Num.add, Num.binop, Num.rank, Num.promote, Int.add_comm]

theorem num_add_int_zero_right (x : Int) :
    Num.add (.int x) (.int 0) = some (.int x) := by
  simp [Num.add, Num.binop, Num.rank, Num.promote]

theorem num_mul_int_comm (x y : Int) :
    Num.mul (.int x) (.int y) = Num.mul (.int y) (.int x) := by
  simp [Num.mul, Num.binop, Num.rank, Num.promote, Int.mul_comm]

theorem num_mul_int_one_right (x : Int) :
    Num.mul (.int x) (.int 1) = some (.int x) := by
  simp [Num.mul, Num.binop, Num.rank, Num.promote]

theorem num_mul_int_zero_right (x : Int) :
    Num.mul (.int x) (.int 0) = some (.int 0) := by
  simp [Num.mul, Num.binop, Num.rank, Num.promote]

theorem num_cmp_int (x y : Int) : Num.cmp (.int x) (.int y) = some (compare x y) := rfl

theorem num_cmp_int_refl (x : Int) : Num.cmp (.int x) (.int x) = some .eq := by
  simp [Num.cmp, Num.rank, Num.promote, compare, compareOfLessAndEq]

theorem num_cmp_dec_refl (d : Dec) : Num.cmp (.dec d) (.dec d) = some .eq := by
  simp [Num.cmp, Num.rank, Num.promote, Num.toDec, dec_cmp_refl]

theorem num_cmp_dec_antisymm (a b : Dec) :
    Num.cmp (.dec a) (.dec b) = (Num.cmp (.dec b) (.dec a)).map Ordering.swap := by
  simp only [Num.cmp, Num.rank, Num.promote, Num.toDec, Nat.max_self]
  rw [dec_cmp_antisymm]
  rfl

/-! ### Effective Boolean Value (EBV) & Kleene 3-Valued Logic -/

theorem ebv_bool (b : Bool) : ebv (Term.bool b) = some b := by
  cases b <;> decide

theorem ebv_str (s : String) : ebv (Term.str s) = some (!s.isEmpty) := by
  unfold Term.str ebv
  have h1 : ("" : String).isEmpty = true := rfl
  have h2 : (xsdString == rdfLangString) = false := by decide
  have h3 : (xsdString == xsdString) = true := rfl
  dsimp only
  rw [h1, h2, h3]
  rfl

theorem ebv_langStr (s l : String) : ebv (Term.langStr s l) = some (!s.isEmpty) := by
  unfold Term.langStr ebv
  have h : (rdfLangString == rdfLangString) = true := rfl
  simp [h]

theorem ebv_iri (i : String) : ebv (.iri i) = none := rfl

theorem ebv_bnode (b : String) : ebv (.bnode b) = none := rfl

/-- SPARQL 1.1 three-valued logical OR (section 17.2, matching `evalE` `.or`). -/
def sparqlOr : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- SPARQL 1.1 three-valued logical AND (section 17.2, matching `evalE` `.and`). -/
def sparqlAnd : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- SPARQL 1.1 three-valued logical NOT (section 17.2, matching `evalE` `.not`). -/
def sparqlNot : Option Bool → Option Bool := Option.map (!·)

theorem sparqlAnd_comm (a b : Option Bool) : sparqlAnd a b = sparqlAnd b a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem sparqlOr_comm (a b : Option Bool) : sparqlOr a b = sparqlOr b a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem sparqlAnd_assoc (a b c : Option Bool) :
    sparqlAnd (sparqlAnd a b) c = sparqlAnd a (sparqlAnd b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

theorem sparqlOr_assoc (a b c : Option Bool) :
    sparqlOr (sparqlOr a b) c = sparqlOr a (sparqlOr b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

theorem sparqlAnd_idem (a : Option Bool) : sparqlAnd a a = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlOr_idem (a : Option Bool) : sparqlOr a a = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlAnd_true_left (a : Option Bool) : sparqlAnd (some true) a = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlAnd_true_right (a : Option Bool) : sparqlAnd a (some true) = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlAnd_false_left (a : Option Bool) : sparqlAnd (some false) a = some false := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlAnd_false_right (a : Option Bool) : sparqlAnd a (some false) = some false := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlOr_false_left (a : Option Bool) : sparqlOr (some false) a = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlOr_false_right (a : Option Bool) : sparqlOr a (some false) = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlOr_true_left (a : Option Bool) : sparqlOr (some true) a = some true := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlOr_true_right (a : Option Bool) : sparqlOr a (some true) = some true := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlAnd_distrib_or (a b c : Option Bool) :
    sparqlAnd a (sparqlOr b c) = sparqlOr (sparqlAnd a b) (sparqlAnd a c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

theorem sparqlOr_distrib_and (a b c : Option Bool) :
    sparqlOr a (sparqlAnd b c) = sparqlAnd (sparqlOr a b) (sparqlOr a c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

theorem sparqlAnd_absorb_or (a b : Option Bool) : sparqlAnd a (sparqlOr a b) = a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem sparqlOr_absorb_and (a b : Option Bool) : sparqlOr a (sparqlAnd a b) = a := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem sparqlNot_not (a : Option Bool) : sparqlNot (sparqlNot a) = a := by
  rcases a with _ | (_ | _) <;> rfl

theorem sparqlNot_and (a b : Option Bool) :
    sparqlNot (sparqlAnd a b) = sparqlOr (sparqlNot a) (sparqlNot b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem sparqlNot_or (a b : Option Bool) :
    sparqlNot (sparqlOr a b) = sparqlAnd (sparqlNot a) (sparqlNot b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem sparqlOr_excluded_middle_error : sparqlOr none (sparqlNot none) = none := rfl

/-! ### Value Comparison, `compareTerms`, `lexCmp`, and `orderCmp` Laws -/

theorem eq_iri (a b : String) : eq (.iri a) (.iri b) = some (a == b) := by
  simp only [eq, valueCmp, Term.val?, sameTerm, BEq.beq, Term.beq]
  by_cases h : a = b <;> simp [h]

theorem eq_bnode (a b : String) : eq (.bnode a) (.bnode b) = some (a == b) := by
  simp only [eq, valueCmp, Term.val?, sameTerm, BEq.beq, Term.beq]
  by_cases h : a = b <;> simp [h]

theorem eq_iri_bnode (a b : String) : eq (.iri a) (.bnode b) = some false := by
  simp [eq, valueCmp, Term.val?, sameTerm, BEq.beq, Term.beq]

theorem eq_str (a b : String) : eq (Term.str a) (Term.str b) = some (a == b) := by
  simp only [eq, valueCmp, Term.str, Term.val?, beq_self_eq_true, ↓reduceIte, compare,
    compareOfLessAndEq]
  by_cases h1 : a < b
  · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr (fun heq => by subst heq; exact string_lt_irrefl a h1)
    simp [h1, hne]
  · by_cases h2 : a = b
    · subst h2; simp [string_lt_irrefl]
    · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr h2
      simp [h1, h2, hne]

theorem eq_bool (a b : Bool) : eq (Term.bool a) (Term.bool b) = some (a == b) := by
  cases a <;> cases b <;> decide

theorem lessThan_implies_lessEq {a b : Term} (h : lessThan a b = some true) :
    lessEq a b = some true := by
  unfold lessThan at h
  unfold lessEq
  cases hv : valueCmp a b with
  | ord o =>
    rw [hv] at h
    cases o <;> simp at h ⊢
  | unordered => rw [hv] at h; simp at h
  | error => rw [hv] at h; simp at h
  | incomparable => rw [hv] at h; simp at h

theorem lessThan_implies_eq_false {a b : Term} (h : lessThan a b = some true) :
    eq a b = some false := by
  unfold lessThan at h
  unfold eq
  cases hv : valueCmp a b with
  | ord o =>
    rw [hv] at h
    cases o <;> simp at h ⊢
  | unordered => rfl
  | error => rw [hv] at h; simp at h
  | incomparable => rw [hv] at h; simp at h

theorem compareTerms_ne (a b : Term) :
    compareTerms .ne a b = (compareTerms .eq a b).map (!·) := rfl

theorem compareTerms_gt (a b : Term) :
    compareTerms .gt a b = compareTerms .lt b a := rfl

theorem compareTerms_ge (a b : Term) :
    compareTerms .ge a b = compareTerms .le b a := rfl

private theorem string_compare_refl (s : String) : compare s s = .eq := by
  simp [compare, compareOfLessAndEq, string_lt_irrefl]

theorem lexCmp_refl (xs : List String) : lexCmp xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lexCmp, string_compare_refl, ih]

theorem orderCmp_none_none : orderCmp none none = .eq := rfl

theorem orderCmp_none_some (t : Term) : orderCmp none (some t) = .lt := rfl

theorem orderCmp_some_none (t : Term) : orderCmp (some t) none = .gt := rfl

theorem orderCmp_bnode_lt_iri (b i : String) :
    orderCmp (some (.bnode b)) (some (.iri i)) = .lt := by
  simp [orderCmp, compare, compareOfLessAndEq]

theorem orderCmp_iri_lt_lit (i lex dt lang : String) :
    orderCmp (some (.iri i)) (some (.lit lex dt lang)) = .lt := by
  simp [orderCmp, compare, compareOfLessAndEq]

theorem orderCmp_bnode_lt_lit (b lex dt lang : String) :
    orderCmp (some (.bnode b)) (some (.lit lex dt lang)) = .lt := by
  simp [orderCmp, compare, compareOfLessAndEq]

theorem orderCmp_iri_refl (i : String) : orderCmp (some (.iri i)) (some (.iri i)) = .eq := by
  simp [orderCmp, string_compare_refl]

theorem orderCmp_bnode_refl (b : String) : orderCmp (some (.bnode b)) (some (.bnode b)) = .eq := by
  simp [orderCmp, string_compare_refl]

theorem orderCmp_str_refl (s : String) : orderCmp (some (Term.str s)) (some (Term.str s)) = .eq := by
  simp [orderCmp, Term.str, valueCmp, Term.val?, string_compare_refl, lexCmp_refl]

theorem orderCmp_bool_refl (b : Bool) : orderCmp (some (Term.bool b)) (some (Term.bool b)) = .eq := by
  cases b <;> decide

/-! ### Algebra Builder (`joinAlg`) Laws -/

theorem joinAlg_empty_left (b : Alg) : joinAlg (.bgp []) b = b := rfl

theorem joinAlg_bgp_append (xs ys : List (PTerm × PTerm × PTerm)) :
    joinAlg (.bgp xs) (.bgp ys) = .bgp (xs ++ ys) := by
  cases xs <;> rfl

theorem joinAlg_bgp_empty_right (xs : List (PTerm × PTerm × PTerm)) :
    joinAlg (.bgp xs) (.bgp []) = .bgp xs := by
  rw [joinAlg_bgp_append, List.append_nil]

theorem joinAlg_bgp_assoc (xs ys zs : List (PTerm × PTerm × PTerm)) :
    joinAlg (joinAlg (.bgp xs) (.bgp ys)) (.bgp zs) =
    joinAlg (.bgp xs) (joinAlg (.bgp ys) (.bgp zs)) := by
  simp [joinAlg_bgp_append, List.append_assoc]

/-! ## Section 3: SPARQL 1.1 Solution Mapping (`Sol`) & Matching Laws -/

/-- A SPARQL solution mapping is well-formed when every variable appears at most once
    (i.e. it represents a partial function `Var ⇀ Term`). -/
def SolWellFormed (μ : Sol) : Prop := (μ.map Prod.fst).Nodup

private theorem lookup_eq_some_of_mem_nodup {μ : Sol} (hwf : SolWellFormed μ)
    {v : String} {t : Term} (hmem : (v, t) ∈ μ) : μ.lookup v = some t := by
  induction μ with
  | nil => cases hmem
  | cons p ps ih =>
    rcases p with ⟨k, u⟩
    simp only [SolWellFormed, List.map_cons, List.nodup_cons] at hwf
    cases List.mem_cons.mp hmem with
    | inl h =>
      injection h with hk hu
      subst hk; subst hu
      simp [List.lookup]
    | inr h =>
      have hne : (v == k) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        subst heq
        exact hwf.1 (List.mem_map.mpr ⟨(v, t), h, rfl⟩)
      simp only [List.lookup, hne]
      exact ih hwf.2 h

private theorem mem_of_lookup_eq_some {μ : Sol} {v : String} {t : Term}
    (hl : μ.lookup v = some t) : (v, t) ∈ μ := by
  induction μ with
  | nil => simp [List.lookup] at hl
  | cons p ps ih =>
    rcases p with ⟨k, u⟩
    simp only [List.lookup] at hl
    cases h : (v == k)
    · rw [h] at hl
      exact List.mem_cons_of_mem _ (ih hl)
    · rw [h] at hl
      injection hl with hu
      have hk : v = k := beq_iff_eq.mp h
      subst hk; subst hu
      exact List.mem_cons_self

private theorem lookup_eq_none_iff {μ : Sol} {v : String} :
    μ.lookup v = none ↔ ∀ t, (v, t) ∉ μ := by
  constructor
  · intro h t hmem
    induction μ with
    | nil => cases hmem
    | cons p ps ih =>
      rcases p with ⟨k, u⟩
      simp only [List.lookup] at h
      cases hk : (v == k)
      · rw [hk] at h
        cases List.mem_cons.mp hmem with
        | inl heq =>
          injection heq with hvk _
          subst hvk
          simp at hk
        | inr hps => exact ih h hps
      · rw [hk] at h; simp at h
  · intro h
    cases hl : μ.lookup v with
    | none => rfl
    | some t => exact False.elim (h t (mem_of_lookup_eq_some hl))

private theorem lookup_filter_of_true {μ : Sol} {p : String → Bool} {v : String}
    (hp : p v = true) :
    (μ.filter (fun kv => p kv.1)).lookup v = μ.lookup v := by
  induction μ with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, u⟩
    simp only [List.filter]
    by_cases hpk : p k = true
    · simp only [hpk, List.lookup]
      cases hvk : (v == k)
      · exact ih
      · rfl
    · have hpkf : p k = false := Bool.eq_false_iff.mpr hpk
      have hne : (v == k) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; subst heq; rw [hp] at hpkf; simp at hpkf
      simp only [hpkf, List.lookup, hne]
      exact ih

theorem sol_wf_nil : SolWellFormed [] := by
  simp [SolWellFormed]

theorem sol_compatible_nil_left (b : Sol) : Sol.compatible [] b = true := rfl

theorem sol_compatible_nil_right (a : Sol) : Sol.compatible a [] = true := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨v, t⟩
    simp [Sol.compatible, List.lookup, ih]

theorem sol_compatible_iff {a b : Sol} :
    Sol.compatible a b = true ↔
      ∀ v t, (v, t) ∈ a → ∀ u, b.lookup v = some u → (u == t) = true := by
  simp only [Sol.compatible, List.all_eq_true]
  constructor
  · intro h v t hmem u hl
    have := h (v, t) hmem
    rw [hl] at this
    exact this
  · intro h p hmem
    rcases p with ⟨v, t⟩
    cases hl : b.lookup v with
    | none => rfl
    | some u => exact h v t hmem u hl

theorem sol_compatible_refl {a : Sol} (hwf : SolWellFormed a) :
    Sol.compatible a a = true := by
  rw [sol_compatible_iff]
  intro v t hmem u hl
  have h1 := lookup_eq_some_of_mem_nodup hwf hmem
  rw [h1] at hl
  injection hl with hut
  subst hut
  exact term_beq_refl t

theorem sol_compatible_symm {a b : Sol} (ha : SolWellFormed a) (hb : SolWellFormed b) :
    Sol.compatible a b = Sol.compatible b a := by
  apply Bool.eq_iff_iff.mpr
  rw [sol_compatible_iff, sol_compatible_iff]
  constructor
  · intro hab v t hmem_b u hl_a
    have hmem_a := mem_of_lookup_eq_some hl_a
    have hl_b := lookup_eq_some_of_mem_nodup hb hmem_b
    rw [term_beq_symm]
    exact hab v u hmem_a t hl_b
  · intro hba v t hmem_a u hl_b
    have hmem_b := mem_of_lookup_eq_some hl_b
    have hl_a := lookup_eq_some_of_mem_nodup ha hmem_a
    rw [term_beq_symm]
    exact hba v u hmem_b t hl_a

theorem sol_merge_nil_left (b : Sol) : Sol.merge [] b = b := by
  simp [Sol.merge, List.lookup]

theorem sol_merge_nil_right (a : Sol) : Sol.merge a [] = a := by
  simp [Sol.merge]

theorem sol_merge_get? (a b : Sol) (v : String) :
    (Sol.merge a b).get? v = (a.get? v).orElse (fun _ => b.get? v) := by
  simp only [Sol.get?, Sol.merge, List.lookup_append]
  cases ha : a.lookup v with
  | some t => simp [Option.or, Option.orElse]
  | none =>
    simp only [Option.or, Option.orElse]
    exact lookup_filter_of_true (p := fun w => (a.lookup w).isNone) (by simp [ha])

theorem sol_merge_lookup_isNone (a b : Sol) (v : String) :
    ((Sol.merge a b).lookup v).isNone = ((a.lookup v).isNone && (b.lookup v).isNone) := by
  have h := sol_merge_get? a b v
  simp only [Sol.get?] at h
  rw [h]
  cases a.lookup v <;> cases b.lookup v <;> rfl

theorem sol_merge_assoc (a b c : Sol) :
    Sol.merge (Sol.merge a b) c = Sol.merge a (Sol.merge b c) := by
  simp only [Sol.merge, List.append_assoc, List.filter_append, List.filter_filter]
  congr 1; congr 1
  apply List.filter_congr
  intro p _
  rcases p with ⟨v, t⟩
  have h := sol_merge_lookup_isNone a b v
  simp only [Sol.merge] at h
  rw [h, Bool.and_comm]

theorem sol_merge_idem (a : Sol) : Sol.merge a a = a := by
  simp only [Sol.merge]
  suffices h : a.filter (fun p => (a.lookup p.1).isNone) = [] by rw [h, List.append_nil]
  rw [List.filter_eq_nil_iff]
  intro p hp
  rcases p with ⟨v, t⟩
  intro hnone
  have hnone' : a.lookup v = none := Option.isNone_iff_eq_none.mp hnone
  exact (lookup_eq_none_iff.mp hnone') t hp

theorem sol_wf_merge {a b : Sol} (ha : SolWellFormed a) (hb : SolWellFormed b) :
    SolWellFormed (Sol.merge a b) := by
  simp only [SolWellFormed, Sol.merge, List.map_append, List.Nodup, List.pairwise_append]
  refine ⟨ha, ?_, ?_⟩
  · have hsub : ((b.filter fun x => (a.lookup x.1).isNone).map Prod.fst).Sublist (b.map Prod.fst) :=
      List.Sublist.map Prod.fst (List.filter_sublist)
    exact hb.sublist hsub
  · intro v hva w hwb heq
    subst heq
    rcases List.mem_map.mp hva with ⟨⟨k1, t1⟩, hmem1, rfl⟩
    rcases List.mem_map.mp hwb with ⟨⟨k2, t2⟩, hmem2, hk⟩
    dsimp only at hk
    have hfil := (List.mem_filter.mp hmem2).2
    have hnone : a.lookup k2 = none := Option.isNone_iff_eq_none.mp hfil
    rw [hk] at hnone
    exact (lookup_eq_none_iff.mp hnone) t1 hmem1

/-- Pointwise commutativity of `Sol.merge` on compatible bindings (up to `Term.beq`). -/
theorem sol_merge_comm_get? {a b : Sol}
    (hcomp : Sol.compatible a b = true) (v : String) :
    match (Sol.merge a b).get? v, (Sol.merge b a).get? v with
    | some t1, some t2 => (t1 == t2) = true
    | none, none => True
    | _, _ => False := by
  rw [sol_merge_get?, sol_merge_get?]
  cases hva : a.get? v with
  | none =>
    cases hvb : b.get? v with
    | none => simp [Option.orElse]
    | some t2 => simp [Option.orElse, term_beq_refl]
  | some t1 =>
    cases hvb : b.get? v with
    | none => simp [Option.orElse, term_beq_refl]
    | some t2 =>
      simp only [Option.orElse]
      have hmem1 : (v, t1) ∈ a := mem_of_lookup_eq_some hva
      have h12 := (sol_compatible_iff.mp hcomp) v t1 hmem1 t2 hvb
      rw [term_beq_symm]
      exact h12

theorem sol_compatible_merge_left {a b : Sol} (ha : SolWellFormed a) :
    Sol.compatible a (Sol.merge a b) = true := by
  rw [sol_compatible_iff]
  intro v t hmem u hl
  have h1 := sol_merge_get? a b v
  simp only [Sol.get?] at h1
  rw [lookup_eq_some_of_mem_nodup ha hmem] at h1
  simp only [Option.orElse] at h1
  rw [h1] at hl
  injection hl with hut
  subst hut
  exact term_beq_refl t

theorem sol_compatible_merge_right {a b : Sol} (hb : SolWellFormed b)
    (hcomp : Sol.compatible a b = true) :
    Sol.compatible b (Sol.merge a b) = true := by
  rw [sol_compatible_iff]
  intro v t hmem u hl
  have h1 := sol_merge_get? a b v
  simp only [Sol.get?] at h1
  rw [h1] at hl
  cases ha : a.lookup v with
  | some t1 =>
    rw [ha] at hl
    simp only [Option.orElse] at hl
    injection hl with hu
    subst hu
    have hmem_a := mem_of_lookup_eq_some ha
    have hlb := lookup_eq_some_of_mem_nodup hb hmem
    have h := (sol_compatible_iff.mp hcomp) v t1 hmem_a t hlb
    rw [term_beq_symm]
    exact h
  | none =>
    rw [ha] at hl
    simp only [Option.orElse] at hl
    rw [lookup_eq_some_of_mem_nodup hb hmem] at hl
    injection hl with hu
    subst hu
    exact term_beq_refl t

/-- Three-way compatibility equivalence (key lemma for exact `JOIN` associativity):
    for well-formed middle binding `b`, `(a ⋈ b) ⋈ c` and `a ⋈ (b ⋈ c)` succeed on the
    exact same triples `(a, b, c)`. -/
theorem sol_compatible_merge_iff {a b c : Sol} (hb : SolWellFormed b) :
    (Sol.compatible a b = true ∧ Sol.compatible (Sol.merge a b) c = true) ↔
    (Sol.compatible b c = true ∧ Sol.compatible a (Sol.merge b c) = true) := by
  constructor
  · rintro ⟨hab, habc⟩
    have hbc : Sol.compatible b c = true := by
      rw [sol_compatible_iff]
      intro v tb hmem_b tc hlc
      cases hla : a.lookup v with
      | none =>
        have hmem_ab : (v, tb) ∈ Sol.merge a b := by
          simp only [Sol.merge, List.mem_append, List.mem_filter]
          exact Or.inr ⟨hmem_b, by simp [hla]⟩
        exact (sol_compatible_iff.mp habc) v tb hmem_ab tc hlc
      | some ta =>
        have hmem_a := mem_of_lookup_eq_some hla
        have hlb := lookup_eq_some_of_mem_nodup hb hmem_b
        have h_tb_ta : (tb == ta) = true := (sol_compatible_iff.mp hab) v ta hmem_a tb hlb
        have hmem_ab : (v, ta) ∈ Sol.merge a b := by
          simp only [Sol.merge, List.mem_append]; exact Or.inl hmem_a
        have h_tc_ta : (tc == ta) = true := (sol_compatible_iff.mp habc) v ta hmem_ab tc hlc
        exact term_beq_trans h_tc_ta (by rw [term_beq_symm]; exact h_tb_ta)
    refine ⟨hbc, ?_⟩
    rw [sol_compatible_iff]
    intro v ta hmem_a u hlbc
    have hg := sol_merge_get? b c v
    simp only [Sol.get?] at hg
    rw [hg] at hlbc
    cases hlb : b.lookup v with
    | some tb =>
      rw [hlb] at hlbc
      simp only [Option.orElse] at hlbc
      injection hlbc with hu; subst hu
      exact (sol_compatible_iff.mp hab) v ta hmem_a tb hlb
    | none =>
      rw [hlb] at hlbc
      simp only [Option.orElse] at hlbc
      have hmem_ab : (v, ta) ∈ Sol.merge a b := by
        simp only [Sol.merge, List.mem_append]; exact Or.inl hmem_a
      exact (sol_compatible_iff.mp habc) v ta hmem_ab u hlbc
  · rintro ⟨hbc, habc⟩
    have hab : Sol.compatible a b = true := by
      rw [sol_compatible_iff]
      intro v ta hmem_a tb hlb
      have hlbc : (Sol.merge b c).lookup v = some tb := by
        have hg := sol_merge_get? b c v
        simp only [Sol.get?] at hg
        rw [hg, hlb]; rfl
      exact (sol_compatible_iff.mp habc) v ta hmem_a tb hlbc
    refine ⟨hab, ?_⟩
    rw [sol_compatible_iff]
    intro v t hmem_ab tc hlc
    simp only [Sol.merge, List.mem_append, List.mem_filter] at hmem_ab
    cases hmem_ab with
    | inl hmem_a =>
      cases hlb : b.lookup v with
      | none =>
        have hlbc : (Sol.merge b c).lookup v = some tc := by
          have hg := sol_merge_get? b c v
          simp only [Sol.get?] at hg
          rw [hg, hlb]; exact hlc
        exact (sol_compatible_iff.mp habc) v t hmem_a tc hlbc
      | some tb =>
        have hmem_b := mem_of_lookup_eq_some hlb
        have h_tc_tb : (tc == tb) = true := (sol_compatible_iff.mp hbc) v tb hmem_b tc hlc
        have h_tb_t : (tb == t) = true := (sol_compatible_iff.mp hab) v t hmem_a tb hlb
        exact term_beq_trans h_tc_tb h_tb_t
    | inr hfil =>
      exact (sol_compatible_iff.mp hbc) v t hfil.1 tc hlc

theorem sol_key_length (μ : Sol) : (Sol.key μ).length = μ.length := by
  simp [Sol.key, List.length_mergeSort]

/-! ### Pattern Matching (`matchPT`) & BGP Evaluation (`evalBgp`) Laws -/

theorem matchPT_term_iff (u t : Term) (μ μ' : Sol) :
    matchPT (.term u) t μ = some μ' ↔ (u == t) = true ∧ μ' = μ := by
  simp only [matchPT]
  cases h : (u == t) <;> simp [eq_comm]

theorem matchPT_preserves_wf {pt : PTerm} {t : Term} {μ μ' : Sol}
    (hwf : SolWellFormed μ) (hm : matchPT pt t μ = some μ') :
    SolWellFormed μ' := by
  cases pt with
  | term u =>
    rcases (matchPT_term_iff u t μ μ').mp hm with ⟨_, rfl⟩
    exact hwf
  | var v =>
    simp only [matchPT] at hm
    cases hl : μ.lookup v with
    | some u =>
      rw [hl] at hm
      dsimp only at hm
      by_cases h : (u == t) = true
      · rw [if_pos h] at hm; injection hm with h'; subst h'; exact hwf
      · rw [if_neg h] at hm; simp at hm
    | none =>
      rw [hl] at hm
      dsimp only at hm
      injection hm with h'; subst h'
      simp only [SolWellFormed, List.map_cons, List.nodup_cons]
      refine ⟨?_, hwf⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨k, u⟩, hmk, rfl⟩
      exact (lookup_eq_none_iff.mp hl) u hmk

theorem matchPT_monotone {pt : PTerm} {t : Term} {μ μ' : Sol}
    (hm : matchPT pt t μ = some μ') {w : String} {u : Term} (hl : μ.get? w = some u) :
    μ'.get? w = some u := by
  cases pt with
  | term x =>
    rcases (matchPT_term_iff x t μ μ').mp hm with ⟨_, rfl⟩
    exact hl
  | var v =>
    simp only [matchPT] at hm
    cases hlv : μ.lookup v with
    | some x =>
      rw [hlv] at hm
      dsimp only at hm
      by_cases h : (x == t) = true
      · rw [if_pos h] at hm; injection hm with h'; subst h'; exact hl
      · rw [if_neg h] at hm; simp at hm
    | none =>
      rw [hlv] at hm
      dsimp only at hm
      injection hm with h'; subst h'
      have hne : (w == v) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; subst heq
        simp only [Sol.get?] at hl
        rw [hlv] at hl; simp at hl
      simp only [Sol.get?, List.lookup, hne]
      exact hl

theorem matchPT_compatible_self {pt : PTerm} {t : Term} {μ μ' : Sol}
    (hwf : SolWellFormed μ) (hm : matchPT pt t μ = some μ') :
    Sol.compatible μ μ' = true := by
  rw [sol_compatible_iff]
  intro v u hmem x hl
  have h1 := lookup_eq_some_of_mem_nodup hwf hmem
  have h2 := matchPT_monotone hm (w := v) (u := u) h1
  simp only [Sol.get?] at h2
  rw [h2] at hl
  injection hl with hxu; subst hxu
  exact term_beq_refl u

theorem evalBgp_nil (g : CypherLean.Sparql.Graph) (seed : Sol) :
    evalBgp g [] seed = #[seed] := rfl

theorem evalBgp_empty_graph (t : PTerm × PTerm × PTerm) (ts : List (PTerm × PTerm × PTerm))
    (seed : Sol) :
    evalBgp #[] (t :: ts) seed = #[] := by
  let step : (PTerm × PTerm × PTerm) → Array Sol → Id (ForInStep (Array Sol)) :=
    fun (s, p, o) sols => do
      let mut next : Array Sol := #[]
      for μ in sols do
        let s' := resolvePT μ s
        let p' := resolvePT μ p
        let o' := resolvePT μ o
        for (ts', tp', to') in (#[] : CypherLean.Sparql.Graph) do
          if (s'.all (· == ts')) && (p'.all (· == tp')) && (o'.all (· == to')) then
            if let some μ1 := matchPT s ts' μ then
              if let some μ2 := matchPT p tp' μ1 then
                if let some μ3 := matchPT o to' μ2 then
                  next := next.push μ3
      pure (ForInStep.yield next)
  have hstep_empty : ∀ (x : PTerm × PTerm × PTerm), step x #[] = pure (ForInStep.yield #[]) := by
    intro ⟨s, p, o⟩; rfl
  have hstep_one : ∀ (x : PTerm × PTerm × PTerm), step x #[seed] = pure (ForInStep.yield #[]) := by
    intro ⟨s, p, o⟩; rfl
  have hloop : ∀ (xs : List (PTerm × PTerm × PTerm)),
      forIn (m := Id) xs (#[] : Array Sol) step = pure #[] := by
    intro xs
    induction xs with
    | nil => exact List.forIn_nil
    | cons y ys ih =>
      rw [List.forIn_cons, hstep_empty y]
      exact ih
  unfold evalBgp
  show Id.run (do
    let r ← forIn (m := Id) (t :: ts) #[seed] step
    pure r) = #[]
  rw [List.forIn_cons, hstep_one t]
  change Id.run (forIn (m := Id) ts #[] step) = #[]
  rw [hloop ts]
  rfl

/-! ## Section 4: SPARQL 1.1 Multiset / Sequence Algebra Operator Laws -/

/-- Total relational operators matching the branches of `evalAlg` in `CypherLean/Sparql/Eval.lean`. -/
def algFilter (p : Sol → Bool) (xs : List Sol) : List Sol :=
  xs.filter p

def algFilterAll (ps : List (Sol → Bool)) (xs : List Sol) : List Sol :=
  xs.filter fun μ => ps.all (· μ)

def algUnion (l r : List Sol) : List Sol := l ++ r

def algJoin (l r : List Sol) : List Sol :=
  l.flatMap fun μ1 => r.filterMap fun μ2 =>
    if μ1.compatible μ2 then some (μ1.merge μ2) else none

def algLeftJoin (l r : List Sol) (cond : Sol → Bool) : List Sol :=
  l.flatMap fun μ1 =>
    let matches_ := r.filterMap fun μ2 =>
      if μ1.compatible μ2 then
        let μ := μ1.merge μ2
        if cond μ then some μ else none
      else none
    if matches_.isEmpty then [μ1] else matches_

def algMinus (l r : List Sol) (outerVars : List String := []) : List Sol :=
  l.filter fun μ1 => !r.any fun μ2 =>
    μ1.compatible μ2 && μ1.any (fun (v, _) => !outerVars.contains v && (μ2.lookup v).isSome)

def algProject (vs : List String) (xs : List Sol) : List Sol :=
  xs.map fun μ => vs.filterMap fun v => (μ.lookup v).map (v, ·)

def algDistinct (xs : List Sol) : List Sol :=
  dedupBy (fun μ => (Sol.key μ).map fun (v, t) => (v, toString (repr t))) xs

def algSliceArr (off : Nat) (lim : Option Nat) (rows : Array Sol) : Array Sol :=
  let rows := rows.extract off rows.size
  match lim with
  | some n => rows.extract 0 n
  | none => rows

def algOrderBy (le : Sol → Sol → Bool) (xs : List Sol) : List Sol :=
  xs.mergeSort le

/-! ### FILTER Laws -/

theorem algFilter_true (xs : List Sol) : algFilter (fun _ => true) xs = xs := by
  simp [algFilter]

theorem algFilter_false (xs : List Sol) : algFilter (fun _ => false) xs = [] := by
  simp [algFilter]

theorem algFilter_comp (p q : Sol → Bool) (xs : List Sol) :
    algFilter p (algFilter q xs) = algFilter (fun μ => q μ && p μ) xs := by
  simp only [algFilter, List.filter_filter]
  apply List.filter_congr
  intro μ _
  exact Bool.and_comm (p μ) (q μ)

theorem algFilter_comm (p q : Sol → Bool) (xs : List Sol) :
    algFilter p (algFilter q xs) = algFilter q (algFilter p xs) := by
  rw [algFilter_comp, algFilter_comp]
  apply List.filter_congr
  intro μ _
  exact Bool.and_comm (q μ) (p μ)

theorem algFilter_idem (p : Sol → Bool) (xs : List Sol) :
    algFilter p (algFilter p xs) = algFilter p xs := by
  rw [algFilter_comp]
  apply List.filter_congr
  intro μ _
  exact Bool.and_self (p μ)

theorem algFilter_union (p : Sol → Bool) (l r : List Sol) :
    algFilter p (algUnion l r) = algUnion (algFilter p l) (algFilter p r) := by
  simp [algFilter, algUnion, List.filter_append]

theorem algFilter_length_le (p : Sol → Bool) (xs : List Sol) :
    (algFilter p xs).length ≤ xs.length :=
  List.length_filter_le p xs

theorem algFilterAll_nil (xs : List Sol) : algFilterAll [] xs = xs := by
  simp [algFilterAll]

theorem algFilterAll_cons (p : Sol → Bool) (ps : List (Sol → Bool)) (xs : List Sol) :
    algFilterAll (p :: ps) xs = algFilterAll ps (algFilter p xs) := by
  simp only [algFilterAll, algFilter, List.all_cons, List.filter_filter]
  apply List.filter_congr
  intro μ _
  exact Bool.and_comm _ _

/-! ### UNION Laws -/

theorem algUnion_nil_left (xs : List Sol) : algUnion [] xs = xs := rfl

theorem algUnion_nil_right (xs : List Sol) : algUnion xs [] = xs :=
  List.append_nil xs

theorem algUnion_assoc (a b c : List Sol) :
    algUnion (algUnion a b) c = algUnion a (algUnion b c) :=
  List.append_assoc a b c

theorem algUnion_length (a b : List Sol) :
    (algUnion a b).length = a.length + b.length :=
  List.length_append

theorem algUnion_comm_perm (a b : List Sol) :
    List.Perm (algUnion a b) (algUnion b a) :=
  List.perm_append_comm

/-! ### JOIN Laws -/

theorem algJoin_nil_left (r : List Sol) : algJoin [] r = [] := rfl

theorem algJoin_nil_right (l : List Sol) : algJoin l [] = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [algJoin, ih]

theorem algJoin_unit_left (r : List Sol) : algJoin [[]] r = r := by
  simp only [algJoin, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction r with
  | nil => rfl
  | cons μ rest ih =>
    simp [sol_compatible_nil_left, sol_merge_nil_left, ih]

theorem algJoin_unit_right (l : List Sol) : algJoin l [[]] = l := by
  induction l with
  | nil => rfl
  | cons μ rest ih =>
    simp [algJoin, sol_compatible_nil_right, sol_merge_nil_right, ih]

theorem algJoin_union_left (l1 l2 r : List Sol) :
    algJoin (algUnion l1 l2) r = algUnion (algJoin l1 r) (algJoin l2 r) := by
  simp [algJoin, algUnion, List.flatMap_append]

theorem algJoin_union_right_perm (l r1 r2 : List Sol) :
    List.Perm (algJoin l (algUnion r1 r2)) (algUnion (algJoin l r1) (algJoin l r2)) := by
  induction l with
  | nil => simp [algJoin, algUnion]
  | cons μ rest ih =>
    simp only [algJoin, algUnion, List.flatMap_cons] at ih ⊢
    rw [List.filterMap_append]
    have h1 := List.Perm.append_left
      (r1.filterMap (fun μ2 => if μ.compatible μ2 then some (μ.merge μ2) else none) ++
       r2.filterMap (fun μ2 => if μ.compatible μ2 then some (μ.merge μ2) else none)) ih
    refine h1.trans ?_
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    apply List.Perm.append_right
    exact List.perm_append_comm

private theorem length_filterMap_le {α β : Type _} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f x <;> simp <;> omega

theorem algJoin_length_le (l r : List Sol) :
    (algJoin l r).length ≤ l.length * r.length := by
  induction l with
  | nil => simp [algJoin]
  | cons μ rest ih =>
    simp only [algJoin, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.succ_mul, Nat.add_comm _ r.length] at ih ⊢
    have h1 := length_filterMap_le (fun μ2 => if μ.compatible μ2 then some (μ.merge μ2) else none) r
    omega

theorem algJoin_preserves_wf {l r : List Sol}
    (hl : ∀ μ ∈ l, SolWellFormed μ) (hr : ∀ ν ∈ r, SolWellFormed ν) :
    ∀ σ ∈ algJoin l r, SolWellFormed σ := by
  intro σ hσ
  simp only [algJoin, List.mem_flatMap, List.mem_filterMap] at hσ
  rcases hσ with ⟨μ1, h1, μ2, h2, hif⟩
  by_cases hc : μ1.compatible μ2 = true
  · rw [if_pos hc] at hif
    injection hif with heq; subst heq
    exact sol_wf_merge (hl μ1 h1) (hr μ2 h2)
  · rw [if_neg hc] at hif; simp at hif

private theorem filterMap_join_step_pos {μ1 μ2 : Sol} (h2 : SolWellFormed μ2)
    (h12 : μ1.compatible μ2 = true) (c : List Sol) :
    c.filterMap (fun μ3 => if (μ1.merge μ2).compatible μ3 then some ((μ1.merge μ2).merge μ3) else none) =
    (c.filterMap (fun μ3 => if μ2.compatible μ3 then some (μ2.merge μ3) else none)).filterMap
      (fun μ23 => if μ1.compatible μ23 then some (μ1.merge μ23) else none) := by
  induction c with
  | nil => rfl
  | cons μ3 cs ih =>
    simp only [List.filterMap_cons]
    have hiff := sol_compatible_merge_iff (a := μ1) (b := μ2) (c := μ3) h2
    by_cases h123 : (μ1.merge μ2).compatible μ3 = true
    · have ⟨h23, h1_23⟩ := hiff.mp ⟨h12, h123⟩
      rw [if_pos h123, if_pos h23, List.filterMap_cons, if_pos h1_23, sol_merge_assoc, ih]
    · rw [if_neg h123]
      by_cases h23 : μ2.compatible μ3 = true
      · rw [if_pos h23, List.filterMap_cons]
        have hn : ¬(μ1.compatible (μ2.merge μ3) = true) := fun h => h123 (hiff.mpr ⟨h23, h⟩).2
        rw [if_neg hn, ih]
      · rw [if_neg h23, ih]

private theorem filterMap_join_step_neg {μ1 μ2 : Sol} (h2 : SolWellFormed μ2)
    (h12 : ¬(μ1.compatible μ2 = true)) (c : List Sol) :
    (c.filterMap (fun μ3 => if μ2.compatible μ3 then some (μ2.merge μ3) else none)).filterMap
      (fun μ23 => if μ1.compatible μ23 then some (μ1.merge μ23) else none) = [] := by
  induction c with
  | nil => rfl
  | cons μ3 cs ih =>
    simp only [List.filterMap_cons]
    by_cases h23 : μ2.compatible μ3 = true
    · rw [if_pos h23, List.filterMap_cons]
      have hn : ¬(μ1.compatible (μ2.merge μ3) = true) := fun h =>
        h12 ((sol_compatible_merge_iff (a := μ1) (b := μ2) (c := μ3) h2).mpr ⟨h23, h⟩).1
      rw [if_neg hn, ih]
    · rw [if_neg h23, ih]

private theorem filterMap_join_inner (μ1 : Sol) {b : List Sol}
    (hb : ∀ μ ∈ b, SolWellFormed μ) (c : List Sol) :
    (b.filterMap (fun μ2 => if μ1.compatible μ2 then some (μ1.merge μ2) else none)).flatMap
      (fun μ12 => c.filterMap (fun μ3 => if μ12.compatible μ3 then some (μ12.merge μ3) else none)) =
    (b.flatMap (fun μ2 => c.filterMap (fun μ3 => if μ2.compatible μ3 then some (μ2.merge μ3) else none))).filterMap
      (fun μ23 => if μ1.compatible μ23 then some (μ1.merge μ23) else none) := by
  induction b with
  | nil => rfl
  | cons μ2 bs ih =>
    have h2 : SolWellFormed μ2 := hb μ2 List.mem_cons_self
    have hbs : ∀ μ ∈ bs, SolWellFormed μ := fun μ hm => hb μ (List.mem_cons_of_mem μ2 hm)
    simp only [List.filterMap_cons, List.flatMap_cons, List.filterMap_append]
    rw [← ih hbs]
    by_cases h12 : μ1.compatible μ2 = true
    · rw [if_pos h12, List.flatMap_cons, filterMap_join_step_pos h2 h12 c]
    · rw [if_neg h12, filterMap_join_step_neg h2 h12 c, List.nil_append]

/-- Exact associativity of SPARQL `JOIN` whenever the middle table contains well-formed solutions. -/
theorem algJoin_assoc (a : List Sol) {b : List Sol} (hb : ∀ μ ∈ b, SolWellFormed μ) (c : List Sol) :
    algJoin (algJoin a b) c = algJoin a (algJoin b c) := by
  simp only [algJoin, List.flatMap_assoc]
  exact list_flatMap_congr fun μ1 _ => filterMap_join_inner μ1 hb c

/-! ### LEFTJOIN (OPTIONAL) Laws -/

theorem algLeftJoin_nil_left (r : List Sol) (cond : Sol → Bool) :
    algLeftJoin [] r cond = [] := rfl

theorem algLeftJoin_nil_right (l : List Sol) (cond : Sol → Bool) :
    algLeftJoin l [] cond = l := by
  induction l with
  | nil => rfl
  | cons μ rest ih =>
    simp [algLeftJoin, ih]

theorem algLeftJoin_false (l r : List Sol) :
    algLeftJoin l r (fun _ => false) = l := by
  induction l with
  | nil => rfl
  | cons μ rest ih =>
    simp only [algLeftJoin, List.flatMap_cons] at ih ⊢
    have hnil : r.filterMap (fun μ2 => if μ.compatible μ2 then if false then some (μ.merge μ2) else none else none) = [] := by
      induction r with
      | nil => rfl
      | cons ν rs ihr => simp [List.filterMap_cons, ihr]
    rw [hnil]
    simp [ih]

theorem algLeftJoin_unit_true (r : List Sol) :
    algLeftJoin [[]] r (fun _ => true) = if r.isEmpty then [[]] else r := by
  simp only [algLeftJoin, List.flatMap_cons, List.flatMap_nil, List.append_nil, ↓reduceIte]
  have hr : r.filterMap (fun μ2 => if Sol.compatible [] μ2 then some (Sol.merge [] μ2) else none) = r := by
    induction r with
    | nil => rfl
    | cons ν rs ih => simp [sol_compatible_nil_left, sol_merge_nil_left, ih]
  rw [hr]

theorem algLeftJoin_length_ge (l r : List Sol) (cond : Sol → Bool) :
    l.length ≤ (algLeftJoin l r cond).length := by
  induction l with
  | nil => simp [algLeftJoin]
  | cons μ rest ih =>
    simp only [algLeftJoin, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hpos : 1 ≤ (if (r.filterMap fun μ2 =>
        if μ.compatible μ2 then if cond (μ.merge μ2) then some (μ.merge μ2) else none else none).isEmpty
        then [μ]
        else r.filterMap fun μ2 =>
        if μ.compatible μ2 then if cond (μ.merge μ2) then some (μ.merge μ2) else none else none).length := by
      cases r.filterMap (fun μ2 =>
        if μ.compatible μ2 then if cond (μ.merge μ2) then some (μ.merge μ2) else none else none) with
      | nil => simp
      | cons _ _ => simp
    omega

theorem algLeftJoin_union_left (l1 l2 r : List Sol) (cond : Sol → Bool) :
    algLeftJoin (algUnion l1 l2) r cond = algUnion (algLeftJoin l1 r cond) (algLeftJoin l2 r cond) := by
  simp [algLeftJoin, algUnion, List.flatMap_append]

/-! ### MINUS Laws -/

theorem algMinus_nil_left (r : List Sol) (outerVars : List String := []) :
    algMinus [] r outerVars = [] := rfl

theorem algMinus_nil_right (l : List Sol) (outerVars : List String := []) :
    algMinus l [] outerVars = l := by
  simp [algMinus]

/-- SPARQL 1.1 MINUS with the unit table `[[]]` removes nothing because `dom([]) = ∅`
    is disjoint from every solution's domain. -/
theorem algMinus_unit_right (l : List Sol) (outerVars : List String := []) :
    algMinus l [[]] outerVars = l := by
  simp only [algMinus]
  apply List.filter_eq_self.mpr
  intro μ _
  have hany : μ.any (fun p => !outerVars.contains p.1 && (([] : Sol).lookup p.1).isSome) = false := by
    induction μ with
    | nil => rfl
    | cons p ps ih => simp [List.lookup, ih]
  simp [hany]

theorem algMinus_union_left (l1 l2 r : List Sol) (outerVars : List String := []) :
    algMinus (algUnion l1 l2) r outerVars =
    algUnion (algMinus l1 r outerVars) (algMinus l2 r outerVars) := by
  simp [algMinus, algUnion, List.filter_append]

theorem algMinus_length_le (l r : List Sol) (outerVars : List String := []) :
    (algMinus l r outerVars).length ≤ l.length :=
  List.length_filter_le _ l

/-! ### PROJECT Laws -/

theorem algProject_length (vs : List String) (xs : List Sol) :
    (algProject vs xs).length = xs.length :=
  List.length_map _

theorem algProject_nil_vars (xs : List Sol) :
    algProject [] xs = List.replicate xs.length [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [algProject, List.map_cons, List.filterMap_nil, List.length_cons,
      List.replicate_succ] at ih ⊢
    rw [ih]

theorem algProject_union (vs : List String) (l r : List Sol) :
    algProject vs (algUnion l r) = algUnion (algProject vs l) (algProject vs r) := by
  simp [algProject, algUnion, List.map_append]

private def projectOne (vs : List String) (μ : Sol) : Sol :=
  vs.filterMap fun v => (μ.lookup v).map (v, ·)

private theorem projectOne_dom (vs : List String) (μ : Sol) {v : String} {t : Term}
    (hmem : (v, t) ∈ projectOne vs μ) : v ∈ vs := by
  simp only [projectOne, List.mem_filterMap] at hmem
  rcases hmem with ⟨w, hw, hopt⟩
  cases h : μ.lookup w with
  | none => rw [h] at hopt; cases hopt
  | some u =>
    rw [h] at hopt
    dsimp only [Option.map] at hopt
    injection hopt with hpair
    injection hpair with hvw _
    exact hvw ▸ hw

private theorem projectOne_wf {vs : List String} (hnodup : vs.Nodup) (μ : Sol) :
    SolWellFormed (projectOne vs μ) := by
  induction vs with
  | nil => simp [projectOne, SolWellFormed]
  | cons v vs ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [projectOne, List.filterMap_cons]
    cases hl : μ.lookup v with
    | none => exact ih hnodup.2
    | some t =>
      dsimp only [Option.map]
      rw [SolWellFormed, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnodup.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨w, u⟩, hm, rfl⟩
      exact hnodup.1 (projectOne_dom vs μ hm)

private theorem projectOne_lookup {vs : List String} (hnodup : vs.Nodup) (μ : Sol) {v : String}
    (hv : v ∈ vs) : (projectOne vs μ).lookup v = μ.lookup v := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [projectOne, List.filterMap_cons]
    cases List.mem_cons.mp hv with
    | inl heq =>
      subst heq
      cases hl : μ.lookup v with
      | none =>
        rw [lookup_eq_none_iff]
        intro t hm
        exact hnodup.1 (projectOne_dom ws μ hm)
      | some t =>
        simp [List.lookup]
    | inr hws =>
      have hne : (v == w) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; subst heq; exact hnodup.1 hws
      cases hl : μ.lookup w with
      | none => exact ih hnodup.2 hws
      | some t =>
        dsimp only [Option.map]
        simp only [List.lookup, hne]
        exact ih hnodup.2 hws

theorem algProject_dom (vs : List String) (xs : List Sol) {μ' : Sol}
    (hmem : μ' ∈ algProject vs xs) {v : String} {t : Term} (hb : (v, t) ∈ μ') :
    v ∈ vs := by
  rcases List.mem_map.mp hmem with ⟨μ, _, rfl⟩
  exact projectOne_dom vs μ hb

theorem algProject_wf {vs : List String} (hnodup : vs.Nodup) (xs : List Sol) :
    ∀ μ' ∈ algProject vs xs, SolWellFormed μ' := by
  intro μ' hmem
  rcases List.mem_map.mp hmem with ⟨μ, _, rfl⟩
  exact projectOne_wf hnodup μ

theorem algProject_idem {vs : List String} (hnodup : vs.Nodup) (xs : List Sol) :
    algProject vs (algProject vs xs) = algProject vs xs := by
  simp only [algProject, List.map_map]
  apply List.map_congr_left
  intro μ _
  change projectOne vs (projectOne vs μ) = projectOne vs μ
  exact list_filterMap_congr fun v hv => by rw [projectOne_lookup hnodup μ hv]

/-! ### DISTINCT Laws -/

theorem algDistinct_nil : algDistinct [] = [] := rfl

theorem algDistinct_singleton (μ : Sol) : algDistinct [μ] = [μ] :=
  dedupBy_singleton _ μ

theorem algDistinct_idem (xs : List Sol) : algDistinct (algDistinct xs) = algDistinct xs :=
  dedupBy_idem _ xs

theorem algDistinct_length_le (xs : List Sol) : (algDistinct xs).length ≤ xs.length :=
  dedupBy_length_le _ xs

theorem algDistinct_nodup_keys (xs : List Sol) :
    ((algDistinct xs).map fun μ => (Sol.key μ).map fun (v, t) => (v, toString (repr t))).Nodup :=
  dedupBy_nodup_keys _ xs

theorem algDistinct_mem_subset (xs : List Sol) {μ : Sol} (h : μ ∈ algDistinct xs) : μ ∈ xs :=
  dedupBy_mem_subset _ xs h

theorem algDistinct_key_complete (xs : List Sol) {μ : Sol} (h : μ ∈ xs) :
    ∃ ν ∈ algDistinct xs,
      ((Sol.key ν).map fun (v, t) => (v, toString (repr t))) =
      ((Sol.key μ).map fun (v, t) => (v, toString (repr t))) :=
  dedupBy_key_complete _ xs h

/-! ### SLICE Laws -/

theorem algSliceArr_zero_none (rows : Array Sol) :
    algSliceArr 0 none rows = rows := by
  simp [algSliceArr, Array.extract_eq_self_of_le (Nat.le_refl _)]

theorem algSliceArr_limit_zero (off : Nat) (rows : Array Sol) :
    algSliceArr off (some 0) rows = #[] :=
  Array.eq_empty_of_size_eq_zero (by simp only [algSliceArr, Array.size_extract]; omega)

theorem algSliceArr_size_le_limit (off n : Nat) (rows : Array Sol) :
    (algSliceArr off (some n) rows).size ≤ n := by
  simp only [algSliceArr, Array.size_extract]
  omega

theorem algSliceArr_size_le (off : Nat) (lim : Option Nat) (rows : Array Sol) :
    (algSliceArr off lim rows).size ≤ rows.size := by
  cases lim with
  | none =>
    simp only [algSliceArr, Array.size_extract]
    omega
  | some n =>
    simp only [algSliceArr, Array.size_extract]
    omega

theorem algSliceArr_empty (off : Nat) (lim : Option Nat) :
    algSliceArr off lim #[] = #[] := by
  cases lim <;> exact Array.eq_empty_of_size_eq_zero (by simp [algSliceArr, Array.size_extract])

/-! ### ORDER BY Laws -/

theorem algOrderBy_length (le : Sol → Sol → Bool) (xs : List Sol) :
    (algOrderBy le xs).length = xs.length :=
  List.length_mergeSort xs

theorem algOrderBy_perm (le : Sol → Sol → Bool) (xs : List Sol) :
    List.Perm (algOrderBy le xs) xs :=
  List.mergeSort_perm xs le

end SparqlLaws

/-! ## Section 5: Gremlin `GraphWellFormed`, Adjacency & Traversal Laws -/

namespace GremlinLaws

open CypherLean.Gremlin

/-- Well-formedness invariant for an in-memory Gremlin property graph (`CypherLean.Gremlin.Graph`):
    1. `vIndex` is sound and complete for `vertices` (which entails unique vertex IDs).
    2. `eIndex` is sound and complete for `edges` (which entails unique edge IDs).
    3. Every edge's `outV` and `inV` are valid vertex indices.
    4. Vertex adjacency lists (`outE` / `inE`) agree exactly with edge endpoints (`outV` / `inV`). -/
structure GraphWellFormed (g : CypherLean.Gremlin.Graph) : Prop where
  vIndex_sound : ∀ k i, g.vIndex.get? k = some i →
    ∃ h : i < g.vertices.size, idKey g.vertices[i].id = k
  vIndex_complete : ∀ (i : Nat) (h : i < g.vertices.size),
    g.vIndex.get? (idKey g.vertices[i].id) = some i
  eIndex_sound : ∀ k i, g.eIndex.get? k = some i →
    ∃ h : i < g.edges.size, idKey g.edges[i].id = k
  eIndex_complete : ∀ (i : Nat) (h : i < g.edges.size),
    g.eIndex.get? (idKey g.edges[i].id) = some i
  edge_endpoints_valid : ∀ (e : Nat) (h : e < g.edges.size),
    g.edges[e].outV < g.vertices.size ∧ g.edges[e].inV < g.vertices.size
  outE_valid : ∀ (v : Nat) (hv : v < g.vertices.size), ∀ e ∈ g.vertices[v].outE,
    ∃ he : e < g.edges.size, g.edges[e].outV = v
  inE_valid : ∀ (v : Nat) (hv : v < g.vertices.size), ∀ e ∈ g.vertices[v].inE,
    ∃ he : e < g.edges.size, g.edges[e].inV = v
  edge_in_outE : ∀ (e : Nat) (he : e < g.edges.size) (hv : g.edges[e].outV < g.vertices.size),
    e ∈ g.vertices[g.edges[e].outV].outE
  edge_in_inE : ∀ (e : Nat) (he : e < g.edges.size) (hv : g.edges[e].inV < g.vertices.size),
    e ∈ g.vertices[g.edges[e].inV].inE

theorem wf_empty : GraphWellFormed {} :=
  { vIndex_sound := fun _ _ h => by simp at h
    vIndex_complete := fun i h => by simp at h
    eIndex_sound := fun _ _ h => by simp at h
    eIndex_complete := fun i h => by simp at h
    edge_endpoints_valid := fun e h => by simp at h
    outE_valid := fun v hv => by simp at hv
    inE_valid := fun v hv => by simp at hv
    edge_in_outE := fun e he => by simp at he
    edge_in_inE := fun e he => by simp at he }

/-! ### Unique IDs and Lookup Consistency (`vertex?` / `edge?`) -/

theorem wf_unique_vertex_ids {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {i j : Nat} (hi : i < g.vertices.size) (hj : j < g.vertices.size)
    (heq : idKey g.vertices[i].id = idKey g.vertices[j].id) : i = j := by
  have h1 := hwf.vIndex_complete i hi
  have h2 := hwf.vIndex_complete j hj
  rw [heq] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem wf_unique_edge_ids {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {i j : Nat} (hi : i < g.edges.size) (hj : j < g.edges.size)
    (heq : idKey g.edges[i].id = idKey g.edges[j].id) : i = j := by
  have h1 := hwf.eIndex_complete i hi
  have h2 := hwf.eIndex_complete j hj
  rw [heq] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem wf_vertex?_of_mem {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {i : Nat} (hi : i < g.vertices.size) :
    g.vertex? g.vertices[i].id = some g.vertices[i] := by
  simp only [Graph.vertex?, Graph.vertexIdx?, hwf.vIndex_complete i hi, Option.map_some]
  exact congrArg some (getElem!_pos g.vertices i hi)

theorem wf_edge?_of_mem {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {i : Nat} (hi : i < g.edges.size) :
    g.edge? g.edges[i].id = some g.edges[i] := by
  simp only [Graph.edge?, Graph.edgeIdx?, hwf.eIndex_complete i hi, Option.map_some]
  exact congrArg some (getElem!_pos g.edges i hi)

theorem wf_vertex?_some_iff {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    (id : Value) (v : VertexRec) :
    g.vertex? id = some v ↔
      ∃ (i : Nat) (h : i < g.vertices.size), g.vertices[i] = v ∧ idKey v.id = idKey id := by
  constructor
  · intro h
    simp only [Graph.vertex?, Graph.vertexIdx?] at h
    cases hidx : g.vIndex.get? (idKey id) with
    | none => rw [hidx] at h; cases h
    | some i =>
      rw [hidx] at h
      dsimp only [Option.map] at h
      injection h with hval
      rcases hwf.vIndex_sound (idKey id) i hidx with ⟨hi, hk⟩
      rw [getElem!_pos g.vertices i hi] at hval
      exact ⟨i, hi, hval, hval ▸ hk⟩
  · rintro ⟨i, hi, rfl, hk⟩
    simp only [Graph.vertex?, Graph.vertexIdx?, ← hk, hwf.vIndex_complete i hi, Option.map_some]
    exact congrArg some (getElem!_pos g.vertices i hi)

theorem wf_edge?_some_iff {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    (id : Value) (e : EdgeRec) :
    g.edge? id = some e ↔
      ∃ (i : Nat) (h : i < g.edges.size), g.edges[i] = e ∧ idKey e.id = idKey id := by
  constructor
  · intro h
    simp only [Graph.edge?, Graph.edgeIdx?] at h
    cases hidx : g.eIndex.get? (idKey id) with
    | none => rw [hidx] at h; cases h
    | some i =>
      rw [hidx] at h
      dsimp only [Option.map] at h
      injection h with hval
      rcases hwf.eIndex_sound (idKey id) i hidx with ⟨hi, hk⟩
      rw [getElem!_pos g.edges i hi] at hval
      exact ⟨i, hi, hval, hval ▸ hk⟩
  · rintro ⟨i, hi, rfl, hk⟩
    simp only [Graph.edge?, Graph.edgeIdx?, ← hk, hwf.eIndex_complete i hi, Option.map_some]
    exact congrArg some (getElem!_pos g.edges i hi)

/-! ### Preservation of `GraphWellFormed` under Graph Mutations -/

theorem bumpId_vertices (g : CypherLean.Gremlin.Graph) (id : Value) :
    (g.bumpId id).vertices = g.vertices := by
  unfold Graph.bumpId
  cases id with
  | num n =>
    cases n with
    | int k v => dsimp only; by_cases h : v ≥ g.nextId <;> simp [h]
    | _ => rfl
  | _ => rfl

theorem bumpId_edges (g : CypherLean.Gremlin.Graph) (id : Value) :
    (g.bumpId id).edges = g.edges := by
  unfold Graph.bumpId
  cases id with
  | num n =>
    cases n with
    | int k v => dsimp only; by_cases h : v ≥ g.nextId <;> simp [h]
    | _ => rfl
  | _ => rfl

theorem bumpId_vIndex (g : CypherLean.Gremlin.Graph) (id : Value) :
    (g.bumpId id).vIndex = g.vIndex := by
  unfold Graph.bumpId
  cases id with
  | num n =>
    cases n with
    | int k v => dsimp only; by_cases h : v ≥ g.nextId <;> simp [h]
    | _ => rfl
  | _ => rfl

theorem bumpId_eIndex (g : CypherLean.Gremlin.Graph) (id : Value) :
    (g.bumpId id).eIndex = g.eIndex := by
  unfold Graph.bumpId
  cases id with
  | num n =>
    cases n with
    | int k v => dsimp only; by_cases h : v ≥ g.nextId <;> simp [h]
    | _ => rfl
  | _ => rfl

theorem wf_bumpId {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g) (id : Value) :
    GraphWellFormed (g.bumpId id) :=
  { vIndex_sound := by rw [bumpId_vIndex, bumpId_vertices]; exact hwf.vIndex_sound
    vIndex_complete := by rw [bumpId_vIndex, bumpId_vertices]; exact hwf.vIndex_complete
    eIndex_sound := by rw [bumpId_eIndex, bumpId_edges]; exact hwf.eIndex_sound
    eIndex_complete := by rw [bumpId_eIndex, bumpId_edges]; exact hwf.eIndex_complete
    edge_endpoints_valid := by rw [bumpId_edges, bumpId_vertices]; exact hwf.edge_endpoints_valid
    outE_valid := by rw [bumpId_vertices, bumpId_edges]; exact hwf.outE_valid
    inE_valid := by rw [bumpId_vertices, bumpId_edges]; exact hwf.inE_valid
    edge_in_outE := by rw [bumpId_edges, bumpId_vertices]; exact hwf.edge_in_outE
    edge_in_inE := by rw [bumpId_edges, bumpId_vertices]; exact hwf.edge_in_inE }

theorem wf_freshId {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g) :
    GraphWellFormed (g.freshId).2 :=
  { vIndex_sound := hwf.vIndex_sound
    vIndex_complete := hwf.vIndex_complete
    eIndex_sound := hwf.eIndex_sound
    eIndex_complete := hwf.eIndex_complete
    edge_endpoints_valid := hwf.edge_endpoints_valid
    outE_valid := hwf.outE_valid
    inE_valid := hwf.inE_valid
    edge_in_outE := hwf.edge_in_outE
    edge_in_inE := hwf.edge_in_inE }

theorem freshId_nextId (g : CypherLean.Gremlin.Graph) :
    (g.freshId).2.nextId = g.nextId + 1 := rfl

private theorem addVertex_eq_ok_iff (g g' : CypherLean.Gremlin.Graph) (id : Value) (label : String) :
    g.addVertex id label = .ok g' ↔
      g.vIndex.get? (idKey id) = none ∧
      g' = { g.bumpId id with
               vertices := (g.bumpId id).vertices.push { id, label },
               vIndex := (g.bumpId id).vIndex.insert (idKey id) g.vertices.size } := by
  unfold Graph.addVertex Graph.vertexIdx?
  cases h : g.vIndex.get? (idKey id) with
  | some i =>
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Functor.map, Except.map]
  | none =>
    simp [bind, Except.bind, pure, Except.pure, Functor.map, Except.map, eq_comm]

private theorem addEdge_eq_ok_iff (g g' : CypherLean.Gremlin.Graph) (id : Value) (label : String)
    (outV inV : Nat) :
    g.addEdge id label outV inV = .ok g' ↔
      g.eIndex.get? (idKey id) = none ∧
      g' = { g.bumpId id with
               edges := (g.bumpId id).edges.push { id, label, outV, inV },
               vertices := ((g.bumpId id).vertices.modify outV
                 (fun v => { v with outE := v.outE.push g.edges.size })).modify inV
                 (fun v => { v with inE := v.inE.push g.edges.size }),
               eIndex := (g.bumpId id).eIndex.insert (idKey id) g.edges.size } := by
  unfold Graph.addEdge Graph.edgeIdx?
  cases h : g.eIndex.get? (idKey id) with
  | some i =>
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Functor.map, Except.map]
  | none =>
    simp [bind, Except.bind, pure, Except.pure, Functor.map, Except.map, eq_comm]

theorem wf_addVertex {g g' : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {id : Value} {label : String} (hadd : g.addVertex id label = .ok g') :
    GraphWellFormed g' := by
  rcases (addVertex_eq_ok_iff g g' id label).mp hadd with ⟨hnone, rfl⟩
  refine
    { vIndex_sound := ?_
      vIndex_complete := ?_
      eIndex_sound := ?_
      eIndex_complete := ?_
      edge_endpoints_valid := ?_
      outE_valid := ?_
      inE_valid := ?_
      edge_in_outE := ?_
      edge_in_inE := ?_ }
  · intro k i hi
    simp only [bumpId_vIndex, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hi
    by_cases hk : (idKey id == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      have hlt : g.vertices.size < ((g.bumpId id).vertices.push { id, label }).size := by
        simp [bumpId_vertices]
      refine ⟨hlt, ?_⟩
      rw [Array.getElem_push]
      simp [bumpId_vertices, beq_iff_eq.mp hk]
    · simp only [hk, ↓reduceIte] at hi
      rw [← Std.HashMap.get?_eq_getElem?] at hi
      rcases hwf.vIndex_sound k i hi with ⟨hlt, hkey⟩
      have hlt' : i < ((g.bumpId id).vertices.push { id, label }).size := by
        simp [bumpId_vertices]; omega
      refine ⟨hlt', ?_⟩
      rw [Array.getElem_push]
      simp [bumpId_vertices, hlt, hkey]
  · intro i hi
    simp only [bumpId_vertices, Array.size_push] at hi
    simp only [bumpId_vIndex, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    rw [Array.getElem_push]
    by_cases hlt : i < g.vertices.size
    · simp only [bumpId_vertices, hlt, ↓reduceDIte]
      have hneq : (idKey id == idKey g.vertices[i].id) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hc := hwf.vIndex_complete i hlt
        rw [← heq, hnone] at hc
        simp at hc
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
      exact hwf.vIndex_complete i hlt
    · have heq : i = g.vertices.size := by omega
      subst heq
      simp [bumpId_vertices]
  · intro k i hi
    rw [bumpId_eIndex] at hi
    rcases hwf.eIndex_sound k i hi with ⟨hlt, hk⟩
    exact ⟨by rw [bumpId_edges]; exact hlt, by simp [bumpId_edges, hk]⟩
  · intro i hi
    rw [bumpId_eIndex]
    rw [bumpId_edges] at hi
    simp only [bumpId_edges]
    exact hwf.eIndex_complete i hi
  · intro e he
    rw [bumpId_edges] at he
    simp only [bumpId_edges, bumpId_vertices, Array.size_push]
    have ⟨h1, h2⟩ := hwf.edge_endpoints_valid e he
    exact ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2⟩
  · intro v hv e he
    simp only [bumpId_vertices, Array.size_push] at hv
    rw [Array.getElem_push] at he
    by_cases hlt : v < g.vertices.size
    · simp only [bumpId_vertices, hlt, ↓reduceDIte] at he
      rcases hwf.outE_valid v hlt e he with ⟨hlt_e, hout⟩
      exact ⟨by rw [bumpId_edges]; exact hlt_e, by simp [bumpId_edges, hout]⟩
    · simp only [bumpId_vertices, hlt, ↓reduceDIte] at he
      simp at he
  · intro v hv e he
    simp only [bumpId_vertices, Array.size_push] at hv
    rw [Array.getElem_push] at he
    by_cases hlt : v < g.vertices.size
    · simp only [bumpId_vertices, hlt, ↓reduceDIte] at he
      rcases hwf.inE_valid v hlt e he with ⟨hlt_e, hin⟩
      exact ⟨by rw [bumpId_edges]; exact hlt_e, by simp [bumpId_edges, hin]⟩
    · simp only [bumpId_vertices, hlt, ↓reduceDIte] at he
      simp at he
  · intro e he hv
    rw [bumpId_edges] at he
    have hout := (hwf.edge_endpoints_valid e he).1
    rw [Array.getElem_push]
    simp only [bumpId_edges, bumpId_vertices, hout, ↓reduceDIte]
    exact hwf.edge_in_outE e he hout
  · intro e he hv
    rw [bumpId_edges] at he
    have hin := (hwf.edge_endpoints_valid e he).2
    rw [Array.getElem_push]
    simp only [bumpId_edges, bumpId_vertices, hin, ↓reduceDIte]
    exact hwf.edge_in_inE e he hin

theorem addVertex_size {g g' : CypherLean.Gremlin.Graph} {id : Value} {label : String}
    (hadd : g.addVertex id label = .ok g') :
    g'.vertices.size = g.vertices.size + 1 := by
  rcases (addVertex_eq_ok_iff g g' id label).mp hadd with ⟨_, rfl⟩
  simp [bumpId_vertices]

theorem addVertex_lookup {g g' : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {id : Value} {label : String} (hadd : g.addVertex id label = .ok g') :
    g'.vertex? id = some { id, label } := by
  have hwf' := wf_addVertex hwf hadd
  rcases (addVertex_eq_ok_iff g g' id label).mp hadd with ⟨_, rfl⟩
  have hlast : g.vertices.size < ((g.bumpId id).vertices.push { id, label }).size := by
    simp [bumpId_vertices]
  have hrec : ((g.bumpId id).vertices.push { id, label })[g.vertices.size] = { id, label } := by
    rw [Array.getElem_push]
    simp [bumpId_vertices]
  have hl := wf_vertex?_of_mem hwf' hlast
  rw [hrec] at hl
  exact hl

theorem wf_addEdge {g g' : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {id : Value} {label : String} {outV inV : Nat}
    (hout : outV < g.vertices.size) (hin : inV < g.vertices.size)
    (hadd : g.addEdge id label outV inV = .ok g') :
    GraphWellFormed g' := by
  rcases (addEdge_eq_ok_iff g g' id label outV inV).mp hadd with ⟨hnone, rfl⟩
  have hvs_size :
      (((g.bumpId id).vertices.modify outV (fun v => { v with outE := v.outE.push g.edges.size })).modify
        inV (fun v => { v with inE := v.inE.push g.edges.size })).size = g.vertices.size := by
    simp [bumpId_vertices]
  have hvs_id : ∀ (i : Nat) (hi : i < g.vertices.size),
      ((((g.bumpId id).vertices.modify outV (fun v => { v with outE := v.outE.push g.edges.size })).modify
        inV (fun v => { v with inE := v.inE.push g.edges.size }))[i]'(by rw [hvs_size]; exact hi)).id =
      g.vertices[i].id := by
    intro i hi
    rw [Array.getElem_modify]
    split
    · rw [Array.getElem_modify]; split <;> simp [bumpId_vertices]
    · rw [Array.getElem_modify]; split <;> simp [bumpId_vertices]
  have hvs_outE : ∀ (i : Nat) (hi : i < g.vertices.size),
      ((((g.bumpId id).vertices.modify outV (fun v => { v with outE := v.outE.push g.edges.size })).modify
        inV (fun v => { v with inE := v.inE.push g.edges.size }))[i]'(by rw [hvs_size]; exact hi)).outE =
      if outV = i then g.vertices[i].outE.push g.edges.size else g.vertices[i].outE := by
    intro i hi
    rw [Array.getElem_modify]
    split
    · rw [Array.getElem_modify]; split <;> simp [bumpId_vertices]
    · rw [Array.getElem_modify]; split <;> simp [bumpId_vertices]
  have hvs_inE : ∀ (i : Nat) (hi : i < g.vertices.size),
      ((((g.bumpId id).vertices.modify outV (fun v => { v with outE := v.outE.push g.edges.size })).modify
        inV (fun v => { v with inE := v.inE.push g.edges.size }))[i]'(by rw [hvs_size]; exact hi)).inE =
      if inV = i then g.vertices[i].inE.push g.edges.size else g.vertices[i].inE := by
    intro i hi
    rw [Array.getElem_modify]
    split
    · rw [Array.getElem_modify]; split <;> simp [bumpId_vertices]
    · rw [Array.getElem_modify]; split <;> simp [bumpId_vertices]
  refine
    { vIndex_sound := ?_
      vIndex_complete := ?_
      eIndex_sound := ?_
      eIndex_complete := ?_
      edge_endpoints_valid := ?_
      outE_valid := ?_
      inE_valid := ?_
      edge_in_outE := ?_
      edge_in_inE := ?_ }
  · intro k i hi
    rw [bumpId_vIndex] at hi
    rcases hwf.vIndex_sound k i hi with ⟨hlt, hk⟩
    refine ⟨by rw [hvs_size]; exact hlt, ?_⟩
    rw [hvs_id i hlt]
    exact hk
  · intro i hi
    have hlt : i < g.vertices.size := by rwa [hvs_size] at hi
    rw [bumpId_vIndex, hvs_id i hlt]
    exact hwf.vIndex_complete i hlt
  · intro k i hi
    simp only [bumpId_eIndex, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hi
    by_cases hk : (idKey id == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      have hlt : g.edges.size < ((g.bumpId id).edges.push { id, label, outV, inV }).size := by
        simp [bumpId_edges]
      refine ⟨hlt, ?_⟩
      rw [Array.getElem_push]
      simp [bumpId_edges, beq_iff_eq.mp hk]
    · simp only [hk, ↓reduceIte] at hi
      rw [← Std.HashMap.get?_eq_getElem?] at hi
      rcases hwf.eIndex_sound k i hi with ⟨hlt, hkey⟩
      have hlt' : i < ((g.bumpId id).edges.push { id, label, outV, inV }).size := by
        simp [bumpId_edges]; omega
      refine ⟨hlt', ?_⟩
      rw [Array.getElem_push]
      simp [bumpId_edges, hlt, hkey]
  · intro i hi
    simp only [bumpId_edges, Array.size_push] at hi
    simp only [bumpId_eIndex, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    rw [Array.getElem_push]
    by_cases hlt : i < g.edges.size
    · simp only [bumpId_edges, hlt, ↓reduceDIte]
      have hneq : (idKey id == idKey g.edges[i].id) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hc := hwf.eIndex_complete i hlt
        rw [← heq, hnone] at hc
        simp at hc
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
      exact hwf.eIndex_complete i hlt
    · have heq : i = g.edges.size := by omega
      subst heq
      simp [bumpId_edges]
  · intro e he
    rw [hvs_size]
    simp only [bumpId_edges, Array.size_push] at he
    rw [Array.getElem_push]
    by_cases hlt : e < g.edges.size
    · simp only [bumpId_edges, hlt, ↓reduceDIte]
      exact hwf.edge_endpoints_valid e hlt
    · simp only [bumpId_edges, hlt, ↓reduceDIte]
      exact ⟨hout, hin⟩
  · intro v hv e he
    have hv' : v < g.vertices.size := by rwa [hvs_size] at hv
    rw [hvs_outE v hv'] at he
    by_cases hvo : outV = v
    · simp only [hvo, ↓reduceIte, Array.mem_push] at he
      cases he with
      | inl hold =>
        rcases hwf.outE_valid v hv' e hold with ⟨hlt_e, heq⟩
        refine ⟨by simp [bumpId_edges]; omega, ?_⟩
        rw [Array.getElem_push]
        simp [bumpId_edges, hlt_e, heq]
      | inr hnew =>
        subst hnew
        refine ⟨by simp [bumpId_edges], ?_⟩
        rw [Array.getElem_push]
        simp [bumpId_edges, hvo]
    · simp only [hvo, ↓reduceIte] at he
      rcases hwf.outE_valid v hv' e he with ⟨hlt_e, heq⟩
      refine ⟨by simp [bumpId_edges]; omega, ?_⟩
      rw [Array.getElem_push]
      simp [bumpId_edges, hlt_e, heq]
  · intro v hv e he
    have hv' : v < g.vertices.size := by rwa [hvs_size] at hv
    rw [hvs_inE v hv'] at he
    by_cases hvi : inV = v
    · simp only [hvi, ↓reduceIte, Array.mem_push] at he
      cases he with
      | inl hold =>
        rcases hwf.inE_valid v hv' e hold with ⟨hlt_e, heq⟩
        refine ⟨by simp [bumpId_edges]; omega, ?_⟩
        rw [Array.getElem_push]
        simp [bumpId_edges, hlt_e, heq]
      | inr hnew =>
        subst hnew
        refine ⟨by simp [bumpId_edges], ?_⟩
        rw [Array.getElem_push]
        simp [bumpId_edges, hvi]
    · simp only [hvi, ↓reduceIte] at he
      rcases hwf.inE_valid v hv' e he with ⟨hlt_e, heq⟩
      refine ⟨by simp [bumpId_edges]; omega, ?_⟩
      rw [Array.getElem_push]
      simp [bumpId_edges, hlt_e, heq]
  · intro e he hv
    simp only [bumpId_edges, Array.size_push] at he
    have hv' : (((g.bumpId id).edges.push { id, label, outV, inV })[e]).outV < g.vertices.size := by
      rwa [hvs_size] at hv
    rw [hvs_outE _ hv']
    have he_eq : ((g.bumpId id).edges.push { id, label, outV, inV })[e] =
        if h : e < g.edges.size then g.edges[e] else { id, label, outV, inV } := by
      rw [Array.getElem_push]; simp [bumpId_edges]
    by_cases hlt : e < g.edges.size
    · have hout_eq : (((g.bumpId id).edges.push { id, label, outV, inV })[e]).outV = g.edges[e].outV := by
        rw [he_eq, dif_pos hlt]
      revert hv'; rw [hout_eq]; intro hv'
      have hm := hwf.edge_in_outE e hlt (hwf.edge_endpoints_valid e hlt).1
      split
      · exact Array.mem_push.mpr (Or.inl hm)
      · exact hm
    · have heq : e = g.edges.size := by omega
      subst heq
      have hout_eq : (((g.bumpId id).edges.push { id, label, outV, inV })[g.edges.size]).outV = outV := by
        rw [he_eq, dif_neg hlt]
      revert hv'; rw [hout_eq]; intro hv'
      simp only [↓reduceIte]
      exact Array.mem_push.mpr (Or.inr rfl)
  · intro e he hv
    simp only [bumpId_edges, Array.size_push] at he
    have hv' : (((g.bumpId id).edges.push { id, label, outV, inV })[e]).inV < g.vertices.size := by
      rwa [hvs_size] at hv
    rw [hvs_inE _ hv']
    have he_eq : ((g.bumpId id).edges.push { id, label, outV, inV })[e] =
        if h : e < g.edges.size then g.edges[e] else { id, label, outV, inV } := by
      rw [Array.getElem_push]; simp [bumpId_edges]
    by_cases hlt : e < g.edges.size
    · have hin_eq : (((g.bumpId id).edges.push { id, label, outV, inV })[e]).inV = g.edges[e].inV := by
        rw [he_eq, dif_pos hlt]
      revert hv'; rw [hin_eq]; intro hv'
      have hm := hwf.edge_in_inE e hlt (hwf.edge_endpoints_valid e hlt).2
      split
      · exact Array.mem_push.mpr (Or.inl hm)
      · exact hm
    · have heq : e = g.edges.size := by omega
      subst heq
      have hin_eq : (((g.bumpId id).edges.push { id, label, outV, inV })[g.edges.size]).inV = inV := by
        rw [he_eq, dif_neg hlt]
      revert hv'; rw [hin_eq]; intro hv'
      simp only [↓reduceIte]
      exact Array.mem_push.mpr (Or.inr rfl)

theorem addEdge_size {g g' : CypherLean.Gremlin.Graph} {id : Value} {label : String}
    {outV inV : Nat} (hadd : g.addEdge id label outV inV = .ok g') :
    g'.edges.size = g.edges.size + 1 := by
  rcases (addEdge_eq_ok_iff g g' id label outV inV).mp hadd with ⟨_, rfl⟩
  simp [bumpId_edges]

theorem addEdge_lookup {g g' : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {id : Value} {label : String} {outV inV : Nat}
    (hout : outV < g.vertices.size) (hin : inV < g.vertices.size)
    (hadd : g.addEdge id label outV inV = .ok g') :
    g'.edge? id = some { id, label, outV, inV } := by
  have hwf' := wf_addEdge hwf hout hin hadd
  rcases (addEdge_eq_ok_iff g g' id label outV inV).mp hadd with ⟨_, rfl⟩
  have hlast : g.edges.size < ((g.bumpId id).edges.push { id, label, outV, inV }).size := by
    simp [bumpId_edges]
  have hrec : ((g.bumpId id).edges.push { id, label, outV, inV })[g.edges.size] =
      { id, label, outV, inV } := by
    rw [Array.getElem_push]
    simp [bumpId_edges]
  have hl := wf_edge?_of_mem hwf' hlast
  rw [hrec] at hl
  exact hl

theorem wf_setEdgeProp {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    (ei : Nat) (k : String) (v : Value) :
    GraphWellFormed (g.setEdgeProp ei k v) := by
  have he_sz : (g.setEdgeProp ei k v).edges.size = g.edges.size := by
    simp [Graph.setEdgeProp]
  have he_id : ∀ (i : Nat) (hi : i < (g.setEdgeProp ei k v).edges.size),
      (g.setEdgeProp ei k v).edges[i].id = (g.edges[i]'(he_sz ▸ hi)).id := by
    intro i hi
    change ((g.edges.modify ei fun e => { e with props := (e.props.filter (·.1 != k)).push (k, v) })[i]).id = _
    rw [Array.getElem_modify]; split <;> rfl
  have he_outV : ∀ (i : Nat) (hi : i < (g.setEdgeProp ei k v).edges.size),
      (g.setEdgeProp ei k v).edges[i].outV = (g.edges[i]'(he_sz ▸ hi)).outV := by
    intro i hi
    change ((g.edges.modify ei fun e => { e with props := (e.props.filter (·.1 != k)).push (k, v) })[i]).outV = _
    rw [Array.getElem_modify]; split <;> rfl
  have he_inV : ∀ (i : Nat) (hi : i < (g.setEdgeProp ei k v).edges.size),
      (g.setEdgeProp ei k v).edges[i].inV = (g.edges[i]'(he_sz ▸ hi)).inV := by
    intro i hi
    change ((g.edges.modify ei fun e => { e with props := (e.props.filter (·.1 != k)).push (k, v) })[i]).inV = _
    rw [Array.getElem_modify]; split <;> rfl
  refine
    { vIndex_sound := hwf.vIndex_sound
      vIndex_complete := hwf.vIndex_complete
      eIndex_sound := fun key idx h => by
        rcases hwf.eIndex_sound key idx h with ⟨hlt, hk⟩
        have hlt' : idx < (g.setEdgeProp ei k v).edges.size := by rw [he_sz]; exact hlt
        exact ⟨hlt', by rw [he_id idx hlt']; exact hk⟩
      eIndex_complete := fun idx hi => by
        rw [he_id idx hi]
        exact hwf.eIndex_complete idx (he_sz ▸ hi)
      edge_endpoints_valid := fun e he => by
        rw [he_outV e he, he_inV e he]
        exact hwf.edge_endpoints_valid e (he_sz ▸ he)
      outE_valid := fun u hu e hm => by
        rcases hwf.outE_valid u hu e hm with ⟨hlt, hout⟩
        have hlt' : e < (g.setEdgeProp ei k v).edges.size := by rw [he_sz]; exact hlt
        exact ⟨hlt', by rw [he_outV e hlt']; exact hout⟩
      inE_valid := fun u hu e hm => by
        rcases hwf.inE_valid u hu e hm with ⟨hlt, hin⟩
        have hlt' : e < (g.setEdgeProp ei k v).edges.size := by rw [he_sz]; exact hlt
        exact ⟨hlt', by rw [he_inV e hlt']; exact hin⟩
      edge_in_outE := fun e he hv => by
        have hout := he_outV e he
        revert hv
        rw [hout]
        intro hv
        exact hwf.edge_in_outE e (he_sz ▸ he) hv
      edge_in_inE := fun e he hv => by
        have hin := he_inV e he
        revert hv
        rw [hin]
        intro hv
        exact hwf.edge_in_inE e (he_sz ▸ he) hv }

/-! ### Graph Adjacency & Traversal Helpers (`outEdges` / `inEdges` / `bothEdges`) -/

def outEdges (g : CypherLean.Gremlin.Graph) (vi : Nat) : Array EdgeRec :=
  match g.vertices[vi]? with
  | some vr => vr.outE.filterMap (g.edges[·]?)
  | none => #[]

def inEdges (g : CypherLean.Gremlin.Graph) (vi : Nat) : Array EdgeRec :=
  match g.vertices[vi]? with
  | some vr => vr.inE.filterMap (g.edges[·]?)
  | none => #[]

def bothEdges (g : CypherLean.Gremlin.Graph) (vi : Nat) : Array EdgeRec :=
  outEdges g vi ++ inEdges g vi

def outVertices (g : CypherLean.Gremlin.Graph) (vi : Nat) : Array VertexRec :=
  (outEdges g vi).filterMap (fun e => g.vertices[e.inV]?)

def inVertices (g : CypherLean.Gremlin.Graph) (vi : Nat) : Array VertexRec :=
  (inEdges g vi).filterMap (fun e => g.vertices[e.outV]?)

def bothVertices (g : CypherLean.Gremlin.Graph) (vi : Nat) : Array VertexRec :=
  outVertices g vi ++ inVertices g vi

def hasLabelVertices (lbl : String) (vs : Array VertexRec) : Array VertexRec :=
  vs.filter (·.label == lbl)

def hasLabelEdges (lbl : String) (es : Array EdgeRec) : Array EdgeRec :=
  es.filter (·.label == lbl)

private theorem mem_array_filterMap {α β : Type _} {xs : Array α} {f : α → Option β} {y : β} :
    y ∈ xs.filterMap f ↔ ∃ x ∈ xs, f x = some y := by
  constructor
  · intro hy
    have hy1 : y ∈ (xs.filterMap f).toList := Array.mem_def.mp hy
    rw [Array.toList_filterMap] at hy1
    rcases List.mem_filterMap.mp hy1 with ⟨x, hx, hfx⟩
    exact ⟨x, Array.mem_def.mpr hx, hfx⟩
  · rintro ⟨x, hx, hfx⟩
    apply Array.mem_def.mpr
    rw [Array.toList_filterMap]
    exact List.mem_filterMap.mpr ⟨x, Array.mem_def.mp hx, hfx⟩

theorem outEdges_sound {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {vi : Nat} {e : EdgeRec} (he : e ∈ outEdges g vi) :
    e ∈ g.edges ∧ e.outV = vi ∧ e.inV < g.vertices.size ∧ g.edge? e.id = some e := by
  unfold outEdges at he
  cases hvr : g.vertices[vi]? with
  | none => rw [hvr] at he; simp at he
  | some vr =>
    rw [hvr] at he
    dsimp only at he
    have hvi : vi < g.vertices.size := by
      cases Nat.lt_or_ge vi g.vertices.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hvr; simp at hvr
    rw [Array.getElem?_eq_getElem hvi] at hvr
    injection hvr with hvr_eq; subst hvr_eq
    rcases mem_array_filterMap.mp he with ⟨ei, hei_mem, hei_get⟩
    rcases hwf.outE_valid vi hvi ei hei_mem with ⟨hei_lt, hout⟩
    rw [Array.getElem?_eq_getElem hei_lt] at hei_get
    injection hei_get with he_eq; subst he_eq
    refine ⟨Array.getElem_mem hei_lt, hout, (hwf.edge_endpoints_valid ei hei_lt).2,
            wf_edge?_of_mem hwf hei_lt⟩

theorem inEdges_sound {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {vi : Nat} {e : EdgeRec} (he : e ∈ inEdges g vi) :
    e ∈ g.edges ∧ e.inV = vi ∧ e.outV < g.vertices.size ∧ g.edge? e.id = some e := by
  unfold inEdges at he
  cases hvr : g.vertices[vi]? with
  | none => rw [hvr] at he; simp at he
  | some vr =>
    rw [hvr] at he
    dsimp only at he
    have hvi : vi < g.vertices.size := by
      cases Nat.lt_or_ge vi g.vertices.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hvr; simp at hvr
    rw [Array.getElem?_eq_getElem hvi] at hvr
    injection hvr with hvr_eq; subst hvr_eq
    rcases mem_array_filterMap.mp he with ⟨ei, hei_mem, hei_get⟩
    rcases hwf.inE_valid vi hvi ei hei_mem with ⟨hei_lt, hin⟩
    rw [Array.getElem?_eq_getElem hei_lt] at hei_get
    injection hei_get with he_eq; subst he_eq
    refine ⟨Array.getElem_mem hei_lt, hin, (hwf.edge_endpoints_valid ei hei_lt).1,
            wf_edge?_of_mem hwf hei_lt⟩

theorem bothEdges_sound {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {vi : Nat} {e : EdgeRec} (he : e ∈ bothEdges g vi) :
    e ∈ g.edges ∧ (e.outV = vi ∨ e.inV = vi) ∧ g.edge? e.id = some e := by
  simp only [bothEdges, Array.mem_append] at he
  cases he with
  | inl ho =>
    rcases outEdges_sound hwf ho with ⟨hm, hout, _, hl⟩
    exact ⟨hm, Or.inl hout, hl⟩
  | inr hi =>
    rcases inEdges_sound hwf hi with ⟨hm, hin, _, hl⟩
    exact ⟨hm, Or.inr hin, hl⟩

theorem outEdges_complete {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {ei : Nat} (hei : ei < g.edges.size) :
    g.edges[ei] ∈ outEdges g g.edges[ei].outV := by
  have hv := (hwf.edge_endpoints_valid ei hei).1
  unfold outEdges
  rw [Array.getElem?_eq_getElem hv]
  exact mem_array_filterMap.mpr ⟨ei, hwf.edge_in_outE ei hei hv, Array.getElem?_eq_getElem hei⟩

theorem inEdges_complete {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {ei : Nat} (hei : ei < g.edges.size) :
    g.edges[ei] ∈ inEdges g g.edges[ei].inV := by
  have hv := (hwf.edge_endpoints_valid ei hei).2
  unfold inEdges
  rw [Array.getElem?_eq_getElem hv]
  exact mem_array_filterMap.mpr ⟨ei, hwf.edge_in_inE ei hei hv, Array.getElem?_eq_getElem hei⟩

theorem bothEdges_size (g : CypherLean.Gremlin.Graph) (vi : Nat) :
    (bothEdges g vi).size = (outEdges g vi).size + (inEdges g vi).size :=
  Array.size_append

/-- Handshaking duality in a well-formed graph: an edge `e` leaves `u` toward `v` iff
    `e` enters `v` from `u`. -/
theorem outEdges_inEdges_handshaking {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {u v : Nat} {e : EdgeRec} :
    (e ∈ outEdges g u ∧ e.inV = v) ↔ (e ∈ inEdges g v ∧ e.outV = u) := by
  constructor
  · rintro ⟨ho, hinv⟩
    rcases outEdges_sound hwf ho with ⟨hmem, houtv, _, _⟩
    rcases Array.mem_iff_getElem.mp hmem with ⟨ei, hei, rfl⟩
    refine ⟨?_, houtv⟩
    rw [← hinv]
    exact inEdges_complete hwf hei
  · rintro ⟨hi, houtv⟩
    rcases inEdges_sound hwf hi with ⟨hmem, hinv, _, _⟩
    rcases Array.mem_iff_getElem.mp hmem with ⟨ei, hei, rfl⟩
    refine ⟨?_, hinv⟩
    rw [← houtv]
    exact outEdges_complete hwf hei

theorem outVertices_sound {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {vi : Nat} {v : VertexRec} (hv : v ∈ outVertices g vi) :
    v ∈ g.vertices ∧ g.vertex? v.id = some v := by
  rcases mem_array_filterMap.mp hv with ⟨e, he, hget⟩
  rcases outEdges_sound hwf he with ⟨_, _, hinv, _⟩
  rw [Array.getElem?_eq_getElem hinv] at hget
  injection hget with heq; subst heq
  exact ⟨Array.getElem_mem hinv, wf_vertex?_of_mem hwf hinv⟩

theorem inVertices_sound {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {vi : Nat} {v : VertexRec} (hv : v ∈ inVertices g vi) :
    v ∈ g.vertices ∧ g.vertex? v.id = some v := by
  rcases mem_array_filterMap.mp hv with ⟨e, he, hget⟩
  rcases inEdges_sound hwf he with ⟨_, _, houtv, _⟩
  rw [Array.getElem?_eq_getElem houtv] at hget
  injection hget with heq; subst heq
  exact ⟨Array.getElem_mem houtv, wf_vertex?_of_mem hwf houtv⟩

theorem bothVertices_sound {g : CypherLean.Gremlin.Graph} (hwf : GraphWellFormed g)
    {vi : Nat} {v : VertexRec} (hv : v ∈ bothVertices g vi) :
    v ∈ g.vertices ∧ g.vertex? v.id = some v := by
  simp only [bothVertices, Array.mem_append] at hv
  cases hv with
  | inl h => exact outVertices_sound hwf h
  | inr h => exact inVertices_sound hwf h

/-! ### `hasLabel` and `filter` Invariants -/

theorem hasLabelVertices_mem (lbl : String) (vs : Array VertexRec) {v : VertexRec}
    (hv : v ∈ hasLabelVertices lbl vs) : v ∈ vs ∧ v.label = lbl := by
  simp only [hasLabelVertices, Array.mem_filter, beq_iff_eq] at hv
  exact hv

theorem hasLabelVertices_idem (lbl : String) (vs : Array VertexRec) :
    hasLabelVertices lbl (hasLabelVertices lbl vs) = hasLabelVertices lbl vs := by
  simp only [hasLabelVertices, Array.filter_filter]
  congr 1; funext v; exact Bool.and_self _

theorem hasLabelVertices_size_le (lbl : String) (vs : Array VertexRec) :
    (hasLabelVertices lbl vs).size ≤ vs.size :=
  Array.size_filter_le

theorem hasLabelEdges_mem (lbl : String) (es : Array EdgeRec) {e : EdgeRec}
    (he : e ∈ hasLabelEdges lbl es) : e ∈ es ∧ e.label = lbl := by
  simp only [hasLabelEdges, Array.mem_filter, beq_iff_eq] at he
  exact he

theorem hasLabelEdges_idem (lbl : String) (es : Array EdgeRec) :
    hasLabelEdges lbl (hasLabelEdges lbl es) = hasLabelEdges lbl es := by
  simp only [hasLabelEdges, Array.filter_filter]
  congr 1; funext e; exact Bool.and_self _

theorem hasLabelEdges_size_le (lbl : String) (es : Array EdgeRec) :
    (hasLabelEdges lbl es).size ≤ es.size :=
  Array.size_filter_le

theorem filterArr_true (xs : Array α) : xs.filter (fun _ => true) = xs := by
  simp

theorem filterArr_false (xs : Array α) : xs.filter (fun _ => false) = #[] := by
  simp

theorem filterArr_idem (p : α → Bool) (xs : Array α) :
    (xs.filter p).filter p = xs.filter p := by
  rw [Array.filter_filter]
  congr 1; funext x; exact Bool.and_self _

theorem filterArr_comm (p q : α → Bool) (xs : Array α) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  rw [Array.filter_filter, Array.filter_filter]
  congr 1; funext x; exact Bool.and_comm _ _

theorem filterArr_size_le (p : α → Bool) (xs : Array α) :
    (xs.filter p).size ≤ xs.size :=
  Array.size_filter_le

/-! ### Gremlin `dedup`, `range`, `limit`, `skip`, `tail` Laws -/

/-- Total Gremlin `dedup` on a value stream keyed by `Value.hashKey`, matching `Semantics.lean`. -/
def gremlinDedup (xs : List Value) : List Value :=
  dedupBy Value.hashKey xs

theorem gremlinDedup_idem (xs : List Value) :
    gremlinDedup (gremlinDedup xs) = gremlinDedup xs :=
  dedupBy_idem Value.hashKey xs

theorem gremlinDedup_length_le (xs : List Value) :
    (gremlinDedup xs).length ≤ xs.length :=
  dedupBy_length_le Value.hashKey xs

theorem gremlinDedup_nodup_keys (xs : List Value) :
    ((gremlinDedup xs).map Value.hashKey).Nodup :=
  dedupBy_nodup_keys Value.hashKey xs

theorem gremlinDedup_mem_subset (xs : List Value) {v : Value} (h : v ∈ gremlinDedup xs) :
    v ∈ xs :=
  dedupBy_mem_subset Value.hashKey xs h

theorem gremlinDedup_key_complete (xs : List Value) {v : Value} (h : v ∈ xs) :
    ∃ w ∈ gremlinDedup xs, w.hashKey = v.hashKey :=
  dedupBy_key_complete Value.hashKey xs h

/-- Total `range(lo, hi)` matching `rangeOf` in `CypherLean/Gremlin/Semantics.lean`. -/
def gremlinRange (xs : Array α) (lo hi : Int) : Array α :=
  let lo := max lo 0
  let hi := if hi < 0 then xs.size else min hi.toNat xs.size
  if lo.toNat ≥ hi then #[] else xs.extract lo.toNat hi

/-- Total `limit(n)` (`range(0, n)`). -/
def gremlinLimit (xs : Array α) (n : Nat) : Array α :=
  gremlinRange xs 0 n

/-- Total `skip(n)` (`range(n, -1)`). -/
def gremlinSkip (xs : Array α) (n : Nat) : Array α :=
  gremlinRange xs n (-1)

/-- Total `tail(n)` matching `Semantics.lean` line 2134. -/
def gremlinTail (xs : Array α) (n : Nat) : Array α :=
  xs.extract (xs.size - min n xs.size) xs.size

theorem gremlinRange_size_le (xs : Array α) (lo hi : Int) :
    (gremlinRange xs lo hi).size ≤ xs.size := by
  unfold gremlinRange
  dsimp only
  by_cases hneg : hi < 0
  · simp only [hneg, ↓reduceIte]
    split
    · simp
    · simp only [Array.size_extract]; omega
  · simp only [hneg, ↓reduceIte]
    split
    · simp
    · simp only [Array.size_extract]; omega

theorem gremlinRange_full_id (xs : Array α) :
    gremlinRange xs 0 (-1) = xs := by
  unfold gremlinRange
  dsimp only
  by_cases h : xs.size = 0
  · simp [h, Array.eq_empty_of_size_eq_zero h]
  · have hlt : ¬(0 ≥ xs.size) := by omega
    simp [hlt, Array.extract_eq_self_of_le (Nat.le_refl _)]

theorem gremlinRange_empty_of_ge (xs : Array α) {lo hi : Int} (hhi : 0 ≤ hi) (hge : hi ≤ lo) :
    gremlinRange xs lo hi = #[] := by
  unfold gremlinRange
  dsimp only
  have hnotneg : ¬(hi < 0) := by omega
  simp only [hnotneg, ↓reduceIte]
  have hcmp : (max lo 0).toNat ≥ min hi.toNat xs.size := by omega
  simp [hcmp]

theorem gremlinRange_size_le_span (xs : Array α) {lo hi : Int} (hhi : 0 ≤ hi) :
    (gremlinRange xs lo hi).size ≤ hi.toNat - (max lo 0).toNat := by
  unfold gremlinRange
  dsimp only
  have hnotneg : ¬(hi < 0) := by omega
  simp only [hnotneg, ↓reduceIte]
  split
  · simp
  · simp only [Array.size_extract]
    omega

theorem gremlinLimit_eq_extract (xs : Array α) (n : Nat) :
    gremlinLimit xs n = xs.extract 0 (min n xs.size) := by
  unfold gremlinLimit gremlinRange
  dsimp only
  have hnotneg : ¬((n : Int) < 0) := by omega
  have htn : Int.toNat (n : Int) = n := by omega
  simp only [hnotneg, ↓reduceIte, htn]
  by_cases h0 : min n xs.size = 0
  · simp [h0]
  · have hge : ¬(0 ≥ min n xs.size) := by omega
    simp [hge]

theorem gremlinLimit_size (xs : Array α) (n : Nat) :
    (gremlinLimit xs n).size = min n xs.size := by
  rw [gremlinLimit_eq_extract, Array.size_extract]
  omega

theorem gremlinLimit_size_le_n (xs : Array α) (n : Nat) :
    (gremlinLimit xs n).size ≤ n := by
  rw [gremlinLimit_size]; exact Nat.min_le_left n xs.size

theorem gremlinLimit_size_le_src (xs : Array α) (n : Nat) :
    (gremlinLimit xs n).size ≤ xs.size := by
  rw [gremlinLimit_size]; exact Nat.min_le_right n xs.size

theorem gremlinLimit_zero (xs : Array α) : gremlinLimit xs 0 = #[] := by
  simp [gremlinLimit_eq_extract]

theorem gremlinLimit_of_ge (xs : Array α) {n : Nat} (h : xs.size ≤ n) :
    gremlinLimit xs n = xs := by
  rw [gremlinLimit_eq_extract, Nat.min_eq_right h]
  exact Array.extract_eq_self_of_le (Nat.le_refl _)

theorem gremlinLimit_comp (xs : Array α) (m n : Nat) :
    gremlinLimit (gremlinLimit xs m) n = gremlinLimit xs (min m n) := by
  rw [gremlinLimit_eq_extract, gremlinLimit_eq_extract, gremlinLimit_eq_extract,
      Array.extract_extract, Array.size_extract]
  congr 1
  omega

theorem gremlinLimit_idem (xs : Array α) (n : Nat) :
    gremlinLimit (gremlinLimit xs n) n = gremlinLimit xs n := by
  rw [gremlinLimit_comp, Nat.min_self]

theorem gremlinSkip_eq_extract (xs : Array α) (n : Nat) :
    gremlinSkip xs n = xs.extract n xs.size := by
  unfold gremlinSkip gremlinRange
  dsimp only
  have hneg : ((-1 : Int) < 0) := by omega
  have hmax : (max (n : Int) 0).toNat = n := by omega
  simp only [hneg, ↓reduceIte, hmax]
  by_cases h : n ≥ xs.size
  · simp only [h, ↓reduceIte]
    symm
    exact Array.eq_empty_of_size_eq_zero (by simp [Array.size_extract]; omega)
  · simp [h]

theorem gremlinSkip_zero (xs : Array α) : gremlinSkip xs 0 = xs := by
  rw [gremlinSkip_eq_extract]
  exact Array.extract_eq_self_of_le (Nat.le_refl _)

theorem gremlinSkip_size (xs : Array α) (n : Nat) :
    (gremlinSkip xs n).size = xs.size - n := by
  rw [gremlinSkip_eq_extract, Array.size_extract]
  omega

theorem gremlinSkip_comp (xs : Array α) (m n : Nat) :
    gremlinSkip (gremlinSkip xs m) n = gremlinSkip xs (m + n) := by
  rw [gremlinSkip_eq_extract, gremlinSkip_eq_extract, gremlinSkip_eq_extract,
      Array.extract_extract, Array.size_extract]
  by_cases h : m ≤ xs.size
  · have hmin : min (m + (min xs.size xs.size - m)) xs.size = xs.size := by omega
    rw [hmin]
  · have h1 : xs.extract (m + n) (min (m + (min xs.size xs.size - m)) xs.size) = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp [Array.size_extract]; omega)
    have h2 : xs.extract (m + n) xs.size = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp [Array.size_extract]; omega)
    rw [h1, h2]

theorem gremlinTail_size (xs : Array α) (n : Nat) :
    (gremlinTail xs n).size = min n xs.size := by
  simp only [gremlinTail, Array.size_extract]
  omega

theorem gremlinTail_size_le_n (xs : Array α) (n : Nat) :
    (gremlinTail xs n).size ≤ n := by
  rw [gremlinTail_size]; exact Nat.min_le_left n xs.size

theorem gremlinTail_size_le_src (xs : Array α) (n : Nat) :
    (gremlinTail xs n).size ≤ xs.size := by
  rw [gremlinTail_size]; exact Nat.min_le_right n xs.size

theorem gremlinTail_zero (xs : Array α) : gremlinTail xs 0 = #[] := by
  exact Array.eq_empty_of_size_eq_zero (by rw [gremlinTail_size]; simp)

/-! ## Section 6: Gremlin `Value`, `Num`, `Core` & `Semantics` Combinator Laws -/

/-! ### TinkerGraph `idKey` Coercion & Value Structural Laws -/

/-- TinkerGraph numeric ID manager coercion: `Byte`, `Short`, `Int`, `Long`, and `BigInteger`
    with the same integral value map to the exact same `idKey`. -/
theorem idKey_int_coercion (k1 k2 : IntKind) (v : Int) :
    idKey (.num (.int k1 v)) = idKey (.num (.int k2 v)) := rfl

theorem value_isElement_iff_elementId? (v : Value) :
    v.isElement = v.elementId?.isSome := by
  cases v <;> rfl

theorem value_typeRank_null_min (v : Value) :
    Value.typeRank .null ≤ Value.typeRank v := by
  cases v <;> simp [Value.typeRank]

theorem value_setInsert_size_bounds (xs : Array Value) (x : Value) :
    xs.size ≤ (Value.setInsert xs x).size ∧ (Value.setInsert xs x).size ≤ xs.size + 1 := by
  unfold Value.setInsert
  split <;> simp

theorem value_mapPut_size_bounds (kvs : Array (Value × Value)) (k v : Value) :
    kvs.size ≤ (Value.mapPut kvs k v).size ∧ (Value.mapPut kvs k v).size ≤ kvs.size + 1 := by
  unfold Value.mapPut
  cases kvs.findIdx? (fun p => Value.javaEq k p.1) <;> simp

theorem value_cmpStr_refl (s : String) : Value.cmpStr s s = .eq := by
  simp [Value.cmpStr, compareOfLessAndEq, string_lt_irrefl]

theorem value_cmpStr_antisymm (a b : String) :
    Value.cmpStr a b = (Value.cmpStr b a).swap := by
  simp only [Value.cmpStr, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬(b < a) := string_lt_asymm h1
    have h3 : ¬(b = a) := fun heq => by subst heq; exact string_lt_irrefl _ h1
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : a = b
    · subst h2; simp [string_lt_irrefl, Ordering.swap]
    · have h3 : b < a := by
        rcases string_lt_trichotomy a b with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      simp [h1, h2, h3, Ordering.swap]

/-! ### Gremlin `Num` Equality, Comparability, Orderability & Arithmetic Laws -/

private theorem intKind_beq_refl (k : IntKind) : (k == k) = true := by
  cases k <;> rfl

private theorem intKind_beq_symm (k1 k2 : IntKind) : (k1 == k2) = (k2 == k1) := by
  cases k1 <;> cases k2 <;> rfl

/-- Java `equals` (`Num.javaEq`) is reflexive for all Gremlin numbers, including `NaN`. -/
theorem gremlin_num_javaEq_refl (a : CypherLean.Gremlin.Num) : a.javaEq a = true := by
  cases a <;> simp [CypherLean.Gremlin.Num.javaEq, intKind_beq_refl]

/-- Java `equals` (`Num.javaEq`) is symmetric for all Gremlin numbers. -/
theorem gremlin_num_javaEq_symm (a b : CypherLean.Gremlin.Num) : a.javaEq b = b.javaEq a := by
  cases a with
  | int k1 v1 =>
    cases b with
    | int k2 v2 =>
      simp only [CypherLean.Gremlin.Num.javaEq]
      rw [intKind_beq_symm k1 k2, beq_symm_of_lawful v1 v2]
    | _ => rfl
  | float v1 =>
    cases b with
    | float v2 =>
      simp only [CypherLean.Gremlin.Num.javaEq]
      rw [beq_symm_of_lawful v1.toBits v2.toBits, Bool.and_comm]
    | _ => rfl
  | double v1 =>
    cases b with
    | double v2 =>
      simp only [CypherLean.Gremlin.Num.javaEq]
      rw [beq_symm_of_lawful v1.toBits v2.toBits, Bool.and_comm]
    | _ => rfl
  | dec u1 s1 =>
    cases b with
    | dec u2 s2 =>
      simp only [CypherLean.Gremlin.Num.javaEq]
      rw [beq_symm_of_lawful u1 u2, beq_symm_of_lawful s1 s2]
    | _ => rfl

theorem gremlin_num_javaEq_int_distinguishes_kind (k1 k2 : IntKind) (v : Int) :
    (CypherLean.Gremlin.Num.int k1 v).javaEq (.int k2 v) = (k1 == k2) := by
  simp [CypherLean.Gremlin.Num.javaEq]

/-- Comparability (`P.eq`) equates integers across all Java integral types (`1 == 1L`). -/
theorem gremlin_num_compare_int_cross_kind (k1 k2 : IntKind) (v : Int) :
    (CypherLean.Gremlin.Num.int k1 v).compare (.int k2 v) = some .eq := by
  simp [CypherLean.Gremlin.Num.compare, CypherLean.Gremlin.Num.isNaN,
    CypherLean.Gremlin.Num.isInf, CypherLean.Gremlin.Num.toRat]

theorem gremlin_num_compare_int_refl (k : IntKind) (v : Int) :
    (CypherLean.Gremlin.Num.int k v).compare (.int k v) = some .eq :=
  gremlin_num_compare_int_cross_kind k k v

theorem gremlin_num_compare_dec_refl (u s : Int) :
    (CypherLean.Gremlin.Num.dec u s).compare (.dec u s) = some .eq := by
  simp [CypherLean.Gremlin.Num.compare, CypherLean.Gremlin.Num.isNaN,
    CypherLean.Gremlin.Num.isInf, CypherLean.Gremlin.Num.toRat]

theorem gremlin_num_compare_int_antisymm (k1 k2 : IntKind) (a b : Int) :
    (CypherLean.Gremlin.Num.int k1 a).compare (.int k2 b) =
    ((CypherLean.Gremlin.Num.int k2 b).compare (.int k1 a)).map Ordering.swap := by
  simp only [CypherLean.Gremlin.Num.compare, CypherLean.Gremlin.Num.isNaN,
    CypherLean.Gremlin.Num.isInf, CypherLean.Gremlin.Num.toRat, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, Int.ofNat_one, Int.mul_one, Option.map_some]
  by_cases h1 : a < b
  · have h2 : ¬(b < a) := by omega
    have h3 : (b == a) = false := by rw [beq_eq_false_iff_ne]; omega
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : a = b
    · subst h2; simp [Ordering.swap]
    · have h3 : b < a := by omega
      have h4 : (a == b) = false := by rw [beq_eq_false_iff_ne]; omega
      simp [h1, h3, h4, Ordering.swap]

theorem gremlin_num_totalCompare_int_agrees (k1 k2 : IntKind) (a b : Int) :
    (CypherLean.Gremlin.Num.int k1 a).totalCompare (.int k2 b) =
    if a < b then .lt else if a == b then .eq else .gt := by
  simp [CypherLean.Gremlin.Num.totalCompare, CypherLean.Gremlin.Num.compare,
    CypherLean.Gremlin.Num.isNaN, CypherLean.Gremlin.Num.isInf, CypherLean.Gremlin.Num.toRat]

theorem gremlin_num_totalCompare_nan_greatest {a b : CypherLean.Gremlin.Num}
    (ha : a.isNaN = true) (hb : b.isNaN = false) :
    a.totalCompare b = .gt ∧ b.totalCompare a = .lt := by
  simp [CypherLean.Gremlin.Num.totalCompare, ha, hb]

theorem gremlin_num_commonClass_comm (a b : CypherLean.Gremlin.Num) :
    a.commonClass b = b.commonClass a := by
  simp only [CypherLean.Gremlin.Num.commonClass, Nat.max_comm, Bool.or_comm]

theorem gremlin_num_wrap_big (v : Int) : CypherLean.Gremlin.Num.wrap .big v = v := rfl

theorem gremlin_num_neg_neg_big (v : Int) :
    (CypherLean.Gremlin.Num.int .big v).neg.neg = .int .big v := by
  simp [CypherLean.Gremlin.Num.neg, CypherLean.Gremlin.Num.wrap]

theorem gremlin_num_neg_neg_dec (u s : Int) :
    (CypherLean.Gremlin.Num.dec u s).neg.neg = .dec u s := by
  simp [CypherLean.Gremlin.Num.neg]

theorem gremlin_num_add_big (a b : Int) :
    (CypherLean.Gremlin.Num.int .big a).add (.int .big b) = .ok (.int .big (a + b)) := rfl

theorem gremlin_num_add_big_comm (a b : Int) :
    (CypherLean.Gremlin.Num.int .big a).add (.int .big b) =
    (CypherLean.Gremlin.Num.int .big b).add (.int .big a) := by
  simp [gremlin_num_add_big, Int.add_comm]

theorem gremlin_num_mul_big (a b : Int) :
    (CypherLean.Gremlin.Num.int .big a).mul (.int .big b) = .ok (.int .big (a * b)) := rfl

theorem gremlin_num_mul_big_comm (a b : Int) :
    (CypherLean.Gremlin.Num.int .big a).mul (.int .big b) =
    (CypherLean.Gremlin.Num.int .big b).mul (.int .big a) := by
  simp [gremlin_num_mul_big, Int.mul_comm]

/-! ### `Core.lean` Ternary Logic, `textTest`, Tokens, `Traverser` & Fuel Laws -/

/-- Exact coincidence of Gremlin TinkerPop 3.6+ ternary logic (`tand`/`tor`) and
    SPARQL 1.1 three-valued Kleene logic (`sparqlAnd`/`sparqlOr`). -/
theorem tand_eq_sparqlAnd (a b : Option Bool) : tand a b = SparqlLaws.sparqlAnd a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem tor_eq_sparqlOr (a b : Option Bool) : tor a b = SparqlLaws.sparqlOr a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem tand_comm (a b : Option Bool) : tand a b = tand b a := by
  rw [tand_eq_sparqlAnd, tand_eq_sparqlAnd]; exact SparqlLaws.sparqlAnd_comm a b

theorem tor_comm (a b : Option Bool) : tor a b = tor b a := by
  rw [tor_eq_sparqlOr, tor_eq_sparqlOr]; exact SparqlLaws.sparqlOr_comm a b

theorem tand_assoc (a b c : Option Bool) : tand (tand a b) c = tand a (tand b c) := by
  simp only [tand_eq_sparqlAnd]; exact SparqlLaws.sparqlAnd_assoc a b c

theorem tor_assoc (a b c : Option Bool) : tor (tor a b) c = tor a (tor b c) := by
  simp only [tor_eq_sparqlOr]; exact SparqlLaws.sparqlOr_assoc a b c

theorem tand_idem (a : Option Bool) : tand a a = a := by
  rw [tand_eq_sparqlAnd]; exact SparqlLaws.sparqlAnd_idem a

theorem tor_idem (a : Option Bool) : tor a a = a := by
  rw [tor_eq_sparqlOr]; exact SparqlLaws.sparqlOr_idem a

theorem tand_distrib_tor (a b c : Option Bool) :
    tand a (tor b c) = tor (tand a b) (tand a c) := by
  simp only [tand_eq_sparqlAnd, tor_eq_sparqlOr]
  exact SparqlLaws.sparqlAnd_distrib_or a b c

theorem tor_distrib_tand (a b c : Option Bool) :
    tor a (tand b c) = tand (tor a b) (tor a c) := by
  simp only [tand_eq_sparqlAnd, tor_eq_sparqlOr]
  exact SparqlLaws.sparqlOr_distrib_and a b c

theorem tand_deMorgan (a b : Option Bool) :
    (tand a b).map (!·) = tor (a.map (!·)) (b.map (!·)) := by
  simp only [tand_eq_sparqlAnd, tor_eq_sparqlOr]
  exact SparqlLaws.sparqlNot_and a b

theorem tor_deMorgan (a b : Option Bool) :
    (tor a b).map (!·) = tand (a.map (!·)) (b.map (!·)) := by
  simp only [tand_eq_sparqlAnd, tor_eq_sparqlOr]
  exact SparqlLaws.sparqlNot_or a b

theorem textTest_notContaining (v a : Value) :
    textTest "notContaining" v a = (textTest "containing" v a).map (!·) := by
  cases v <;> cases a <;> rfl

theorem textTest_notStartingWith (v a : Value) :
    textTest "notStartingWith" v a = (textTest "startingWith" v a).map (!·) := by
  cases v <;> cases a <;> rfl

theorem textTest_notEndingWith (v a : Value) :
    textTest "notEndingWith" v a = (textTest "endingWith" v a).map (!·) := by
  cases v <;> cases a <;> rfl

theorem textTest_notRegex (v a : Value) :
    textTest "notRegex" v a = (textTest "regex" v a).map (!·) := by
  cases v <;> cases a <;> rfl

theorem textTest_containing_empty (s : String) :
    textTest "containing" (.str s) (.str "") = some true := by
  unfold textTest
  have h : ("" : String).isEmpty = true := rfl
  simp [h]

theorem mkToken_direction_aliases :
    mkToken "" "from_" = .token "Direction" "OUT" ∧
    mkToken "" "to" = .token "Direction" "IN" ∧
    mkToken "" "incr" = .token "Order" "asc" ∧
    mkToken "" "decr" = .token "Order" "desc" :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem mkToken_direction_isDirection (d : String) :
    (mkToken "Direction" d).isDirection = true := by
  simp [mkToken, Value.isDirection]

theorem traverser_ext_props (t : Traverser) (v : Value) :
    (t.ext v).obj = v ∧ (t.ext v).bulk = t.bulk ∧ (t.ext v).path.size = t.path.size + 1 := by
  simp [Traverser.ext]

theorem traverser_addLabels_empty (t : Traverser) :
    t.addLabels #[] = t := by
  simp [Traverser.addLabels]

theorem traverser_fresh_props (v : Value) :
    (Traverser.fresh v).obj = v ∧ (Traverser.fresh v).bulk = 1 ∧
    (Traverser.fresh v).path = #[(v, #[])] := by
  simp [Traverser.fresh]

theorem vpropValue_key_val (vid : Value) (p : VProp) :
    propKeyOf (vpropValue vid p) = p.key ∧ propValueOf (vpropValue vid p) = p.value := by
  simp [vpropValue, propKeyOf, propValueOf]

theorem burn_ok_of_le {st : St} {n : Nat} (h : n ≤ st.fuel) :
    burn n st = .ok ((), { st with fuel := st.fuel - n }) := by
  have hlt : ¬(st.fuel < n) := by omega
  unfold burn
  simp [hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    pure, StateT.pure, Except.pure, Except.bind]

theorem burn_zero (st : St) : burn 0 st = .ok ((), st) := by
  have h := burn_ok_of_le (st := st) (n := 0) (Nat.zero_le st.fuel)
  simpa using h

theorem burn_err_of_gt {st : St} {n : Nat} (h : st.fuel < n) :
    burn n st = .error "evaluation limit exceeded" := by
  unfold burn
  simp [h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind]

/-! ### `Semantics.lean` Total Step Combinator Laws -/

theorem asList?_list (xs : Array Value) : asList? (.list xs) = some xs := rfl
theorem asList?_set (xs : Array Value) : asList? (.set xs) = some xs := rfl
theorem asList?_path (os : Array (Value × Array String)) :
    asList? (.path os) = some (os.map (·.1)) := rfl

theorem scopeArgs_empty : scopeArgs #[] = (false, #[]) := rfl

theorem scopeArgs_size_le (args : Array Arg) : (scopeArgs args).2.size ≤ args.size := by
  unfold scopeArgs
  cases args[0]? with
  | none => exact Nat.le_refl _
  | some a =>
    dsimp only
    split
    · simp only [Array.size_extract]; omega
    · split
      · simp only [Array.size_extract]; omega
      · exact Nat.le_refl _

theorem expand_empty : expand #[] = #[] := rfl

private theorem forIn_list_push_size (v : Value) (xs : List Nat) (acc : Array Value) :
    (Id.run (forIn (m := Id) xs acc (fun _ r => pure (ForInStep.yield (r.push v))))).size =
    acc.size + xs.length := by
  induction xs generalizing acc with
  | nil => rw [List.forIn_nil]; rfl
  | cons _ rest ih =>
    rw [List.forIn_cons]
    change (Id.run (forIn (m := Id) rest (acc.push v) (fun _ r => pure (ForInStep.yield (r.push v))))).size =
      acc.size + (rest.length + 1)
    rw [ih (acc.push v), Array.size_push]
    omega

private theorem expand_inner_size (acc : Array Value) (t : Traverser) :
    (Id.run (forIn (m := Id) ({ stop := t.bulk, step_pos := Nat.zero_lt_one } : Std.Range) acc
      (fun _ r => pure (ForInStep.yield (r.push t.obj))))).size = acc.size + t.bulk := by
  rw [Std.Range.forIn_eq_forIn_range', forIn_list_push_size, List.length_range']
  simp [Std.Range.size]

theorem expand_singleton_size (t : Traverser) : (expand #[t]).size = t.bulk := by
  have h := expand_inner_size #[] t
  simpa [expand] using h

private theorem foldl_push_size (v : Value) (xs : List Nat) (acc : Array Value) :
    (xs.foldl (fun b _ => b.push v) acc).size = acc.size + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc.push v), Array.size_push]
    omega

private theorem foldl_expand_size (ts : List Traverser) (acc : Array Value) :
    (ts.foldl (fun b t => (List.range' 0 t.bulk).foldl (fun b _ => b.push t.obj) b) acc).size =
    ts.foldl (fun n t => n + t.bulk) acc.size := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons]
    rw [ih, foldl_push_size, List.length_range']

theorem expand_size (ts : Array Traverser) :
    (expand ts).size = ts.foldl (fun n t => n + t.bulk) 0 := by
  have h := foldl_expand_size ts.toList #[]
  rw [← Array.foldl_toList]
  simpa [expand] using h

theorem opApply_assign (a b : Value) (st : St) :
    opApply "assign" a b st = .ok (b, st) := by
  cases a <;> cases b <;> rfl

theorem opApply_and (x y : Bool) (st : St) :
    opApply "and" (.bool x) (.bool y) st = .ok (.bool (x && y), st) := rfl

theorem opApply_and_comm (x y : Bool) (st : St) :
    opApply "and" (.bool x) (.bool y) st = opApply "and" (.bool y) (.bool x) st := by
  simp [opApply_and, Bool.and_comm]

theorem opApply_or (x y : Bool) (st : St) :
    opApply "or" (.bool x) (.bool y) st = .ok (.bool (x || y), st) := rfl

theorem opApply_or_comm (x y : Bool) (st : St) :
    opApply "or" (.bool x) (.bool y) st = opApply "or" (.bool y) (.bool x) st := by
  simp [opApply_or, Bool.or_comm]

theorem opApply_sum_null (y : Value) (st : St) :
    opApply "sum" .null y st = .ok (y, st) := by
  cases y <;> rfl

theorem opApply_addAll_list (xs ys : Array Value) (st : St) :
    opApply "addAll" (.list xs) (.list ys) st = .ok (.list (xs ++ ys), st) := rfl

theorem opApply_addAll_list_empty_right (xs : Array Value) (st : St) :
    opApply "addAll" (.list xs) (.list #[]) st = .ok (.list xs, st) := by
  simp [opApply_addAll_list]

theorem opApply_addAll_list_empty_left (ys : Array Value) (st : St) :
    opApply "addAll" (.list #[]) (.list ys) st = .ok (.list ys, st) := by
  simp [opApply_addAll_list]

end GremlinLaws

end CypherLean.Proof.GremlinSparqlLaws
