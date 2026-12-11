import CypherLean.Basic
import CypherLean.Proof.ValueLaws
import CypherLean.Elaborate.Embed
import CypherLean.Proof.HopExample
import CypherLean.Optimize.OrderContract
import CypherLean.Optimize.AggTwoPhase
import CypherLean.Optimize.AggRewrite
import CypherLean.Optimize.AggSimplify
import CypherLean.Optimize.BoolNullSimplify
import CypherLean.Optimize.ArithCastCse
import CypherLean.Optimize.CaseSimplify
import CypherLean.Optimize.WinFrameTopN
import CypherLean.Optimize.JoinDerive
import CypherLean.Optimize.JoinSimplify
import CypherLean.Optimize.WindowRewrite
import CypherLean.Optimize.DateAndGcRewrite
import CypherLean.Optimize.ProjPushPrune
import CypherLean.Optimize.DistinctTopK
import CypherLean.Optimize.AggDomainTopK
import CypherLean.Optimize.InterestingOrders

/-!
# Concrete `Scalar` Law Instances and End-to-End Soundness Corollaries

Discharges the abstract `*Laws` hypotheses used across the SQL optimizer modules on
concrete `Scalar` domains in this repository, with zero `sorry`, zero custom axioms,
and zero warnings:

1. **Full `CypherLean.Elaborate.CypherScalar`** (the concrete `Scalar` domain for
   `CypherLean.Cypher.Value` defined in `CypherLean/Elaborate/Embed.lean`):
   - Discharges `CountPosLaws`, `CastIdem`, and `JsonExtractLaws`, with end-to-end
     `*_cypherScalar` soundness corollaries.
   - Formally proves counterexamples (`¬ ...`) for every `*Laws` structure that does
     **not** hold on full `CypherScalar` as currently defined (`ArithLaws`,
     `MonotonicLaws`, `MaxOrderLaws`, `NullFnLaws`, `InListFnLaws`, `DateExtractLaws`,
     `TwoPhaseAggLaws`, `AggDecompLaws`, `AggFuncLaws`, `DistinctAggLaws`,
     `AggPermLaws`, and `PrefixRangeLaws` — the last due to non-ASCII strings `"\x80"`
     falling between `"a\x7f"` and `"b"`).
   - Documents why `Scalar.OrderLaws`, `RangeOrderLaws`, and `coalesce` on full
     `CypherScalar` are blocked by `.floatBits` (opaque `Float` extern primitives and
     IEEE-754 mixed `int`/`float` non-transitivity).

2. **`CoreScalar`** (`{ s : CypherScalar // Cypher.Value.CoreValue (ofCypherScalar s) }`),
   the exact `CoreValue` fragment of `Cypher.Value` from `CypherLean/Proof/ValueLaws.lean`
   (booleans, integers, strings, dates, durations, and nested nullable lists; no floats
   and no `DateTime`/`Time` offset ties):
   - Inherits all `Scalar` operations directly from `Cypher.Value` via `ofCypherScalar`
     and `toCypherScalar?`.
   - Discharges `Scalar.OrderLaws`, `RangeOrderLaws`, `DistinctAggLaws`, `coalesce`
     (for `CaseSimplify`), `CountPosLaws`, `CastIdem`, and `JsonExtractLaws`, plus
     `min`/`max` permutation and partition-flattening laws.
   - Provides end-to-end `*_value` soundness corollaries discharging the law hypotheses
     for `unionTopK_observes`, `groupByTopKey_sound`, `topNPushdown_sound`,
     `eliminateSatisfiedSort_sound`, `orderImplies_sound`, `redundantPredElim_sound`,
     `aggDistinctSharedState_sound`, `coalesceSimplify_sound`,
     `caseAndCoalesceSimplify_sound`, `selfJoinToAggregate_perm`, `castSimplify_sound`,
     and `pruneNestedFields_sound`.

3. **`CypherLean.HopExample.Val`** (the existing unbounded-integer `Scalar` instance in
   `CypherLean/Proof/HopExample.lean`):
   - Discharges `Scalar.OrderLaws`, `RangeOrderLaws`, `TwoPhaseAggLaws`,
     `DistinctAggLaws`, `AggPermLaws`, `AggDecompLaws`, `CountPosLaws`, `CastIdem`,
     and `JsonExtractLaws`, with end-to-end `*_val` corollaries including
     `aggTwoPhaseSplit_sound_val`, `aggPushdownUnionAll_sound_val`,
     `simplifyWindowFrame_sound_val`, and `aggMergeStacked_sound_val`.
-/

namespace CypherLean.Proof.ScalarLawInstances

open CypherLean GraphIR Sql
open CypherLean.Elaborate (CypherScalar ofCypherScalar ofCypherScalarOpt ofCypherScalarOptList
  toCypherScalar? toCypherScalarOpt? toCypherScalarOptList? emptyGraph arithOpToCypher)
open CypherLean.Cypher (Value)

/-! ## Part 1: Full `CypherScalar` (from `CypherLean/Elaborate/Embed.lean`) -/

section FullCypherScalar

/-- `COUNT(...) > 0` law holds unconditionally on `CypherScalar`. -/
theorem countPosLaws_cypherScalar : CountPosLaws CypherScalar where
  ofNat_gt_zero n := by
    cases n with
    | zero =>
      decide
    | succ k =>
      have hgt : compare ((k : Int) + 1) (0 : Int) = .gt := by
        simp only [compare, compareOfLessAndEq]
        rw [if_neg (by omega), if_neg (by omega)]
      simp [isTrue, cmpCell, cmpVal, Scalar.ofNat, Scalar.ofLit, Scalar.compare,
        ofCypherScalar, Value.cmp3, Value.cmpNum, hgt, truthOf, Scalar.truth_ofBool]

/-- Redundant `__pg_cast` idempotence holds on `CypherScalar` (since `callFn` does not
define `"__pg_cast"`, every call evaluates to `none`). -/
theorem castIdem_cypherScalar : CastIdem CypherScalar where
  cast_idem _ _ := rfl

/-- JSON/struct key-extraction pruning holds on `CypherScalar` (since `callFn` does not
define the SQL JSON extraction operators, every call evaluates to `none`). -/
theorem jsonExtractLaws_cypherScalar : JsonExtractLaws CypherScalar where
  extract_prune _ extFn _ hext _ _ _ _ _ _ _ := by
    simp only [isJsonExtractFn, Bool.or_eq_true, beq_iff_eq] at hext
    rcases hext with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl

/-! ### End-to-End Corollaries on `CypherScalar` -/

theorem selfJoinToAggregate_perm_cypherScalar (db : Tables CypherScalar) (q : Query) :
    List.Perm (evalQuery db (selfJoinToAggregate q)) (evalQuery db q) :=
  selfJoinToAggregate_perm countPosLaws_cypherScalar db q

theorem castSimplify_sound_cypherScalar (db : Tables CypherScalar) (q : Query) :
    evalQuery db (castSimplify q) = evalQuery db q :=
  castSimplify_sound castIdem_cypherScalar db q

theorem pruneNestedFields_sound_cypherScalar (db : Tables CypherScalar) (q : Query) :
    evalQuery db (pruneNestedFields q) = evalQuery db q :=
  pruneNestedFields_sound jsonExtractLaws_cypherScalar db q

/-! ### Verified Counterexamples for Laws That Do Not Hold on Full `CypherScalar`

The theorems below prove why the remaining abstract `*Laws` structures cannot be
instantiated on full `CypherScalar` without changing `Embed.lean` / `Cypher.Value`:
- `ArithLaws`: `Scalar.arith .add (.bool true) (.int 0) = none ≠ some (.bool true)`.
- `MonotonicLaws`: `Scalar.abs (.bool true) = none` (fails `abs_isSome`).
- `MaxOrderLaws`: `(.int 0)` and `(.string "")` are incomparable (`compare = none`),
  violating `eq_of_not_gt`.
- `NullFnLaws`: `callFn` does not implement `"cypher_coalesce"` or `"nullif"`.
- `InListFnLaws`: `callFn` does not implement `"__pg_any_="`.
- `DateExtractLaws`: `callFn` does not implement `"extract"`.
- `TwoPhaseAggLaws` / `AggDecompLaws`: `sumValues` uses checked 64-bit integer
  addition (`checkInt`), so summing `[2^62, 2^62]` overflows to `.error`, falling back
  to `.int 0 ≠ .int (2^63)`.
- `AggFuncLaws`: `avg [.int 1]` returns `.float 1.0`, whereas `arith .div (.int 1) (.int 1)`
  returns `.int 1`.
- `DistinctAggLaws` / `AggPermLaws`: two `CypherDateTime` values with different UTC
  offsets representing the same instant have `Value.order d₁ d₂ = .eq` while `d₁ ≠ d₂`,
  so `extremum` returns whichever appears first (order-dependent).
- `PrefixRangeLaws`: `nextPrefix "a\x7f" = some "b"`, so the non-ASCII string `"a\x80"`
  satisfies `"a\x7f" ≤ "a\x80" < "b"` while `"a\x7f".isPrefixOf "a\x80" = false`.
- `Scalar.OrderLaws`, `RangeOrderLaws`, and `coalesce` on full `CypherScalar`: blocked by
  `.floatBits` (Lean's `Float` comparison and `toBits`/`ofBits` primitives are opaque
  externs, and IEEE-754 mixed `int`/`float` comparisons are non-transitive around `2^53`).
  All three hold on the float-free `CoreScalar` fragment in Part 2 below. -/

theorem not_arithLaws_cypherScalar : ¬ ArithLaws CypherScalar := by
  intro h
  have h0 := h.add_zero (.bool true)
  have he : Scalar.arith (α := CypherScalar) .add (.bool true) (Scalar.ofNat 0) = none := rfl
  rw [he] at h0
  cases h0

theorem not_monotonicLaws_cypherScalar : ¬ MonotonicLaws CypherScalar := by
  intro h
  have h0 := h.abs_isSome (.bool true)
  have he : (Scalar.abs (α := CypherScalar) (.bool true)).isSome = false := rfl
  rw [he] at h0
  cases h0

theorem not_maxOrderLaws_cypherScalar : ¬ MaxOrderLaws CypherScalar := by
  intro h
  have h0 := h.eq_of_not_gt (.int 0) (.string "") (by decide) (by decide)
  cases h0

theorem not_nullFnLaws_cypherScalar : ¬ NullFnLaws CypherScalar := by
  intro h
  have h0 := h.nullif_null (some (.bool true))
  have he : Scalar.evalFn (α := CypherScalar) "nullif" [some (.bool true), none] = none := rfl
  rw [he] at h0
  cases h0

theorem not_inListFnLaws_cypherScalar : ¬ InListFnLaws CypherScalar := by
  intro h
  have h0 := h.pgAnyEq_array none []
  have he : Scalar.evalFn (α := CypherScalar) "__pg_any_=" [none, some (Scalar.nullableList [])] = none := rfl
  rw [he] at h0
  cases h0

theorem not_dateExtractLaws_cypherScalar : ¬ DateExtractLaws CypherScalar := by
  intro h
  have h0 := h.year_eq_range "EXTRACT_YEAR"
    [some (.string "2020-05-01")]
    (some (.string "2020-05-01")) 2020
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (by omega) (by omega)
  have hlhs : isTrue (cmpCell (α := CypherScalar) .eq
      (Scalar.evalFn "EXTRACT_YEAR" [some (.string "2020-05-01")])
      (Scalar.ofLit (.int 2020))) = false := rfl
  have hrhs : (isTrue (cmpCell (α := CypherScalar) .ge (some (.string "2020-05-01"))
        (Scalar.ofLit (.string (dateYearStart 2020)))) &&
      isTrue (cmpCell (α := CypherScalar) .lt (some (.string "2020-05-01"))
        (Scalar.ofLit (.string (dateYearEnd 2020))))) = true := by
    decide
  rw [hlhs, hrhs] at h0
  cases h0

theorem not_twoPhaseAggLaws_cypherScalar : ¬ TwoPhaseAggLaws CypherScalar := by
  intro h
  have h0 := h.sum_ofNat [2 ^ 62, 2 ^ 62]
  have heval : aggCells (α := CypherScalar) .sum
      ([2 ^ 62, 2 ^ 62].map fun n => some (Scalar.ofNat (α := CypherScalar) n)) =
      some (.int 0) := by
    decide
  rw [heval] at h0
  injection h0 with h1
  injection h1 with h2
  have hsum : ([2 ^ 62, 2 ^ 62] : List Nat).sum = 2 ^ 63 := by decide
  rw [hsum] at h2
  omega

theorem not_aggDecompLaws_cypherScalar : ¬ AggDecompLaws CypherScalar := by
  intro h
  have h0 := h.sum_count_nat [2 ^ 62, 2 ^ 62]
  have heval : aggCells (α := CypherScalar) .sum
      ([2 ^ 62, 2 ^ 62].map fun n => some (Scalar.ofNat (α := CypherScalar) n)) =
      some (.int 0) := by
    decide
  rw [heval] at h0
  injection h0 with h1
  injection h1 with h2
  have hsum : ([2 ^ 62, 2 ^ 62] : List Nat).sum = 2 ^ 63 := by decide
  rw [hsum] at h2
  omega

theorem not_aggFuncLaws_cypherScalar : ¬ AggFuncLaws CypherScalar := by
  intro h
  have h0 := h.avg_nonempty [.int 1] (by simp)
  simp only [List.length_singleton] at h0
  have hlhs : Scalar.avg (α := CypherScalar) [.int 1] =
      some (.floatBits ((0 + Float.ofInt 1) / Float.ofNat 1).toBits) := by
    simp [Scalar.avg, Cypher.avgValues, Cypher.numArg, ofCypherScalar, toCypherScalar?,
      bind, Except.bind, pure, Except.pure, List.mapM, List.mapM.loop]
  have hchk1 : Value.checkInt 1 = .ok (.int 1) := by
    rw [Value.checkInt_ok_iff_eq]; exact ⟨rfl, by decide, by decide⟩
  have hdiv1 : Value.intDiv 1 1 = 1 := rfl
  have hsum : Scalar.sum (α := CypherScalar) [.int 1] = .int 1 := by
    simp [Scalar.sum, Cypher.sumValues, ofCypherScalar, Value.arith, hchk1, toCypherScalar?,
      bind, Except.bind, pure, Except.pure]
  have hrhs : Scalar.arith (α := CypherScalar) .div (Scalar.sum [.int 1]) (Scalar.ofNat 1) =
      some (.int 1) := by
    rw [hsum]
    simp [Scalar.arith, Scalar.ofNat, ofCypherScalar, arithOpToCypher, Value.arith, hdiv1, hchk1,
      toCypherScalar?]
  rw [hlhs, hrhs] at h0
  cases h0

private def dtZoneNone : CypherScalar :=
  .dateTime ⟨⟨2020, 1, 1⟩, ⟨0, 0, 0, 0⟩, 0, none⟩

private def dtZoneEmpty : CypherScalar :=
  .dateTime ⟨⟨2020, 1, 1⟩, ⟨0, 0, 0, 0⟩, 0, some ""⟩

private theorem dt_min_01 : Scalar.min [dtZoneNone, dtZoneEmpty] = some dtZoneNone := by
  have hord : Value.order (ofCypherScalar dtZoneEmpty) (ofCypherScalar dtZoneNone) = .eq := by
    decide
  simp only [dtZoneNone, dtZoneEmpty, ofCypherScalar] at hord
  simp [Scalar.min, dtZoneNone, dtZoneEmpty, ofCypherScalar, Cypher.extremum, Value.isNull,
    toCypherScalar?, hord]

private theorem dt_min_10 : Scalar.min [dtZoneEmpty, dtZoneNone] = some dtZoneEmpty := by
  have hord : Value.order (ofCypherScalar dtZoneNone) (ofCypherScalar dtZoneEmpty) = .eq := by
    decide
  simp only [dtZoneNone, dtZoneEmpty, ofCypherScalar] at hord
  simp [Scalar.min, dtZoneNone, dtZoneEmpty, ofCypherScalar, Cypher.extremum, Value.isNull,
    toCypherScalar?, hord]

theorem not_distinctAggLaws_cypherScalar : ¬ DistinctAggLaws CypherScalar := by
  intro h
  have hset : ∀ a : CypherScalar,
      some a ∈ [some dtZoneNone, some dtZoneEmpty] ↔ some a ∈ [some dtZoneEmpty, some dtZoneNone] := by
    intro a
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm
  have heq := h.min_set_eq hset
  change Scalar.min [dtZoneNone, dtZoneEmpty] = Scalar.min [dtZoneEmpty, dtZoneNone] at heq
  rw [dt_min_01, dt_min_10] at heq
  cases heq

theorem not_aggPermLaws_cypherScalar : ¬ AggPermLaws CypherScalar := by
  intro h
  have hperm : [dtZoneNone, dtZoneEmpty].Perm [dtZoneEmpty, dtZoneNone] :=
    List.Perm.swap dtZoneEmpty dtZoneNone []
  have heq := h.min_perm hperm
  rw [dt_min_01, dt_min_10] at heq
  cases heq

theorem not_prefixRangeLaws_cypherScalar : ¬ PrefixRangeLaws CypherScalar := by
  intro h
  let pfx : String := String.mk ['a', Char.ofNat 0x7f]
  let s : String := String.mk ['a', Char.ofNat 0x80]
  have hnp : nextPrefix pfx = some "b" := by decide
  have h0 := h.startsWith_range (some (.string s)) pfx "b" hnp
  have hpfx_false : pfx.isPrefixOf s = false := by
    unfold String.isPrefixOf String.substrEq
    simp only [pfx, s, String.endPos, String.utf8ByteSize, String.utf8ByteSize.go, Char.utf8Size]
    unfold String.substrEq.loop
    simp only [String.get, String.utf8GetAux, String.next, Char.utf8Size]
    unfold String.substrEq.loop
    simp only [String.get, String.utf8GetAux, String.next, Char.utf8Size]
    decide
  have hlhs : isTrue (strPredCell (α := CypherScalar) "startsWith" (some (.string s))
      (Scalar.ofLit (.string pfx))) = false := by
    simp [isTrue, strPredCell, Scalar.strPred, Scalar.ofLit, truthOf, Scalar.truth_ofBool,
      hpfx_false]
  have hrhs : (isTrue (cmpCell (α := CypherScalar) .ge (some (.string s))
        (Scalar.ofLit (.string pfx))) &&
      isTrue (cmpCell (α := CypherScalar) .lt (some (.string s))
        (Scalar.ofLit (.string "b")))) = true := by
    decide
  rw [hlhs, hrhs] at h0
  cases h0

end FullCypherScalar

/-! ## Part 2: `CoreScalar` — The `CoreValue` Fragment of `Cypher.Value` -/

/-- The `CoreValue` fragment of `CypherScalar` (booleans, integers, strings, dates,
durations, and nested nullable lists — matching `Cypher.Value.CoreValue` in
`CypherLean/Proof/ValueLaws.lean`). -/
abbrev CoreScalar := { s : CypherScalar // Value.CoreValue (ofCypherScalar s) }

namespace CoreScalar

private theorem ofCypherScalar_nonNull : ∀ s : CypherScalar, (ofCypherScalar s).isNull = false
  | .bool _ | .int _ | .floatBits _ | .string _ | .date _ | .localTime _ | .time _
  | .localDateTime _ | .dateTime _ | .duration _ | .arr _ => rfl

private theorem coreValue_bool (b : Bool) : Value.CoreValue (ofCypherScalar (.bool b)) := by
  simp [ofCypherScalar, Value.CoreValue]

private theorem coreValue_int (i : Int) : Value.CoreValue (ofCypherScalar (.int i)) := by
  simp [ofCypherScalar, Value.CoreValue]

private theorem coreValue_string (s : String) : Value.CoreValue (ofCypherScalar (.string s)) := by
  simp [ofCypherScalar, Value.CoreValue]

private theorem coreValue_date (d : Cypher.CypherDate) : Value.CoreValue (ofCypherScalar (.date d)) := by
  simp [ofCypherScalar, Value.CoreValue]

private theorem coreValue_duration (d : Cypher.CypherDuration) : Value.CoreValue (ofCypherScalar (.duration d)) := by
  simp [ofCypherScalar, Value.CoreValue]

mutual
/-- Computable decision procedure for `Value.CoreValue (ofCypherScalar s)`. -/
def isCoreScalar : CypherScalar → Bool
  | .bool _ | .int _ | .string _ | .date _ | .duration _ => true
  | .arr xs => isCoreScalarOptList xs
  | _ => false

def isCoreScalarOpt : Option CypherScalar → Bool
  | none => true
  | some s => isCoreScalar s

def isCoreScalarOptList : List (Option CypherScalar) → Bool
  | [] => true
  | x :: xs => isCoreScalarOpt x && isCoreScalarOptList xs
end

private theorem cypherScalar_strong_ind {P : CypherScalar → Prop}
    (h : ∀ x, (∀ y, sizeOf y < sizeOf x → P y) → P x) (x : CypherScalar) : P x :=
  WellFounded.fix (InvImage.wf sizeOf Nat.lt_wfRel.wf) (fun y ih => h y ih) x

private theorem isCoreScalar_iff :
    ∀ s : CypherScalar, isCoreScalar s = true ↔ Value.CoreValue (ofCypherScalar s) := by
  intro s
  induction s using cypherScalar_strong_ind with
  | h s ih =>
    cases s with
    | bool _ | int _ | string _ | date _ | duration _ =>
      simp [isCoreScalar, ofCypherScalar, Value.CoreValue]
    | floatBits _ | localTime _ | time _ | localDateTime _ | dateTime _ =>
      simp [isCoreScalar, ofCypherScalar, Value.CoreValue]
    | arr xs =>
      simp only [isCoreScalar, ofCypherScalar, Value.CoreValue]
      have haux : ∀ ls : List (Option CypherScalar),
          (∀ o ∈ ls, ∀ a, o = some a → sizeOf a < sizeOf (CypherScalar.arr xs)) →
          (isCoreScalarOptList ls = true ↔ ∀ v ∈ ofCypherScalarOptList ls, Value.CoreValue v) := by
        intro ls
        induction ls with
        | nil =>
          intro _
          simp [isCoreScalarOptList, ofCypherScalarOptList]
        | cons o os ihl =>
          intro hsz
          have hrest := ihl (fun o' ho' a ha => hsz o' (List.mem_cons_of_mem _ ho') a ha)
          simp only [isCoreScalarOptList, Bool.and_eq_true, ofCypherScalarOptList,
            List.mem_cons, forall_eq_or_imp, hrest]
          cases o with
          | none =>
            simp [isCoreScalarOpt, ofCypherScalarOpt, Value.CoreValue]
          | some a =>
            have ha := ih a (hsz (some a) List.mem_cons_self a rfl)
            simp [isCoreScalarOpt, ofCypherScalarOpt, ha]
      exact haux xs (fun o ho a ha => by
        subst ha
        have h1 := List.sizeOf_lt_of_mem ho
        simp only [Option.some.sizeOf_spec, CypherScalar.arr.sizeOf_spec] at h1 ⊢
        omega)

/-- Lift a `Cypher.Value` into `Option CoreScalar` whenever it is a `CoreValue`. -/
def ofCoreVal? (v : Value) : Option CoreScalar :=
  match toCypherScalar? v with
  | none => none
  | some s =>
    if hc : isCoreScalar s = true then
      some ⟨s, (isCoreScalar_iff s).mp hc⟩
    else none

private theorem coreValue_ofCypherScalarOptList :
    ∀ xs : List (Option CoreScalar),
      ∀ v ∈ ofCypherScalarOptList (xs.map (Option.map Subtype.val)), Value.CoreValue v
  | [] => fun _ h => by cases h
  | none :: rest => by
    intro v hv
    simp only [List.map_cons, Option.map_none, ofCypherScalarOptList, ofCypherScalarOpt,
      List.mem_cons] at hv
    rcases hv with rfl | hrest
    · simp [ofCypherScalarOpt, Value.CoreValue]
    · exact coreValue_ofCypherScalarOptList rest v hrest
  | some x :: rest => by
    intro v hv
    simp only [List.map_cons, Option.map_some, ofCypherScalarOptList, ofCypherScalarOpt,
      List.mem_cons] at hv
    rcases hv with rfl | hrest
    · exact x.property
    · exact coreValue_ofCypherScalarOptList rest v hrest

private theorem coreValue_toCypherScalar?_ofCypherScalar :
    ∀ s : CypherScalar, Value.CoreValue (ofCypherScalar s) →
      toCypherScalar? (ofCypherScalar s) = some s := by
  intro s
  induction s using cypherScalar_strong_ind with
  | h s ih =>
    intro hc
    cases s with
    | bool _ | int _ | string _ | date _ | duration _ =>
      simp [ofCypherScalar, toCypherScalar?]
    | floatBits _ | localTime _ | time _ | localDateTime _ | dateTime _ =>
      simp [ofCypherScalar, Value.CoreValue] at hc
    | arr xs =>
      simp only [ofCypherScalar, Value.CoreValue] at hc
      simp only [ofCypherScalar, toCypherScalar?]
      have haux : ∀ ls : List (Option CypherScalar),
          (∀ v ∈ ofCypherScalarOptList ls, Value.CoreValue v) →
          (∀ o ∈ ls, ∀ a, o = some a → sizeOf a < sizeOf (CypherScalar.arr xs)) →
          toCypherScalarOptList? (ofCypherScalarOptList ls) = some ls := by
        intro ls
        induction ls with
        | nil => intro _ _; simp [ofCypherScalarOptList, toCypherScalarOptList?]
        | cons o os ihl =>
          intro hcv hsz
          have hrest : toCypherScalarOptList? (ofCypherScalarOptList os) = some os :=
            ihl (fun v hv => hcv v (List.mem_cons_of_mem _ hv))
              (fun o' ho' a ha => hsz o' (List.mem_cons_of_mem _ ho') a ha)
          cases o with
          | none =>
            simp only [ofCypherScalarOptList, ofCypherScalarOpt, toCypherScalarOptList?,
              toCypherScalarOpt?, bind, Option.bind, hrest, pure, Option.pure_def]
          | some a =>
            have ha_cv : Value.CoreValue (ofCypherScalar a) := hcv _ List.mem_cons_self
            have ha_sz : sizeOf a < sizeOf (CypherScalar.arr xs) := hsz (some a) List.mem_cons_self a rfl
            have ha_rt : toCypherScalar? (ofCypherScalar a) = some a := ih a ha_sz ha_cv
            have ha_opt : toCypherScalarOpt? (ofCypherScalar a) = some (some a) := by
              cases a <;>
                simp only [ofCypherScalar, toCypherScalarOpt?] at ha_rt ⊢ <;>
                rw [ha_rt] <;>
                rfl
            simp only [ofCypherScalarOptList, ofCypherScalarOpt, toCypherScalarOptList?,
              ha_opt, hrest, bind, Option.bind, pure, Option.pure_def]
      rw [haux xs hc (fun o ho a ha => by
        subst ha
        have h1 := List.sizeOf_lt_of_mem ho
        simp only [Option.some.sizeOf_spec, CypherScalar.arr.sizeOf_spec] at h1 ⊢
        omega)]
      rfl

private theorem ofCoreVal?_ofCypherScalar (x : CoreScalar) :
    ofCoreVal? (ofCypherScalar x.val) = some x := by
  unfold ofCoreVal?
  rw [coreValue_toCypherScalar?_ofCypherScalar x.val x.property]
  have hc : isCoreScalar x.val = true := (isCoreScalar_iff x.val).mpr x.property
  simp only [hc, ↓reduceDIte]

private theorem ofCypherScalar_inj_coreValue {x y : CoreScalar}
    (h : ofCypherScalar x.val = ofCypherScalar y.val) : x = y := by
  have hx := coreValue_toCypherScalar?_ofCypherScalar x.val x.property
  have hy := coreValue_toCypherScalar?_ofCypherScalar y.val y.property
  rw [h] at hx
  rw [hy] at hx
  injection hx with hval
  exact Subtype.ext hval.symm

private def liftElements : List (Option CypherScalar) → List (Option CoreScalar)
  | [] => []
  | none :: rest => none :: liftElements rest
  | some s :: rest =>
    (if hc : isCoreScalar s = true then some ⟨s, (isCoreScalar_iff s).mp hc⟩ else none) ::
      liftElements rest

private def unliftOpt (o : Option CoreScalar) : Option CypherScalar :=
  o.map Subtype.val

private theorem unliftOpt_inj {a b : Option CoreScalar} (h : unliftOpt a = unliftOpt b) : a = b := by
  cases a <;> cases b <;> simp [unliftOpt] at h ⊢
  exact Subtype.ext h

private theorem unliftOpt_list_inj {xs ys : List (Option CoreScalar)}
    (h : xs.map unliftOpt = ys.map unliftOpt) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [unliftOpt_inj h.1, ih h.2]

private theorem coreValue_arr (xs : List (Option CoreScalar)) :
    Value.CoreValue (ofCypherScalar (.arr (xs.map unliftOpt))) := by
  simp only [ofCypherScalar, Value.CoreValue]
  exact coreValue_ofCypherScalarOptList xs

/-- `Scalar` instance on `CoreScalar`, inheriting every operation from `CypherScalar` /
`Cypher.Value` while staying strictly within the `CoreValue` fragment. -/
instance : Scalar CoreScalar where
  ofLit
    | .null => none
    | .bool b => some ⟨.bool b, coreValue_bool b⟩
    | .int i => some ⟨.int i, coreValue_int i⟩
    | .float _ => none
    | .string s => some ⟨.string s, coreValue_string s⟩
  ofBool b := ⟨.bool b, coreValue_bool b⟩
  truth x := Scalar.truth x.val
  ofNat n := ⟨.int n, coreValue_int n⟩
  compare x y := Scalar.compare x.val y.val
  order x y := Scalar.order x.val y.val
  arith op x y :=
    match Value.arith (arithOpToCypher op)
        (ofCypherScalar x.val) (ofCypherScalar y.val) with
    | .ok v => ofCoreVal? v
    | .error _ => none
  sum xs :=
    match Cypher.sumValues (xs.map fun x => ofCypherScalar x.val) with
    | .ok v => (ofCoreVal? v).getD ⟨.int 0, coreValue_int 0⟩
    | .error _ => ⟨.int 0, coreValue_int 0⟩
  avg xs :=
    match Cypher.avgValues (xs.map fun x => ofCypherScalar x.val) with
    | .ok v => ofCoreVal? v
    | .error _ => none
  min xs := ofCoreVal? (Cypher.extremum (· == .lt) (xs.map fun x => ofCypherScalar x.val))
  max xs := ofCoreVal? (Cypher.extremum (· == .gt) (xs.map fun x => ofCypherScalar x.val))
  mkList xs := ⟨.arr (xs.map fun x => some x.val), by
    simpa [List.map_map, Function.comp, unliftOpt] using coreValue_arr (xs.map some)⟩
  nullableList xs := ⟨.arr (xs.map unliftOpt), coreValue_arr xs⟩
  elements x := liftElements (Scalar.elements x.val)
  size x := (Scalar.size x.val).bind fun s =>
    if hc : isCoreScalar s = true then some ⟨s, (isCoreScalar_iff s).mp hc⟩ else none
  abs x :=
    match Cypher.callFn emptyGraph "abs" [ofCypherScalar x.val] with
    | .ok v => ofCoreVal? v
    | .error _ => none
  cypherEq x y := Scalar.cypherEq x.val y.val
  equiv x y := Scalar.equiv x.val y.val
  neg x :=
    match Value.neg (ofCypherScalar x.val) with
    | .ok v => ofCoreVal? v
    | .error _ => none
  strPred op x y := Scalar.strPred op x.val y.val
  evalFn name args :=
    let vals := args.map fun o => ofCypherScalarOpt (unliftOpt o)
    let result := match name with
      | "cypher_in" =>
        match vals with
        | [needle, haystack] => Cypher.inListValue needle haystack
        | _ => Cypher.callFn emptyGraph name vals
      | "property" =>
        match vals with
        | [value, .string key] => Cypher.propOf emptyGraph value key
        | _ => Cypher.callFn emptyGraph name vals
      | _ => Cypher.callFn emptyGraph name vals
    match result with
    | .ok v => ofCoreVal? v
    | .error _ => none
  truth_ofBool _ := rfl
  ofLit_null := rfl
  ofLit_bool _ := rfl
  ofLit_zero := rfl
  ofLit_one := rfl
  ofLit_int_isSome _ := rfl
  ofLit_string_isSome _ := rfl
  ofLit_int_inj _ _ _ h₁ h₂ := by cases h₁; cases h₂; rfl
  ofLit_string_inj _ _ _ h₁ h₂ := by cases h₁; cases h₂; rfl
  nullableList_inj xs ys h := by
    have hval : CypherScalar.arr (xs.map unliftOpt) = CypherScalar.arr (ys.map unliftOpt) :=
      congrArg Subtype.val h
    exact unliftOpt_list_inj (CypherScalar.arr.inj hval)
  compare_ofNat_zero n := Scalar.compare_ofNat_zero (α := CypherScalar) n

/-! ### Discharged `*Laws CoreScalar` Instances (via `ValueLaws.lean`) -/

/-- `Scalar.OrderLaws CoreScalar`: `Value.order` is a total preorder on `CoreValue`
(directly from `Value.strictWeakCmp_order_floatFree` in `ValueLaws.lean`). -/
theorem orderLaws_coreScalar : Scalar.OrderLaws CoreScalar where
  swap a b := by
    exact Value.strictWeakCmp_order_floatFree.swap
      ⟨ofCypherScalar a.val, a.property.floatFree⟩
      ⟨ofCypherScalar b.val, b.property.floatFree⟩
  trans a b c hab hbc := by
    exact Value.strictWeakCmp_order_floatFree.trans_le
      (x := ⟨ofCypherScalar a.val, a.property.floatFree⟩)
      (y := ⟨ofCypherScalar b.val, b.property.floatFree⟩)
      (z := ⟨ofCypherScalar c.val, c.property.floatFree⟩)
      hab hbc

private theorem cmp3_eq_imp_eq_core {x y : CoreScalar}
    (h : Scalar.compare x y = some .eq) : x = y := by
  have ho : Value.order (ofCypherScalar x.val) (ofCypherScalar y.val) = .eq :=
    Value.coreValue_cmp3_eq_order x.property y.property h
  exact ofCypherScalar_inj_coreValue
    ((Value.coreValue_order_eq_iff_eq x.property y.property).mp ho)

private theorem cmp3_swap_core (x y : CoreScalar) :
    Scalar.compare y x = (Scalar.compare x y).map Ordering.swap :=
  Value.cmp3_swap x.property.floatFree y.property.floatFree

private theorem cmp3_gt_iff_lt_core (x y : CoreScalar) :
    Scalar.compare x y = some .gt ↔ Scalar.compare y x = some .lt := by
  rw [cmp3_swap_core x y]
  cases Scalar.compare x y with
  | none => simp
  | some o => cases o <;> simp

private theorem cmp3_trans_lt_core {x y z : CoreScalar}
    (h1 : Scalar.compare x y = some .lt) (h2 : Scalar.compare y z = some .lt) :
    Scalar.compare x z = some .lt :=
  Value.cmp3_trans_lt x.property.floatFree y.property.floatFree z.property.floatFree h1 h2

private theorem cmp3_trans_gt_core {x y z : CoreScalar}
    (h1 : Scalar.compare x y = some .gt) (h2 : Scalar.compare y z = some .gt) :
    Scalar.compare x z = some .gt :=
  (cmp3_gt_iff_lt_core x z).mpr
    (cmp3_trans_lt_core ((cmp3_gt_iff_lt_core y z).mp h2) ((cmp3_gt_iff_lt_core x y).mp h1))

/-- `RangeOrderLaws CoreScalar`: `Value.cmp3` satisfies integer comparison and full
range transitivity on `CoreScalar` (directly from `ValueLaws.lean`). -/
theorem rangeOrderLaws_coreScalar : RangeOrderLaws CoreScalar where
  compare_int i j x y hx hy := by
    cases hx; cases hy; rfl
  compare_gt_of_gt_ge x y z h1 h2 := by
    rcases h2 with h2 | h2
    · exact cmp3_trans_gt_core h1 h2
    · rw [← cmp3_eq_imp_eq_core h2]; exact h1
  compare_gt_of_ge_gt x y z h1 h2 := by
    rcases h1 with h1 | h1
    · exact cmp3_trans_gt_core h1 h2
    · rw [cmp3_eq_imp_eq_core h1]; exact h2
  compare_ge_of_ge_ge x y z h1 h2 := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (cmp3_trans_gt_core h1 h2)
      · rw [← cmp3_eq_imp_eq_core h2]; exact Or.inl h1
    · rw [cmp3_eq_imp_eq_core h1]; exact h2
  compare_lt_of_lt_le x y z h1 h2 := by
    rcases h2 with h2 | h2
    · exact cmp3_trans_lt_core h1 h2
    · rw [← cmp3_eq_imp_eq_core h2]; exact h1
  compare_lt_of_le_lt x y z h1 h2 := by
    rcases h1 with h1 | h1
    · exact cmp3_trans_lt_core h1 h2
    · rw [cmp3_eq_imp_eq_core h1]; exact h2
  compare_le_of_le_le x y z h1 h2 := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (cmp3_trans_lt_core h1 h2)
      · rw [← cmp3_eq_imp_eq_core h2]; exact Or.inl h1
    · rw [cmp3_eq_imp_eq_core h1]; exact h2

/-! #### `MIN` / `MAX` Uniqueness on `CoreScalar` -/

private theorem extremum_min_step_spec :
    ∀ (xs : List CoreScalar) (acc : CoreScalar),
      ∃ m : CoreScalar,
        (xs.map fun x => ofCypherScalar x.val).foldl
          (fun a v => if a.isNull || (Value.order v a == .lt) then v else a)
          (ofCypherScalar acc.val) = ofCypherScalar m.val ∧
        (m = acc ∨ m ∈ xs) ∧
        Scalar.order m acc ≠ .gt ∧
        ∀ x ∈ xs, Scalar.order m x ≠ .gt
  | [], acc =>
    ⟨acc, rfl, Or.inl rfl, by rw [orderLaws_coreScalar.refl]; decide, fun _ h => by cases h⟩
  | hd :: xs, acc => by
    simp only [List.map_cons, List.foldl_cons, ofCypherScalar_nonNull, Bool.false_or]
    by_cases hlt : Value.order (ofCypherScalar hd.val) (ofCypherScalar acc.val) = .lt
    · have hbeq : (Value.order (ofCypherScalar hd.val) (ofCypherScalar acc.val) == .lt) = true :=
        beq_iff_eq.mpr hlt
      rw [if_pos hbeq]
      obtain ⟨m, hfold, hmem, hmhd, hall⟩ := extremum_min_step_spec xs hd
      refine ⟨m, hfold, ?_, ?_, ?_⟩
      · rcases hmem with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · exact orderLaws_coreScalar.trans m hd acc hmhd (by simp [Scalar.order, hlt])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hmhd
        · exact hall y hy'
    · have hbeq : (Value.order (ofCypherScalar hd.val) (ofCypherScalar acc.val) == .lt) = false :=
        beq_false_of_ne hlt
      rw [if_neg (by simp [hbeq])]
      obtain ⟨m, hfold, hmem, hmacc, hall⟩ := extremum_min_step_spec xs acc
      refine ⟨m, hfold, ?_, hmacc, ?_⟩
      · rcases hmem with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · intro y hy
        rcases List.mem_cons.mp hy with hyEq | hy'
        · subst hyEq
          have hahd : Scalar.order acc y ≠ .gt := by
            intro hgt
            exact hlt ((orderLaws_coreScalar.gt_iff_lt acc y).mp hgt)
          exact orderLaws_coreScalar.trans m acc y hmacc hahd
        · exact hall y hy'

private theorem extremum_max_step_spec :
    ∀ (xs : List CoreScalar) (acc : CoreScalar),
      ∃ m : CoreScalar,
        (xs.map fun x => ofCypherScalar x.val).foldl
          (fun a v => if a.isNull || (Value.order v a == .gt) then v else a)
          (ofCypherScalar acc.val) = ofCypherScalar m.val ∧
        (m = acc ∨ m ∈ xs) ∧
        Scalar.order acc m ≠ .gt ∧
        ∀ x ∈ xs, Scalar.order x m ≠ .gt
  | [], acc =>
    ⟨acc, rfl, Or.inl rfl, by rw [orderLaws_coreScalar.refl]; decide, fun _ h => by cases h⟩
  | hd :: xs, acc => by
    simp only [List.map_cons, List.foldl_cons, ofCypherScalar_nonNull, Bool.false_or]
    by_cases hgt : Value.order (ofCypherScalar hd.val) (ofCypherScalar acc.val) = .gt
    · have hbeq : (Value.order (ofCypherScalar hd.val) (ofCypherScalar acc.val) == .gt) = true :=
        beq_iff_eq.mpr hgt
      rw [if_pos hbeq]
      obtain ⟨m, hfold, hmem, hhdm, hall⟩ := extremum_max_step_spec xs hd
      refine ⟨m, hfold, ?_, ?_, ?_⟩
      · rcases hmem with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · have hahd : Scalar.order acc hd ≠ .gt := by
          have := (orderLaws_coreScalar.gt_iff_lt hd acc).mp hgt
          simp [this]
        exact orderLaws_coreScalar.trans acc hd m hahd hhdm
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hhdm
        · exact hall y hy'
    · have hbeq : (Value.order (ofCypherScalar hd.val) (ofCypherScalar acc.val) == .gt) = false :=
        beq_false_of_ne hgt
      rw [if_neg (by simp [hbeq])]
      obtain ⟨m, hfold, hmem, haccm, hall⟩ := extremum_max_step_spec xs acc
      refine ⟨m, hfold, ?_, haccm, ?_⟩
      · rcases hmem with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · intro y hy
        rcases List.mem_cons.mp hy with hyEq | hy'
        · subst hyEq
          exact orderLaws_coreScalar.trans y acc m hgt haccm
        · exact hall y hy'

private theorem min_coreScalar_spec (xs : List CoreScalar) :
    (xs = [] ∧ Scalar.min xs = none) ∨
    (∃ m : CoreScalar, Scalar.min xs = some m ∧ m ∈ xs ∧ ∀ x ∈ xs, Scalar.order m x ≠ .gt) := by
  cases xs with
  | nil =>
    exact Or.inl ⟨rfl, by simp [Scalar.min, Cypher.extremum, ofCoreVal?, toCypherScalar?]⟩
  | cons a rest =>
    right
    obtain ⟨m, hfold, hmem, hma, hall⟩ := extremum_min_step_spec rest a
    refine ⟨m, ?_, ?_, ?_⟩
    · change ofCoreVal? (Cypher.extremum (· == .lt)
        (ofCypherScalar a.val :: rest.map fun x => ofCypherScalar x.val)) = some m
      unfold Cypher.extremum
      rw [List.foldl_cons]
      have hinit : (if (Value.null).isNull || (Value.order (ofCypherScalar a.val) .null == .lt)
          then ofCypherScalar a.val else .null) = ofCypherScalar a.val := rfl
      rw [hinit, hfold]
      exact ofCoreVal?_ofCypherScalar m
    · rcases hmem with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hma
      · exact hall x hx'

private theorem max_coreScalar_spec (xs : List CoreScalar) :
    (xs = [] ∧ Scalar.max xs = none) ∨
    (∃ m : CoreScalar, Scalar.max xs = some m ∧ m ∈ xs ∧ ∀ x ∈ xs, Scalar.order x m ≠ .gt) := by
  cases xs with
  | nil =>
    exact Or.inl ⟨rfl, by simp [Scalar.max, Cypher.extremum, ofCoreVal?, toCypherScalar?]⟩
  | cons a rest =>
    right
    obtain ⟨m, hfold, hmem, ham, hall⟩ := extremum_max_step_spec rest a
    refine ⟨m, ?_, ?_, ?_⟩
    · change ofCoreVal? (Cypher.extremum (· == .gt)
        (ofCypherScalar a.val :: rest.map fun x => ofCypherScalar x.val)) = some m
      unfold Cypher.extremum
      rw [List.foldl_cons]
      have hinit : (if (Value.null).isNull || (Value.order (ofCypherScalar a.val) .null == .gt)
          then ofCypherScalar a.val else .null) = ofCypherScalar a.val := rfl
      rw [hinit, hfold]
      exact ofCoreVal?_ofCypherScalar m
    · rcases hmem with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ham
      · exact hall x hx'

private theorem coreScalar_antisymm {a b : CoreScalar}
    (h1 : Scalar.order a b ≠ .gt) (h2 : Scalar.order b a ≠ .gt) : a = b := by
  have heq : Value.order (ofCypherScalar a.val) (ofCypherScalar b.val) = .eq := by
    have hsw := orderLaws_coreScalar.swap a b
    cases ho : Scalar.order a b with
    | eq => exact ho
    | gt => exact absurd ho h1
    | lt => rw [ho] at hsw; exact absurd hsw h2
  exact ofCypherScalar_inj_coreValue
    ((Value.coreValue_order_eq_iff_eq a.property b.property).mp heq)

private theorem min_eq_of_mem_iff_core {xs ys : List CoreScalar}
    (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : Scalar.min xs = Scalar.min ys := by
  rcases min_coreScalar_spec xs with ⟨rfl, hx⟩ | ⟨mx, hmx, hmx_in, hmx_le⟩
  · rcases min_coreScalar_spec ys with ⟨_, hy⟩ | ⟨my, _, hmy_in, _⟩
    · rw [hx, hy]
    · exact absurd ((hiff my).mpr hmy_in) (by simp)
  · rcases min_coreScalar_spec ys with ⟨rfl, _⟩ | ⟨my, hmy, hmy_in, hmy_le⟩
    · exact absurd ((hiff mx).mp hmx_in) (by simp)
    · rw [hmx, hmy]
      exact congrArg some (coreScalar_antisymm
        (hmx_le my ((hiff my).mpr hmy_in))
        (hmy_le mx ((hiff mx).mp hmx_in)))

private theorem max_eq_of_mem_iff_core {xs ys : List CoreScalar}
    (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : Scalar.max xs = Scalar.max ys := by
  rcases max_coreScalar_spec xs with ⟨rfl, hx⟩ | ⟨mx, hmx, hmx_in, hmx_ge⟩
  · rcases max_coreScalar_spec ys with ⟨_, hy⟩ | ⟨my, _, hmy_in, _⟩
    · rw [hx, hy]
    · exact absurd ((hiff my).mpr hmy_in) (by simp)
  · rcases max_coreScalar_spec ys with ⟨rfl, _⟩ | ⟨my, hmy, hmy_in, hmy_ge⟩
    · exact absurd ((hiff mx).mp hmx_in) (by simp)
    · rw [hmx, hmy]
      exact congrArg some (coreScalar_antisymm
        (hmy_ge mx ((hiff mx).mp hmx_in))
        (hmx_ge my ((hiff my).mpr hmy_in)))

private theorem mem_filterMap_id_iff {β : Type} (xs : List (Option β)) (a : β) :
    a ∈ xs.filterMap id ↔ some a ∈ xs := by
  simp [List.mem_filterMap]

/-- `DistinctAggLaws CoreScalar`: `MIN` and `MAX` depend only on the set of non-NULL
`CoreScalar` values present. -/
theorem distinctAggLaws_coreScalar : DistinctAggLaws CoreScalar where
  min_set_eq hiff := by
    simp only [aggCells]
    exact min_eq_of_mem_iff_core fun a => by
      rw [mem_filterMap_id_iff, mem_filterMap_id_iff]; exact hiff a
  max_set_eq hiff := by
    simp only [aggCells]
    exact max_eq_of_mem_iff_core fun a => by
      rw [mem_filterMap_id_iff, mem_filterMap_id_iff]; exact hiff a

/-- `MIN` is permutation-invariant on `CoreScalar`. -/
theorem min_perm_coreScalar {xs ys : List CoreScalar} (hp : xs.Perm ys) :
    Scalar.min xs = Scalar.min ys :=
  min_eq_of_mem_iff_core fun _ => hp.mem_iff

/-- `MAX` is permutation-invariant on `CoreScalar`. -/
theorem max_perm_coreScalar {xs ys : List CoreScalar} (hp : xs.Perm ys) :
    Scalar.max xs = Scalar.max ys :=
  max_eq_of_mem_iff_core fun _ => hp.mem_iff

/-- `MIN` decomposes over partitions on `CoreScalar`. -/
theorem min_flatten_coreScalar (gss : List (List (Option CoreScalar))) :
    aggCells .min (gss.map (aggCells .min)) = aggCells .min gss.flatten := by
  change Scalar.min ((gss.map fun g => Scalar.min (g.filterMap id)).filterMap id) =
    Scalar.min (gss.flatten.filterMap id)
  rcases min_coreScalar_spec ((gss.map fun g => Scalar.min (g.filterMap id)).filterMap id)
      with ⟨hempty, hlhs⟩ | ⟨m1, hm1, hm1_in, hm1_le⟩
  · rcases min_coreScalar_spec (gss.flatten.filterMap id) with ⟨_, hrhs⟩ | ⟨m2, _, hm2_in, _⟩
    · rw [hlhs, hrhs]
    · rw [mem_filterMap_id_iff, List.mem_flatten] at hm2_in
      obtain ⟨g, hg, hm2_g⟩ := hm2_in
      rcases min_coreScalar_spec (g.filterMap id) with ⟨hgnil, _⟩ | ⟨mg, hmg, _, _⟩
      · have : m2 ∈ g.filterMap id := (mem_filterMap_id_iff g m2).mpr hm2_g
        rw [hgnil] at this; cases this
      · have hmg_in : mg ∈ (gss.map fun g => Scalar.min (g.filterMap id)).filterMap id := by
          rw [mem_filterMap_id_iff]
          exact List.mem_map.mpr ⟨g, hg, hmg⟩
        rw [hempty] at hmg_in; cases hmg_in
  · rcases min_coreScalar_spec (gss.flatten.filterMap id) with ⟨hfnil, _⟩ | ⟨m2, hm2, hm2_in, hm2_le⟩
    · rw [mem_filterMap_id_iff] at hm1_in
      obtain ⟨g, hg, hmg⟩ := List.mem_map.mp hm1_in
      rcases min_coreScalar_spec (g.filterMap id) with ⟨_, hgnone⟩ | ⟨mg, hmg', hmg_in, _⟩
      · rw [hgnone] at hmg; cases hmg
      · have : mg ∈ gss.flatten.filterMap id := by
          rw [mem_filterMap_id_iff, List.mem_flatten]
          exact ⟨g, hg, (mem_filterMap_id_iff g mg).mp hmg_in⟩
        rw [hfnil] at this; cases this
    · rw [hm1, hm2]
      apply congrArg some
      apply coreScalar_antisymm
      · rw [mem_filterMap_id_iff, List.mem_flatten] at hm2_in
        obtain ⟨g, hg, hm2_g⟩ := hm2_in
        rcases min_coreScalar_spec (g.filterMap id) with ⟨hgnil, _⟩ | ⟨mg, hmg, _, hmg_le⟩
        · have : m2 ∈ g.filterMap id := (mem_filterMap_id_iff g m2).mpr hm2_g
          rw [hgnil] at this; cases this
        · have hmg_in : mg ∈ (gss.map fun g => Scalar.min (g.filterMap id)).filterMap id := by
            rw [mem_filterMap_id_iff]
            exact List.mem_map.mpr ⟨g, hg, hmg⟩
          exact orderLaws_coreScalar.trans m1 mg m2 (hm1_le mg hmg_in)
            (hmg_le m2 ((mem_filterMap_id_iff g m2).mpr hm2_g))
      · rw [mem_filterMap_id_iff] at hm1_in
        obtain ⟨g, hg, hmg⟩ := List.mem_map.mp hm1_in
        rcases min_coreScalar_spec (g.filterMap id) with ⟨_, hgnone⟩ | ⟨mg, hmg', hmg_in, _⟩
        · rw [hgnone] at hmg; cases hmg
        · rw [hmg'] at hmg; injection hmg with heq; subst heq
          exact hm2_le mg (by
            rw [mem_filterMap_id_iff, List.mem_flatten]
            exact ⟨g, hg, (mem_filterMap_id_iff g mg).mp hmg_in⟩)

/-- `MAX` decomposes over partitions on `CoreScalar`. -/
theorem max_flatten_coreScalar (gss : List (List (Option CoreScalar))) :
    aggCells .max (gss.map (aggCells .max)) = aggCells .max gss.flatten := by
  change Scalar.max ((gss.map fun g => Scalar.max (g.filterMap id)).filterMap id) =
    Scalar.max (gss.flatten.filterMap id)
  rcases max_coreScalar_spec ((gss.map fun g => Scalar.max (g.filterMap id)).filterMap id)
      with ⟨hempty, hlhs⟩ | ⟨m1, hm1, hm1_in, hm1_ge⟩
  · rcases max_coreScalar_spec (gss.flatten.filterMap id) with ⟨_, hrhs⟩ | ⟨m2, _, hm2_in, _⟩
    · rw [hlhs, hrhs]
    · rw [mem_filterMap_id_iff, List.mem_flatten] at hm2_in
      obtain ⟨g, hg, hm2_g⟩ := hm2_in
      rcases max_coreScalar_spec (g.filterMap id) with ⟨hgnil, _⟩ | ⟨mg, hmg, _, _⟩
      · have : m2 ∈ g.filterMap id := (mem_filterMap_id_iff g m2).mpr hm2_g
        rw [hgnil] at this; cases this
      · have hmg_in : mg ∈ (gss.map fun g => Scalar.max (g.filterMap id)).filterMap id := by
          rw [mem_filterMap_id_iff]
          exact List.mem_map.mpr ⟨g, hg, hmg⟩
        rw [hempty] at hmg_in; cases hmg_in
  · rcases max_coreScalar_spec (gss.flatten.filterMap id) with ⟨hfnil, _⟩ | ⟨m2, hm2, hm2_in, hm2_ge⟩
    · rw [mem_filterMap_id_iff] at hm1_in
      obtain ⟨g, hg, hmg⟩ := List.mem_map.mp hm1_in
      rcases max_coreScalar_spec (g.filterMap id) with ⟨_, hgnone⟩ | ⟨mg, hmg', hmg_in, _⟩
      · rw [hgnone] at hmg; cases hmg
      · have : mg ∈ gss.flatten.filterMap id := by
          rw [mem_filterMap_id_iff, List.mem_flatten]
          exact ⟨g, hg, (mem_filterMap_id_iff g mg).mp hmg_in⟩
        rw [hfnil] at this; cases this
    · rw [hm1, hm2]
      apply congrArg some
      apply coreScalar_antisymm
      · rw [mem_filterMap_id_iff] at hm1_in
        obtain ⟨g, hg, hmg⟩ := List.mem_map.mp hm1_in
        rcases max_coreScalar_spec (g.filterMap id) with ⟨_, hgnone⟩ | ⟨mg, hmg', hmg_in, _⟩
        · rw [hgnone] at hmg; cases hmg
        · rw [hmg'] at hmg; injection hmg with heq; subst heq
          exact hm2_ge mg (by
            rw [mem_filterMap_id_iff, List.mem_flatten]
            exact ⟨g, hg, (mem_filterMap_id_iff g mg).mp hmg_in⟩)
      · rw [mem_filterMap_id_iff, List.mem_flatten] at hm2_in
        obtain ⟨g, hg, hm2_g⟩ := hm2_in
        rcases max_coreScalar_spec (g.filterMap id) with ⟨hgnil, _⟩ | ⟨mg, hmg, _, hmg_ge⟩
        · have : m2 ∈ g.filterMap id := (mem_filterMap_id_iff g m2).mpr hm2_g
          rw [hgnil] at this; cases this
        · have hmg_in : mg ∈ (gss.map fun g => Scalar.max (g.filterMap id)).filterMap id := by
            rw [mem_filterMap_id_iff]
            exact List.mem_map.mpr ⟨g, hg, hmg⟩
          exact orderLaws_coreScalar.trans m2 mg m1
            (hmg_ge m2 ((mem_filterMap_id_iff g m2).mpr hm2_g))
            (hm1_ge mg hmg_in)

private theorem callFn_coalesce (vs : List Value) :
    Cypher.callFn emptyGraph "coalesce" vs = .ok ((vs.find? (!·.isNull)).getD .null) := rfl

private theorem evalFn_coalesce_core (xs : List (Option CoreScalar)) :
    Scalar.evalFn "coalesce" xs =
      ofCoreVal? (((xs.map fun o => ofCypherScalarOpt (unliftOpt o)).find? (!·.isNull)).getD .null) :=
  rfl

/-- `COALESCE` first-non-null law holds unconditionally on `CoreScalar` (discharging the
hypothesis of `coalesceSimplify_sound` and `caseAndCoalesceSimplify_sound`). -/
theorem coalesce_coreScalar :
    ∀ xs : List (Option CoreScalar), Scalar.evalFn "coalesce" xs = xs.findSome? id := by
  intro xs
  rw [evalFn_coalesce_core]
  induction xs with
  | nil => simp [ofCoreVal?, toCypherScalar?]
  | cons o rest ih =>
    cases o with
    | none =>
      simpa [unliftOpt, ofCypherScalarOpt, Value.isNull] using ih
    | some x =>
      have hx : ofCypherScalarOpt (unliftOpt (some x)) = ofCypherScalar x.val := rfl
      simp only [List.map_cons, hx, List.find?_cons, ofCypherScalar_nonNull, Bool.not_false,
        Option.getD_some, List.findSome?_cons, id]
      exact ofCoreVal?_ofCypherScalar x

/-- `CountPosLaws CoreScalar`. -/
theorem countPosLaws_coreScalar : CountPosLaws CoreScalar where
  ofNat_gt_zero n := countPosLaws_cypherScalar.ofNat_gt_zero n

/-- `CastIdem CoreScalar`. -/
theorem castIdem_coreScalar : CastIdem CoreScalar where
  cast_idem _ _ := rfl

/-- `JsonExtractLaws CoreScalar`. -/
theorem jsonExtractLaws_coreScalar : JsonExtractLaws CoreScalar where
  extract_prune _ extFn _ hext _ _ _ _ _ _ _ := by
    simp only [isJsonExtractFn, Bool.or_eq_true, beq_iff_eq] at hext
    rcases hext with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl

/-! ### End-to-End `*_value` Corollaries on `CoreScalar` -/

theorem unionTopK_observes_value (db : Tables CoreScalar) (q : Query) :
    Observes q (evalQuery db (unionTopK q)) (evalQuery db q) :=
  unionTopK_observes orderLaws_coreScalar db q

theorem groupByTopKey_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (groupByTopKey q) = evalQuery db q :=
  groupByTopKey_sound orderLaws_coreScalar db q

theorem topNPushdown_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (topNPushdown q) = evalQuery db q :=
  topNPushdown_sound orderLaws_coreScalar db q

theorem eliminateSatisfiedSort_sound_value (db : Tables CoreScalar) (S : Stack CoreScalar)
    (fsm : OrderFsm) (d : Bool) (items : List (Sql.Expr × String)) (froms : List From)
    (filter : List Sql.Expr) (grp : Option (List Sql.Expr)) (ord : OrderSpec)
    (off : Nat) (lim : Option Nat)
    (hs : let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
          let groups : List (Level CoreScalar × List (Level CoreScalar)) := match grp with
            | none => kept.map fun lv => (lv, [lv])
            | some [] => [(kept.headD [], kept)]
            | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)
          let out := groups.map fun p => evalItems db (S ++ [p.1]) p.2 items
          let out := if d then uniqueBy id out else out
          SortedBy (rowCmp fsm.current) out ∧ SatisfiesFDs fsm.fds out) :
    evalSelect db S (eliminateSatisfiedSort fsm (.mk d items froms filter grp ord off lim)) =
    evalSelect db S (.mk d items froms filter grp ord off lim) :=
  eliminateSatisfiedSort_sound orderLaws_coreScalar db S fsm d items froms filter grp ord off lim hs

theorem orderImplies_sound_value (fds : List FD) (o1 o2 : OrderSpec)
    (rows : List (OutRow CoreScalar))
    (hs : SortedBy (rowCmp o1) rows) (hfd : SatisfiesFDs fds rows)
    (himp : orderImplies fds o1 o2 = true) :
    SortedBy (rowCmp o2) rows ∧ orderRows o2 rows = rows :=
  orderImplies_sound orderLaws_coreScalar fds o1 o2 rows hs hfd himp

theorem redundantPredElim_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (redundantPredElim q) = evalQuery db q :=
  redundantPredElim_sound rangeOrderLaws_coreScalar db q

theorem aggDistinctSharedState_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (aggDistinctSharedState q) = evalQuery db q :=
  aggDistinctSharedState_sound distinctAggLaws_coreScalar db q

theorem coalesceSimplify_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (coalesceSimplify "coalesce" q) = evalQuery db q :=
  coalesceSimplify_sound db "coalesce" coalesce_coreScalar q

theorem caseAndCoalesceSimplify_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (caseAndCoalesceSimplify "coalesce" q) = evalQuery db q :=
  caseAndCoalesceSimplify_sound db "coalesce" coalesce_coreScalar q

theorem selfJoinToAggregate_perm_value (db : Tables CoreScalar) (q : Query) :
    List.Perm (evalQuery db (selfJoinToAggregate q)) (evalQuery db q) :=
  selfJoinToAggregate_perm countPosLaws_coreScalar db q

theorem castSimplify_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (castSimplify q) = evalQuery db q :=
  castSimplify_sound castIdem_coreScalar db q

theorem pruneNestedFields_sound_value (db : Tables CoreScalar) (q : Query) :
    evalQuery db (pruneNestedFields q) = evalQuery db q :=
  pruneNestedFields_sound jsonExtractLaws_coreScalar db q

end CoreScalar

/-! ## Part 3: `CypherLean.HopExample.Val` (Unbounded-Integer `Scalar` Domain) -/

section HopExampleVal

open CypherLean.HopExample (Val)

private def valSumFold (acc : Int) (xs : List Val) : Int :=
  xs.foldl (fun a v => match v with | .i x => a + x | _ => a) acc

private theorem valSumFold_add (acc : Int) :
    ∀ xs : List Val, valSumFold acc xs = acc + valSumFold 0 xs
  | [] => by simp [valSumFold]
  | .i x :: rest => by
    have h1 : valSumFold acc (.i x :: rest) = valSumFold (acc + x) rest := rfl
    have h2 : valSumFold 0 (.i x :: rest) = valSumFold x rest := by
      simp [valSumFold]
    rw [h1, h2, valSumFold_add (acc + x) rest, valSumFold_add x rest]
    omega
  | .s str :: rest => by
    have h1 : valSumFold acc (.s str :: rest) = valSumFold acc rest := rfl
    have h2 : valSumFold 0 (.s str :: rest) = valSumFold 0 rest := rfl
    rw [h1, h2]
    exact valSumFold_add acc rest
  | .a xs :: rest => by
    have h1 : valSumFold acc (.a xs :: rest) = valSumFold acc rest := rfl
    have h2 : valSumFold 0 (.a xs :: rest) = valSumFold 0 rest := rfl
    rw [h1, h2]
    exact valSumFold_add acc rest

private theorem valSumFold_append (xs ys : List Val) :
    valSumFold 0 (xs ++ ys) = valSumFold 0 xs + valSumFold 0 ys := by
  have h : valSumFold 0 (xs ++ ys) = valSumFold (valSumFold 0 xs) ys :=
    List.foldl_append
  rw [h, valSumFold_add]

private theorem valSumFold_perm {xs ys : List Val} (hp : xs.Perm ys) :
    valSumFold 0 xs = valSumFold 0 ys := by
  induction hp with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    cases x with
    | i n =>
      have h1 : valSumFold 0 (.i n :: l₁) = valSumFold n l₁ := by simp [valSumFold]
      have h2 : valSumFold 0 (.i n :: l₂) = valSumFold n l₂ := by simp [valSumFold]
      rw [h1, h2, valSumFold_add n l₁, valSumFold_add n l₂, ih]
    | s _ => exact ih
    | a _ => exact ih
  | swap x y rest =>
    cases x <;> cases y <;> simp only [valSumFold, List.foldl_cons, Int.zero_add]
    all_goals try rfl
    rw [Int.add_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem valSumFold_ofNat :
    ∀ ns : List Nat, valSumFold 0 (ns.map fun (n : Nat) => Val.i (n : Int)) = (ns.sum : Int)
  | [] => rfl
  | n :: ns => by
    simp only [List.map_cons, List.sum_cons]
    have h1 : valSumFold 0 (Val.i (n : Int) :: ns.map fun (m : Nat) => Val.i (m : Int)) =
        valSumFold (n : Int) (ns.map fun (m : Nat) => Val.i (m : Int)) := by
      simp [valSumFold]
    rw [h1, valSumFold_add (n : Int) _, valSumFold_ofNat ns]
    omega

/-- `Scalar.OrderLaws HopExample.Val`. -/
theorem orderLaws_val : Scalar.OrderLaws Val where
  swap a b := by
    cases a <;> cases b <;> simp [Scalar.order, Ordering.swap]
    · exact Value.strictWeakCmp_int.swap _ _
    · exact Value.strictWeakCmp_string.swap _ _
  trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [Scalar.order] at hab hbc ⊢
    · exact Value.strictWeakCmp_int.trans_le hab hbc
    · exact Value.strictWeakCmp_string.trans_le hab hbc

/-- `RangeOrderLaws HopExample.Val`. -/
theorem rangeOrderLaws_val : RangeOrderLaws Val where
  compare_int i j x y hx hy := by
    cases hx; cases hy; rfl
  compare_gt_of_gt_ge x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [Scalar.compare] at h1 h2 ⊢
    rcases h2 with h2 | h2
    · exact Value.strictWeakCmp_int.trans_gt h1 h2
    · rw [(Value.compare_int_eq_iff _ _).mp h2] at h1; exact h1
  compare_gt_of_ge_gt x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [Scalar.compare] at h1 h2 ⊢
    rcases h1 with h1 | h1
    · exact Value.strictWeakCmp_int.trans_gt h1 h2
    · rw [(Value.compare_int_eq_iff _ _).mp h1]; exact h2
  compare_ge_of_ge_ge x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [Scalar.compare] at h1 h2 ⊢
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (Value.strictWeakCmp_int.trans_gt h1 h2)
      · rw [(Value.compare_int_eq_iff _ _).mp h2] at h1; exact Or.inl h1
    · rw [(Value.compare_int_eq_iff _ _).mp h1]; exact h2
  compare_lt_of_lt_le x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [Scalar.compare] at h1 h2 ⊢
    rcases h2 with h2 | h2
    · exact Value.strictWeakCmp_int.trans_lt _ _ _ h1 h2
    · rw [(Value.compare_int_eq_iff _ _).mp h2] at h1; exact h1
  compare_lt_of_le_lt x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [Scalar.compare] at h1 h2 ⊢
    rcases h1 with h1 | h1
    · exact Value.strictWeakCmp_int.trans_lt _ _ _ h1 h2
    · rw [(Value.compare_int_eq_iff _ _).mp h1]; exact h2
  compare_le_of_le_le x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [Scalar.compare] at h1 h2 ⊢
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (Value.strictWeakCmp_int.trans_lt _ _ _ h1 h2)
      · rw [(Value.compare_int_eq_iff _ _).mp h2] at h1; exact Or.inl h1
    · rw [(Value.compare_int_eq_iff _ _).mp h1]; exact h2

/-- `TwoPhaseAggLaws HopExample.Val`. -/
theorem twoPhaseAggLaws_val : TwoPhaseAggLaws Val where
  sum_ofNat ns := by
    simp only [aggCells, Scalar.ofNat, Scalar.sum]
    have hfm : (ns.map fun (n : Nat) => some (Val.i (n : Int))).filterMap id =
        ns.map fun (n : Nat) => Val.i (n : Int) := by
      induction ns with
      | nil => rfl
      | cons n rest ih => simp [ih]
    rw [hfm]
    exact congrArg (fun k => some (Val.i k)) (valSumFold_ofNat ns)
  sum_flatten gss := by
    simp only [aggCells, Scalar.sum]
    congr 1; congr 1
    change valSumFold 0 ((gss.map fun g => some (Val.i (valSumFold 0 (g.filterMap id)))).filterMap id) =
      valSumFold 0 (gss.flatten.filterMap id)
    induction gss with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, List.filterMap_cons, id, List.flatten_cons,
        List.filterMap_append]
      rw [valSumFold_append]
      have h1 : valSumFold 0 (Val.i (valSumFold 0 (g.filterMap id)) ::
          (gs.map fun g => some (Val.i (valSumFold 0 (g.filterMap id)))).filterMap id) =
          valSumFold (valSumFold 0 (g.filterMap id))
            ((gs.map fun g => some (Val.i (valSumFold 0 (g.filterMap id)))).filterMap id) := by
        simp [valSumFold]
      rw [h1, valSumFold_add, ih]
  sum_perm hp := by
    simp only [aggCells, Scalar.sum]
    have hfm : ∀ {xs ys : List (Option Val)}, xs.Perm ys →
        (xs.filterMap id).Perm (ys.filterMap id) := by
      intro xs ys h
      induction h with
      | nil => exact .nil
      | cons o _ ih => cases o with | none => exact ih | some v => exact ih.cons v
      | swap a b _ => cases a <;> cases b <;> first | exact .refl _ | exact .swap _ _ _
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact congrArg (fun k => some (Val.i k)) (valSumFold_perm (hfm hp))
  min_flatten _ := rfl
  min_perm _ := rfl
  max_flatten _ := rfl
  max_perm _ := rfl

/-- `DistinctAggLaws HopExample.Val`. -/
theorem distinctAggLaws_val : DistinctAggLaws Val where
  min_set_eq _ := rfl
  max_set_eq _ := rfl

/-- `AggPermLaws HopExample.Val`. -/
theorem aggPermLaws_val : AggPermLaws Val where
  sum_perm hp := congrArg Val.i (valSumFold_perm hp)
  min_perm _ := rfl
  max_perm _ := rfl

/-- `AggDecompLaws HopExample.Val`. -/
theorem aggDecompLaws_val : AggDecompLaws Val where
  sum_count_nat := twoPhaseAggLaws_val.sum_ofNat
  min_flatten _ := rfl
  min_perm _ := rfl
  max_flatten _ := rfl
  max_perm _ := rfl

/-- `CountPosLaws HopExample.Val`. -/
theorem countPosLaws_val : CountPosLaws Val where
  ofNat_gt_zero n := by
    cases n with
    | zero => decide
    | succ k =>
      have hgt : compare ((k : Int) + 1) (0 : Int) = .gt := by
        simp only [compare, compareOfLessAndEq]
        rw [if_neg (by omega), if_neg (by omega)]
      simp [isTrue, cmpCell, cmpVal, Scalar.ofNat, Scalar.ofLit, Scalar.compare,
        hgt, truthOf, Scalar.truth_ofBool]

/-- `CastIdem HopExample.Val`. -/
theorem castIdem_val : CastIdem Val where
  cast_idem _ _ := rfl

/-- `JsonExtractLaws HopExample.Val`. -/
theorem jsonExtractLaws_val : JsonExtractLaws Val where
  extract_prune _ _ _ _ _ _ _ _ _ _ _ := rfl

/-! ### End-to-End `*_val` Corollaries on `HopExample.Val` -/

theorem aggTwoPhaseSplit_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (aggTwoPhaseSplit q) = evalQuery db q :=
  aggTwoPhaseSplit_sound twoPhaseAggLaws_val db q

theorem aggPushdownUnionAll_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (aggPushdownUnionAll q) = evalQuery db q :=
  aggPushdownUnionAll_sound twoPhaseAggLaws_val db q

theorem aggDistinctSharedState_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (aggDistinctSharedState q) = evalQuery db q :=
  aggDistinctSharedState_sound distinctAggLaws_val db q

theorem simplifyWindowFrame_sound_val (rows : List (Row Val))
    (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (frame : WindowFrame) (winAlias : String)
    (orderKeyUnique : Bool := false)
    (hUniq : orderKeyUnique = true → PartitionOrderKeyUnique rows partCols orderCols) :
    evalWindowFramePlan rows (simplifyWindowFrame partCols orderCols winFn frame winAlias orderKeyUnique) =
      evalFramedWindow rows partCols orderCols winFn frame winAlias :=
  simplifyWindowFrame_sound aggPermLaws_val rows partCols orderCols winFn frame winAlias orderKeyUnique hUniq

theorem aggMergeStacked_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (aggMergeStacked q) = evalQuery db q :=
  aggMergeStacked_sound aggDecompLaws_val db q

theorem redundantPredElim_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (redundantPredElim q) = evalQuery db q :=
  redundantPredElim_sound rangeOrderLaws_val db q

theorem selfJoinToAggregate_perm_val (db : Tables Val) (q : Query) :
    List.Perm (evalQuery db (selfJoinToAggregate q)) (evalQuery db q) :=
  selfJoinToAggregate_perm countPosLaws_val db q

theorem castSimplify_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (castSimplify q) = evalQuery db q :=
  castSimplify_sound castIdem_val db q

theorem pruneNestedFields_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (pruneNestedFields q) = evalQuery db q :=
  pruneNestedFields_sound jsonExtractLaws_val db q

theorem unionTopK_observes_val (db : Tables Val) (q : Query) :
    Observes q (evalQuery db (unionTopK q)) (evalQuery db q) :=
  unionTopK_observes orderLaws_val db q

theorem groupByTopKey_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (groupByTopKey q) = evalQuery db q :=
  groupByTopKey_sound orderLaws_val db q

theorem topNPushdown_sound_val (db : Tables Val) (q : Query) :
    evalQuery db (topNPushdown q) = evalQuery db q :=
  topNPushdown_sound orderLaws_val db q

end HopExampleVal

end CypherLean.Proof.ScalarLawInstances
