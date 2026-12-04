import CypherLean.Cypher.Temporal
import CypherLean.Sql.NativeTemporal

/-!
# Calendar, LocalTime, Truncation, and Native-SQL Temporal Laws

Formal, zero-`sorry`, zero-custom-axiom proofs of the arithmetic and structural
properties of `CypherLean.Cypher.Temporal` and `CypherLean.Sql.NativeTemporal`:

1. **SQL integer primitives**: exact equivalence of SQL's truncating-division
   `fmod`/`fdiv` idioms (`NativeTemporal.fmod`, `NativeTemporal.fdiv`) with
   Euclidean `Int.emod` / `Int.ediv`.
2. **Calendar bounds & periodicity**: leap-year 400-year periodicity, `daysInYear`,
   `daysInMonth`, and `daysInQuarter` bounds and sums.
3. **Proleptic Gregorian bijection**: full round-trip proof of Howard Hinnant's
   `dateToEpochDays` / `epochDaysToDate` bijection for all integers `Int` and all
   valid `CypherDate`s.
4. **Strict monotonicity of `dateToEpochDays`**: equivalence between lexicographic
   `(year, month, day)` order (`dateLt`, `cmpDate`) and integer comparison on
   epoch days, justifying SQL `DATE` / day-count comparison.
5. **Calendar projections**: bounds and round-trips for `dayOfWeek`, `quarter`,
   `ordinalDay` / `fromOrdinalDate`, `dayOfQuarter` / `fromQuarterDate`, and ISO
   week dates (`isoWeek1Monday`, `isoWeeksInYear`, `isoWeekYearAndWeek`,
   `fromIsoWeekDate`).
6. **LocalTime bijection & strict monotonicity**: round-trip and lexicographic
   order equivalence for `localTimeToNanos` / `nanosToLocalTime`.
7. **Truncation laws**: validity preservation, idempotence, and non-advancement
   of `truncateDate` and `truncateLocalTime` for every valid truncation unit.
8. **Duration normalization laws**: range, total-nanosecond preservation, and
   idempotence of `normDuration`.
9. **NativeTemporal SQL formula agreement**: exact agreement between the integer
   arithmetic formulas rendered by `CypherLean.Sql.NativeTemporal` (civil days,
   rollover-checked calendar/week/ordinal/quarter constructors, `dayOfQuarter`,
   `truncateDate`, `timeComponent`, `checkedTime`, `truncateTime`,
   `formatDuration` sign-split, and `zoneId` monotonicity) and
   `CypherLean.Cypher.Temporal`.
-/

namespace CypherLean.Proof.TemporalLaws

open CypherLean.Cypher
open CypherLean.Cypher.Temporal

private theorem ediv_eq_div (a b : Int) : Int.ediv a b = a / b := rfl
private theorem emod_eq_mod (a b : Int) : Int.emod a b = a % b := rfl

/-! ## 1. Integer Division & SQL Truncation/Floor Primitives -/

/-- SQL `fmod a b := ((a % b + b) % b)` using SQL's truncating remainder `Int.tmod`. -/
def sqlFmod (a b : Int) : Int :=
  Int.tmod (Int.tmod a b + b) b

/-- SQL `fdiv a b := (a - fmod a b) / b` using SQL's truncating division `Int.tdiv`. -/
def sqlFdiv (a b : Int) : Int :=
  Int.tdiv (a - sqlFmod a b) b

theorem tdiv_eq_ediv_of_nonneg {a b : Int} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Int.tdiv a b = Int.ediv a b := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha]; rfl

theorem tmod_eq_emod_of_nonneg {a b : Int} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Int.tmod a b = Int.emod a b := by
  rw [Int.tmod_eq_emod_of_nonneg ha]; rfl

theorem sqlFmod_eq_emod (a b : Int) (hb : 0 < b) :
    sqlFmod a b = Int.emod a b := by
  unfold sqlFmod
  have h1 : Int.tmod a b + b ≥ 0 := by
    have hlo : -b < Int.tmod a b := by
      have hneg := Int.neg_tmod a b
      by_cases ha : 0 ≤ a
      · rw [Int.tmod_eq_emod_of_nonneg ha]
        have := Int.emod_nonneg a (by omega : b ≠ 0)
        omega
      · have ha' : 0 ≤ -a := by omega
        have htm := Int.tmod_eq_emod_of_nonneg (b := b) ha'
        have hlt := Int.emod_lt_of_pos (-a) hb
        omega
    omega
  rw [tmod_eq_emod_of_nonneg h1 (by omega), emod_eq_mod, emod_eq_mod]
  have hmul : a = Int.tmod a b + b * Int.tdiv a b := by
    have := Int.tdiv_add_tmod a b
    omega
  have hdvd : a % b = Int.tmod a b % b := by
    calc a % b
        = (Int.tmod a b + b * Int.tdiv a b) % b := by rw [← hmul]
      _ = Int.tmod a b % b := Int.add_mul_emod_self_left (Int.tmod a b) b (Int.tdiv a b)
  calc (Int.tmod a b + b) % b
      = (Int.tmod a b + b * 1) % b := by rw [Int.mul_one]
    _ = Int.tmod a b % b := Int.add_mul_emod_self_left (Int.tmod a b) b 1
    _ = a % b := hdvd.symm

theorem sqlFdiv_eq_ediv (a b : Int) (hb : 0 < b) :
    sqlFdiv a b = Int.ediv a b := by
  unfold sqlFdiv
  rw [sqlFmod_eq_emod a b hb]
  have hmul : a - Int.emod a b = b * Int.ediv a b := by
    have h := Int.ediv_add_emod a b
    rw [ediv_eq_div, emod_eq_mod]
    omega
  rw [hmul, Int.mul_tdiv_cancel_left _ (by omega)]

/-! ## 2. Calendar Bounds & Leap Year Periodicity -/

theorem isLeapYear_iff (y : Int) :
    isLeapYear y = true ↔ (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 := by
  unfold isLeapYear
  simp [Bool.or_eq_true, Bool.and_eq_true]

theorem isLeapYear_add_400 (y : Int) : isLeapYear (y + 400) = isLeapYear y := by
  apply Bool.eq_iff_iff.mpr
  rw [isLeapYear_iff, isLeapYear_iff]
  omega

theorem isLeapYear_sub_400 (y : Int) : isLeapYear (y - 400) = isLeapYear y := by
  have h := isLeapYear_add_400 (y - 400)
  have heq : y - 400 + 400 = y := by omega
  rw [heq] at h
  exact h.symm

theorem isLeapYear_add_mul_400 (y k : Int) : isLeapYear (y + k * 400) = isLeapYear y := by
  apply Bool.eq_iff_iff.mpr
  rw [isLeapYear_iff, isLeapYear_iff]
  have h4 : (y + k * 400) % 4 = y % 4 := by
    have : y + k * 400 = y + 4 * (k * 100) := by omega
    rw [this, Int.add_mul_emod_self_left]
  have h100 : (y + k * 400) % 100 = y % 100 := by
    have : y + k * 400 = y + 100 * (k * 4) := by omega
    rw [this, Int.add_mul_emod_self_left]
  have h400 : (y + k * 400) % 400 = y % 400 := by
    have : y + k * 400 = y + 400 * k := by omega
    rw [this, Int.add_mul_emod_self_left]
  rw [h4, h100, h400]

theorem daysInYear_eq (y : Int) : daysInYear y = 365 ∨ daysInYear y = 366 := by
  unfold daysInYear
  cases isLeapYear y <;> simp

theorem daysInYear_add_400 (y : Int) : daysInYear (y + 400) = daysInYear y := by
  unfold daysInYear
  rw [isLeapYear_add_400]

theorem daysInMonth_bounds (y : Int) {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    28 ≤ daysInMonth y m ∧ daysInMonth y m ≤ 31 := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
            m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold daysInMonth; simp; try (cases isLeapYear y <;> simp))

theorem daysInMonth_add_400 (y : Int) (m : Nat) :
    daysInMonth (y + 400) m = daysInMonth y m := by
  unfold daysInMonth
  rw [isLeapYear_add_400]

theorem daysInMonth_sum_eq_daysInYear (y : Int) :
    daysInMonth y 1 + daysInMonth y 2 + daysInMonth y 3 + daysInMonth y 4 +
    daysInMonth y 5 + daysInMonth y 6 + daysInMonth y 7 + daysInMonth y 8 +
    daysInMonth y 9 + daysInMonth y 10 + daysInMonth y 11 + daysInMonth y 12 =
    daysInYear y := by
  unfold daysInMonth daysInYear
  cases isLeapYear y <;> rfl

theorem daysInQuarter_bounds (y : Int) {q : Nat} (h1 : 1 ≤ q) (h2 : q ≤ 4) :
    90 ≤ daysInQuarter y q ∧ daysInQuarter y q ≤ 92 := by
  have hq : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hq with rfl | rfl | rfl | rfl
  · unfold daysInQuarter daysInMonth; cases isLeapYear y <;> simp
  · unfold daysInQuarter; simp
  · unfold daysInQuarter; simp
  · unfold daysInQuarter; simp

theorem daysInQuarter_sum_eq_daysInYear (y : Int) :
    daysInQuarter y 1 + daysInQuarter y 2 + daysInQuarter y 3 + daysInQuarter y 4 =
    daysInYear y := by
  unfold daysInQuarter daysInMonth daysInYear
  cases isLeapYear y <;> rfl

theorem validDate_iff (d : CypherDate) :
    validDate d = true ↔
      1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month := by
  unfold validDate
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ## 3. Proleptic Gregorian Bijection (Howard Hinnant's Algorithm) -/

private def yearStart (yoe : Int) : Int :=
  365 * yoe + yoe / 4 - yoe / 100

private def yearEnd (yoe : Int) : Int :=
  if yoe = 399 then 146096 else yearStart (yoe + 1) - 1

private def hinnantNum (doe : Int) : Int :=
  doe - doe / 1460 + doe / 36524 - doe / 146096

private def hinnantYoe (doe : Int) : Int :=
  hinnantNum doe / 365

private theorem hinnantNum_step (doe : Int) (h0 : 0 ≤ doe) (h1 : doe < 146096) :
    hinnantNum doe ≤ hinnantNum (doe + 1) := by
  unfold hinnantNum
  omega

private theorem hinnantYoe_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 146097) :
    hinnantYoe a ≤ hinnantYoe b := by
  unfold hinnantYoe
  have hnum : hinnantNum a ≤ hinnantNum b := by
    have hstep : ∀ k : Nat, a + k < 146097 → hinnantNum a ≤ hinnantNum (a + k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hinnantNum_step (a + k) (by omega) (by omega)
        have heq : a + ↑(k + 1) = a + ↑k + 1 := by omega
        rw [heq]
        omega
    have hk := hstep (b - a).toNat (by omega)
    have heq : a + ↑(b - a).toNat = b := by omega
    rw [heq] at hk
    exact hk
  omega

private theorem hinnantYoe_yearStart (yoe : Int) (h0 : 0 ≤ yoe) (h1 : yoe < 400) :
    hinnantYoe (yearStart yoe) = yoe := by
  unfold hinnantYoe hinnantNum yearStart
  have h1460 : (365 * yoe + yoe / 4 - yoe / 100) / 1460 = yoe / 4 := by omega
  have h36524 : (365 * yoe + yoe / 4 - yoe / 100) / 36524 = yoe / 100 := by omega
  have h146096 : (365 * yoe + yoe / 4 - yoe / 100) / 146096 = 0 := by omega
  omega

private theorem hinnantYoe_yearEnd (yoe : Int) (h0 : 0 ≤ yoe) (h1 : yoe < 400) :
    hinnantYoe (yearEnd yoe) = yoe := by
  unfold hinnantYoe hinnantNum yearEnd yearStart
  by_cases h399 : yoe = 399
  · subst h399; decide
  · simp only [h399, ↓reduceIte]
    have h1460 : (365 * (yoe + 1) + (yoe + 1) / 4 - (yoe + 1) / 100 - 1) / 1460 = (yoe + 1) / 4 := by
      omega
    have h36524 : (365 * (yoe + 1) + (yoe + 1) / 4 - (yoe + 1) / 100 - 1) / 36524 = yoe / 100 := by
      omega
    have h146096 : (365 * (yoe + 1) + (yoe + 1) / 4 - (yoe + 1) / 100 - 1) / 146096 = 0 := by
      omega
    omega

private theorem yearLen_eq (era yoe : Int) (h0 : 0 ≤ yoe) (h1 : yoe < 400) :
    yearEnd yoe - yearStart yoe + 1 = if isLeapYear (era * 400 + yoe + 1) then 366 else 365 := by
  have hlp : isLeapYear (era * 400 + yoe + 1) = isLeapYear (yoe + 1) := by
    have : era * 400 + yoe + 1 = (yoe + 1) + era * 400 := by omega
    rw [this, isLeapYear_add_mul_400]
  rw [hlp]
  unfold yearEnd yearStart
  by_cases hleap : isLeapYear (yoe + 1) = true
  · rw [hleap]; simp only [↓reduceIte]
    rw [isLeapYear_iff] at hleap
    by_cases h399 : yoe = 399
    · subst h399; decide
    · simp only [h399, ↓reduceIte]; omega
  · have hfalse : isLeapYear (yoe + 1) = false := Bool.eq_false_iff.mpr hleap
    rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnleap : ¬(((yoe + 1) % 4 = 0 ∧ (yoe + 1) % 100 ≠ 0) ∨ (yoe + 1) % 400 = 0) := by
      intro h; exact hleap ((isLeapYear_iff _).mpr h)
    have h399 : yoe ≠ 399 := by intro h; subst h; exact hnleap (Or.inr (by decide))
    simp only [h399, ↓reduceIte]
    omega

private theorem hinnantYoe_of_in_year {yoe doe : Int} (h0 : 0 ≤ yoe) (h1 : yoe < 400)
    (hlo : yearStart yoe ≤ doe) (hhi : doe ≤ yearEnd yoe) :
    hinnantYoe doe = yoe := by
  have hys0 : 0 ≤ yearStart yoe := by unfold yearStart; omega
  have hye1 : yearEnd yoe < 146097 := by
    unfold yearEnd yearStart
    by_cases h399 : yoe = 399
    · subst h399; decide
    · simp only [h399, ↓reduceIte]; omega
  have hle1 := hinnantYoe_mono hys0 hlo (by omega)
  have hle2 := hinnantYoe_mono (by omega) hhi hye1
  rw [hinnantYoe_yearStart yoe h0 h1] at hle1
  rw [hinnantYoe_yearEnd yoe h0 h1] at hle2
  omega

private theorem hinnantYoe_bounds {doe : Int} (h0 : 0 ≤ doe) (h1 : doe < 146097) :
    0 ≤ hinnantYoe doe ∧ hinnantYoe doe < 400 ∧
    yearStart (hinnantYoe doe) ≤ doe ∧ doe ≤ yearEnd (hinnantYoe doe) := by
  have hy0 : 0 ≤ hinnantYoe doe := by
    have h := hinnantYoe_mono (a := 0) (b := doe) (by omega) h0 h1
    have hs : yearStart 0 = 0 := by decide
    rw [← hs, hinnantYoe_yearStart 0 (by omega) (by omega)] at h
    exact h
  have hy1 : hinnantYoe doe < 400 := by
    have h := hinnantYoe_mono (a := doe) (b := 146096) h0 (by omega) (by omega)
    have he : yearEnd 399 = 146096 := by decide
    rw [← he, hinnantYoe_yearEnd 399 (by omega) (by omega)] at h
    omega
  have hlo : yearStart (hinnantYoe doe) ≤ doe := by
    by_cases hlt : doe < yearStart (hinnantYoe doe)
    · exfalso
      have hypos : 0 < hinnantYoe doe := by
        by_cases hz : hinnantYoe doe = 0
        · rw [hz] at hlt
          have : yearStart 0 = 0 := by decide
          omega
        · omega
      have hye : yearEnd (hinnantYoe doe - 1) = yearStart (hinnantYoe doe) - 1 := by
        unfold yearEnd
        have hne : hinnantYoe doe - 1 ≠ 399 := by omega
        simp only [hne, ↓reduceIte]
        have : hinnantYoe doe - 1 + 1 = hinnantYoe doe := by omega
        rw [this]
      have hye_lt : yearEnd (hinnantYoe doe - 1) < 146097 := by
        rw [hye]; unfold yearStart; omega
      have hle := hinnantYoe_mono h0 (by omega : doe ≤ yearEnd (hinnantYoe doe - 1)) hye_lt
      rw [hinnantYoe_yearEnd (hinnantYoe doe - 1) (by omega) (by omega)] at hle
      omega
    · omega
  have hhi : doe ≤ yearEnd (hinnantYoe doe) := by
    by_cases hgt : yearEnd (hinnantYoe doe) < doe
    · exfalso
      have hy399 : hinnantYoe doe < 399 := by
        by_cases hz : hinnantYoe doe = 399
        · rw [hz] at hgt
          have : yearEnd 399 = 146096 := by decide
          omega
        · omega
      have hye : yearEnd (hinnantYoe doe) = yearStart (hinnantYoe doe + 1) - 1 := by
        unfold yearEnd
        have hne : hinnantYoe doe ≠ 399 := by omega
        simp only [hne, ↓reduceIte]
      have hle := hinnantYoe_mono (a := yearStart (hinnantYoe doe + 1)) (b := doe)
        (by unfold yearStart; omega) (by omega) h1
      rw [hinnantYoe_yearStart (hinnantYoe doe + 1) (by omega) (by omega)] at hle
      omega
    · omega
  exact ⟨hy0, hy1, hlo, hhi⟩

/-- `dateToEpochDays` maps a valid date into `[0, 146096]` within its 400-year era,
and `epochDaysToDate` recovers the exact `CypherDate`. -/
theorem epochDaysToDate_dateToEpochDays (d : CypherDate) (h : validDate d = true) :
    epochDaysToDate (dateToEpochDays d) = d := by
  rw [validDate_iff] at h
  rcases h with ⟨hm1, hm2, hd1, hd2⟩
  unfold epochDaysToDate dateToEpochDays
  dsimp only
  simp only [ediv_eq_div]
  let y : Int := if d.month ≤ 2 then d.year - 1 else d.year
  let era : Int := y / 400
  let yoe : Int := y - era * 400
  have hyoe0 : 0 ≤ yoe := by omega
  have hyoe1 : yoe < 400 := by omega
  let mp0 : Int := (d.month : Int) + if (d.month : Int) > 2 then -3 else 9
  let doy : Int := (153 * mp0 + 2) / 5 + (d.day : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  have hdoy_bounds : 0 ≤ doy ∧ doy ≤ yearEnd yoe - yearStart yoe := by
    have hyl := yearLen_eq era yoe hyoe0 hyoe1
    have hyear_eq : d.month ≤ 2 → era * 400 + yoe + 1 = d.year := by
      intro hle
      have : y = d.year - 1 := if_pos hle
      omega
    have hm_cases : d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨ d.month = 5 ∨ d.month = 6 ∨
                    d.month = 7 ∨ d.month = 8 ∨ d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by
      omega
    rcases hm_cases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · have hdmax : d.day ≤ 31 := by rw [hm] at hd2; exact hd2
      have : doy = 306 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hyeq : era * 400 + yoe + 1 = d.year := hyear_eq (by omega)
      rw [hyeq] at hyl
      rw [hm] at hd2
      unfold daysInMonth at hd2
      have : doy = 337 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear d.year <;> simp [hlp] at hyl hd2 <;> omega
    · have hdmax : d.day ≤ 31 := by rw [hm] at hd2; exact hd2
      have : doy = (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 30 := by rw [hm] at hd2; exact hd2
      have : doy = 31 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 31 := by rw [hm] at hd2; exact hd2
      have : doy = 61 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 30 := by rw [hm] at hd2; exact hd2
      have : doy = 92 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 31 := by rw [hm] at hd2; exact hd2
      have : doy = 122 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 31 := by rw [hm] at hd2; exact hd2
      have : doy = 153 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 30 := by rw [hm] at hd2; exact hd2
      have : doy = 184 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 31 := by rw [hm] at hd2; exact hd2
      have : doy = 214 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 30 := by rw [hm] at hd2; exact hd2
      have : doy = 245 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
    · have hdmax : d.day ≤ 31 := by rw [hm] at hd2; exact hd2
      have : doy = 275 + (d.day : Int) - 1 := by simp only [doy, mp0, hm]; omega
      cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
  have hdoe_eq : doe = yearStart yoe + doy := by unfold yearStart; omega
  have hdoe_lo : yearStart yoe ≤ doe := by omega
  have hdoe_hi : doe ≤ yearEnd yoe := by omega
  have hdoe0 : 0 ≤ doe := by unfold yearStart at hdoe_lo; omega
  have hdoe1 : doe < 146097 := by
    have hye1 : yearEnd yoe < 146097 := by
      unfold yearEnd yearStart
      by_cases h399 : yoe = 399
      · rw [h399]; decide
      · simp only [h399, ↓reduceIte]; omega
    omega
  have hz' : era * 146097 + doe - 719468 + 719468 = era * 146097 + doe := by omega
  have hera_rec : (era * 146097 + doe) / 146097 = era := by omega
  have hdoe_rec : era * 146097 + doe - era * 146097 = doe := by omega
  have hyoe_rec : (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 = yoe :=
    hinnantYoe_of_in_year hyoe0 hyoe1 hdoe_lo hdoe_hi
  have hdoy_rec : doe - (365 * yoe + yoe / 4 - yoe / 100) = doy := by omega
  have hmp_rec : (5 * doy + 2) / 153 = mp0 := by
    have hm_cases : d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨ d.month = 5 ∨ d.month = 6 ∨
                    d.month = 7 ∨ d.month = 8 ∨ d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by
      omega
    rcases hm_cases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    all_goals (
      rw [hm] at hd2
      unfold daysInMonth at hd2
      simp only [doy, mp0, hm]
      simp at hd2 ⊢
      try (cases hlp : isLeapYear d.year <;> simp [hlp] at hd2)
      all_goals omega)
  have hd_rec : doy - (153 * mp0 + 2) / 5 + 1 = (d.day : Int) := by omega
  have hm_rec : mp0 + (if mp0 < 10 then 3 else -9) = (d.month : Int) := by
    by_cases hle : d.month ≤ 2
    · have h1 : ¬((d.month : Int) > 2) := by omega
      have h2 : ¬((d.month : Int) + 9 < 10) := by omega
      simp only [mp0, h1, h2, ↓reduceIte]; omega
    · have h1 : (d.month : Int) > 2 := by omega
      have h2 : (d.month : Int) + -3 < 10 := by omega
      simp only [mp0, h1, h2, ↓reduceIte]; omega
  have hy_rec : (if (d.month : Int) ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) = d.year := by
    by_cases hle : d.month ≤ 2
    · have hle' : (d.month : Int) ≤ 2 := by omega
      simp only [hle', ↓reduceIte]
      have : y = d.year - 1 := if_pos hle
      omega
    · have hgt' : ¬((d.month : Int) ≤ 2) := by omega
      simp only [hgt', ↓reduceIte]
      have : y = d.year := if_neg hle
      omega
  change CypherDate.mk
    (let z' := era * 146097 + doe - 719468 + 719468
     let era' := z' / 146097
     let doe' := z' - era' * 146097
     let yoe' := (doe' - doe' / 1460 + doe' / 36524 - doe' / 146096) / 365
     let doy' := doe' - (365 * yoe' + yoe' / 4 - yoe' / 100)
     let mp' := (5 * doy' + 2) / 153
     let m' := mp' + if mp' < 10 then 3 else -9
     if m' ≤ 2 then yoe' + era' * 400 + 1 else yoe' + era' * 400)
    (let z' := era * 146097 + doe - 719468 + 719468
     let era' := z' / 146097
     let doe' := z' - era' * 146097
     let yoe' := (doe' - doe' / 1460 + doe' / 36524 - doe' / 146096) / 365
     let doy' := doe' - (365 * yoe' + yoe' / 4 - yoe' / 100)
     let mp' := (5 * doy' + 2) / 153
     (mp' + if mp' < 10 then 3 else -9).toNat)
    (let z' := era * 146097 + doe - 719468 + 719468
     let era' := z' / 146097
     let doe' := z' - era' * 146097
     let yoe' := (doe' - doe' / 1460 + doe' / 36524 - doe' / 146096) / 365
     let doy' := doe' - (365 * yoe' + yoe' / 4 - yoe' / 100)
     let mp' := (5 * doy' + 2) / 153
     (doy' - (153 * mp' + 2) / 5 + 1).toNat) = d
  dsimp only
  rw [hz', hera_rec, hdoe_rec, hyoe_rec, hdoy_rec, hmp_rec, hd_rec, hm_rec, hy_rec]
  cases d
  simp

/-- Every integer day count decodes to a valid proleptic Gregorian date. -/
theorem validDate_epochDaysToDate (z : Int) :
    validDate (epochDaysToDate z) = true := by
  rw [validDate_iff]
  unfold epochDaysToDate
  dsimp only
  simp only [ediv_eq_div]
  let z' : Int := z + 719468
  let era : Int := z' / 146097
  let doe : Int := z' - era * 146097
  have hdoe0 : 0 ≤ doe := by omega
  have hdoe1 : doe < 146097 := by omega
  have hb := hinnantYoe_bounds hdoe0 hdoe1
  let yoe : Int := hinnantYoe doe
  rcases hb with ⟨hyoe0, hyoe1, hlo, hhi⟩
  let doy : Int := doe - (365 * yoe + yoe / 4 - yoe / 100)
  have hyl : yearEnd yoe - (365 * yoe + yoe / 4 - yoe / 100) + 1 =
      if isLeapYear (era * 400 + yoe + 1) then 366 else 365 := yearLen_eq era yoe hyoe0 hyoe1
  have hlo' : 365 * yoe + yoe / 4 - yoe / 100 ≤ doe := hlo
  have hhi' : doe ≤ yearEnd yoe := hhi
  have hdoy0 : 0 ≤ doy := by omega
  have hdoy_hi : doy < if isLeapYear (era * 400 + yoe + 1) then 366 else 365 := by omega
  let mp : Int := (5 * doy + 2) / 153
  have hmp_bounds : 0 ≤ mp ∧ mp ≤ 11 := by
    cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hdoy_hi <;> omega
  let day : Int := doy - (153 * mp + 2) / 5 + 1
  let month : Int := mp + if mp < 10 then 3 else -9
  change 1 ≤ month.toNat ∧ month.toNat ≤ 12 ∧ 1 ≤ day.toNat ∧
    day.toNat ≤ daysInMonth (if month ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) month.toNat
  have hmp_cases : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨
                   mp = 6 ∨ mp = 7 ∨ mp = 8 ∨ mp = 9 ∨ mp = 10 ∨ mp = 11 := by omega
  rcases hmp_cases with hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp
  · have hmo : month = 3 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 31 := by
      have : 0 ≤ doy ∧ doy ≤ 30 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 4 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 30 := by
      have : 31 ≤ doy ∧ doy ≤ 60 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 5 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 31 := by
      have : 61 ≤ doy ∧ doy ≤ 91 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 6 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 30 := by
      have : 92 ≤ doy ∧ doy ≤ 121 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 7 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 31 := by
      have : 122 ≤ doy ∧ doy ≤ 152 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 8 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 31 := by
      have : 153 ≤ doy ∧ doy ≤ 183 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 9 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 30 := by
      have : 184 ≤ doy ∧ doy ≤ 213 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 10 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 31 := by
      have : 214 ≤ doy ∧ doy ≤ 244 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 11 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 30 := by
      have : 245 ≤ doy ∧ doy ≤ 274 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 12 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 31 := by
      have : 275 ≤ doy ∧ doy ≤ 305 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 1 := by simp only [month, hmp]; omega
    have hday_b : 1 ≤ day ∧ day ≤ 31 := by
      have : 306 ≤ doy ∧ doy ≤ 336 := by omega
      simp only [day, hmp]; omega
    rw [hmo]; unfold daysInMonth; simp; omega
  · have hmo : month = 2 := by simp only [month, hmp]; omega
    rw [hmo]
    have hyf : (if (2 : Int) ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) = era * 400 + yoe + 1 := by
      simp; omega
    rw [hyf]
    have h2nat : (2 : Int).toNat = 2 := rfl
    rw [h2nat]
    unfold daysInMonth
    cases hlp : isLeapYear (era * 400 + yoe + 1)
    · rw [hlp] at hdoy_hi; simp at hdoy_hi
      have hday_b : 1 ≤ day ∧ day ≤ 28 := by simp only [day, hmp]; omega
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hlp] at hdoy_hi; simp at hdoy_hi
      have hday_b : 1 ≤ day ∧ day ≤ 29 := by simp only [day, hmp]; omega
      simp only [↓reduceIte]; omega

/-- Encoding the decoded date of any epoch day `z` recovers `z` identically. -/
theorem dateToEpochDays_epochDaysToDate (z : Int) :
    dateToEpochDays (epochDaysToDate z) = z := by
  unfold dateToEpochDays epochDaysToDate
  dsimp only
  simp only [ediv_eq_div]
  let z' : Int := z + 719468
  let era : Int := z' / 146097
  let doe : Int := z' - era * 146097
  have hdoe0 : 0 ≤ doe := by omega
  have hdoe1 : doe < 146097 := by omega
  have hb := hinnantYoe_bounds hdoe0 hdoe1
  let yoe : Int := hinnantYoe doe
  rcases hb with ⟨hyoe0, hyoe1, hlo, hhi⟩
  let doy : Int := doe - (365 * yoe + yoe / 4 - yoe / 100)
  have hyl : yearEnd yoe - (365 * yoe + yoe / 4 - yoe / 100) + 1 =
      if isLeapYear (era * 400 + yoe + 1) then 366 else 365 := yearLen_eq era yoe hyoe0 hyoe1
  have hlo' : 365 * yoe + yoe / 4 - yoe / 100 ≤ doe := hlo
  have hhi' : doe ≤ yearEnd yoe := hhi
  have hdoy0 : 0 ≤ doy := by omega
  have hdoy_hi : doy < 366 := by
    cases hlp : isLeapYear (era * 400 + yoe + 1) <;> simp [hlp] at hyl <;> omega
  let mp : Int := (5 * doy + 2) / 153
  have hmp_bounds : 0 ≤ mp ∧ mp ≤ 11 := by omega
  let day : Int := doy - (153 * mp + 2) / 5 + 1
  have hday_pos : 1 ≤ day := by
    have hmp_cases : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨
                     mp = 6 ∨ mp = 7 ∨ mp = 8 ∨ mp = 9 ∨ mp = 10 ∨ mp = 11 := by omega
    rcases hmp_cases with hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp | hmp
    all_goals (simp only [day, hmp]; omega)
  let month : Int := mp + if mp < 10 then 3 else -9
  have hmo_bounds : 1 ≤ month ∧ month ≤ 12 := by
    by_cases h10 : mp < 10 <;> simp only [month, h10, ↓reduceIte] <;> omega
  have hmo_toNat : (month.toNat : Int) = month := by omega
  have hday_toNat : (day.toNat : Int) = day := by omega
  have hy_rec : (if month.toNat ≤ 2 then
      (if month ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) - 1
    else
      (if month ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400)) = yoe + era * 400 := by
    by_cases hle : month ≤ 2
    · have hle' : month.toNat ≤ 2 := by omega
      simp [hle, hle']
    · have hgt' : ¬(month.toNat ≤ 2) := by omega
      simp [hle, hgt']
  have hera_rec : (yoe + era * 400) / 400 = era := by omega
  have hyoe_rec : yoe + era * 400 - era * 400 = yoe := by omega
  have hmp_rec : month + (if month > 2 then -3 else 9) = mp := by
    by_cases h10 : mp < 10
    · have hgt : mp + 3 > 2 := by omega
      simp only [month, h10, hgt, ↓reduceIte]; omega
    · have hle : ¬(mp + -9 > 2) := by omega
      simp only [month, h10, hle, ↓reduceIte]; omega
  have hdoy_rec : (153 * mp + 2) / 5 + day - 1 = doy := by omega
  change (let y0 := if month.toNat ≤ 2 then
            (if month ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) - 1
          else (if month ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400)
          let e0 := y0 / 400
          let yoe0 := y0 - e0 * 400
          let m0 : Int := month.toNat
          let doy0 := (153 * (m0 + if m0 > 2 then -3 else 9) + 2) / 5 + (day.toNat : Int) - 1
          let doe0 := yoe0 * 365 + yoe0 / 4 - yoe0 / 100 + doy0
          e0 * 146097 + doe0 - 719468) = z
  dsimp only
  rw [hy_rec, hmo_toNat, hday_toNat, hera_rec, hyoe_rec, hmp_rec, hdoy_rec]
  omega

/-- `dateToEpochDays` is injective on valid dates. -/
theorem dateToEpochDays_inj {d₁ d₂ : CypherDate}
    (h₁ : validDate d₁ = true) (h₂ : validDate d₂ = true)
    (heq : dateToEpochDays d₁ = dateToEpochDays d₂) : d₁ = d₂ := by
  have := congrArg epochDaysToDate heq
  rwa [epochDaysToDate_dateToEpochDays d₁ h₁, epochDaysToDate_dateToEpochDays d₂ h₂] at this

/-- `epochDaysToDate` is injective on `Int`. -/
theorem epochDaysToDate_inj {n₁ n₂ : Int}
    (heq : epochDaysToDate n₁ = epochDaysToDate n₂) : n₁ = n₂ := by
  have := congrArg dateToEpochDays heq
  rwa [dateToEpochDays_epochDaysToDate n₁, dateToEpochDays_epochDaysToDate n₂] at this

theorem dateToEpochDays_epoch : dateToEpochDays ⟨1970, 1, 1⟩ = 0 := by decide

theorem epochDaysToDate_zero : epochDaysToDate 0 = ⟨1970, 1, 1⟩ := by decide

/-- Shifting any date by 400 years adds exactly `146097` days (one Gregorian era). -/
theorem dateToEpochDays_add_400_years (d : CypherDate) :
    dateToEpochDays ⟨d.year + 400, d.month, d.day⟩ = dateToEpochDays d + 146097 := by
  unfold dateToEpochDays
  dsimp only
  simp only [ediv_eq_div]
  have hy : (if d.month ≤ 2 then d.year + 400 - 1 else d.year + 400) =
            (if d.month ≤ 2 then d.year - 1 else d.year) + 400 := by
    by_cases h : d.month ≤ 2 <;> simp [h] <;> omega
  rw [hy]
  generalize hy_def : (if d.month ≤ 2 then d.year - 1 else d.year) = y
  have hed : (y + 400) / 400 = y / 400 + 1 := by omega
  rw [hed]
  have hyoe : y + 400 - (y / 400 + 1) * 400 = y - y / 400 * 400 := by omega
  rw [hyoe]
  omega

/-- Consecutive Jan 1 dates are separated by exactly `daysInYear y` days. -/
theorem dateToEpochDays_next_year (y : Int) :
    dateToEpochDays ⟨y + 1, 1, 1⟩ - dateToEpochDays ⟨y, 1, 1⟩ = (daysInYear y : Int) := by
  unfold dateToEpochDays daysInYear
  dsimp only
  simp only [ediv_eq_div, show (1 : Nat) ≤ 2 by omega, ↓reduceIte]
  have hy1 : y + 1 - 1 = y := by omega
  rw [hy1]
  generalize hera0_def : (y - 1) / 400 = era0
  generalize hyoe0_def : (y - 1) - era0 * 400 = yoe0
  have hyoe0_lo : 0 ≤ yoe0 := by omega
  have hyoe0_hi : yoe0 < 400 := by omega
  have hyl := yearLen_eq era0 yoe0 hyoe0_lo hyoe0_hi
  have hy_eq : era0 * 400 + yoe0 + 1 = y := by omega
  rw [hy_eq] at hyl
  by_cases h399 : yoe0 = 399
  · have hy_mod : y = (era0 + 1) * 400 := by omega
    have hed1 : y / 400 = era0 + 1 := by omega
    rw [hed1]
    have hleap : isLeapYear y = true := by
      rw [isLeapYear_iff]; right; omega
    rw [hleap]
    simp only [↓reduceIte]
    omega
  · have hed1 : y / 400 = era0 := by omega
    rw [hed1]
    have hyoe1 : y - era0 * 400 = yoe0 + 1 := by omega
    rw [hyoe1]
    unfold yearEnd yearStart at hyl
    simp only [h399, ↓reduceIte] at hyl
    cases hlp : isLeapYear y <;> simp [hlp] at hyl ⊢ <;> omega

/-- Distance between the first of month `m` and the first of month `m + 1` (or next Jan 1)
equals `daysInMonth y m`. -/
theorem dateToEpochDays_month_len (y : Int) {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    (if m = 12 then dateToEpochDays ⟨y + 1, 1, 1⟩ else dateToEpochDays ⟨y, m + 1, 1⟩) -
      dateToEpochDays ⟨y, m, 1⟩ = (daysInMonth y m : Int) := by
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
                  m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold dateToEpochDays daysInMonth; simp; omega
  · have hny := dateToEpochDays_next_year y
    have hmar_to_next_jan : dateToEpochDays ⟨y + 1, 1, 1⟩ - dateToEpochDays ⟨y, 3, 1⟩ = 306 := by
      unfold dateToEpochDays; simp; omega
    have hjan_to_feb : dateToEpochDays ⟨y, 2, 1⟩ - dateToEpochDays ⟨y, 1, 1⟩ = 31 := by
      unfold dateToEpochDays; simp; omega
    unfold daysInYear at hny
    unfold daysInMonth
    simp only [show ¬((2 : Nat) = 12) by omega, ↓reduceIte]
    cases hlp : isLeapYear y <;> simp [hlp] at hny ⊢ <;> omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega
  · unfold dateToEpochDays daysInMonth; simp; omega

/-- Adding days within the same month adds directly to `dateToEpochDays`. -/
theorem dateToEpochDays_day_offset (y : Int) (m d : Nat) :
    dateToEpochDays ⟨y, m, d⟩ = dateToEpochDays ⟨y, m, 1⟩ + ((d : Int) - 1) := by
  unfold dateToEpochDays
  dsimp only
  omega

/-- Distance between the first of quarter `q` and the first of the next quarter
equals `daysInQuarter y q`. -/
theorem dateToEpochDays_quarter_len (y : Int) {q : Nat} (hq1 : 1 ≤ q) (hq2 : q ≤ 4) :
    (if q = 4 then dateToEpochDays ⟨y + 1, 1, 1⟩ else dateToEpochDays ⟨y, q * 3 + 1, 1⟩) -
      dateToEpochDays ⟨y, (q - 1) * 3 + 1, 1⟩ = (daysInQuarter y q : Int) := by
  have hq : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hq with rfl | rfl | rfl | rfl
  · have h1 := dateToEpochDays_month_len y (m := 1) (by omega) (by omega)
    have h2 := dateToEpochDays_month_len y (m := 2) (by omega) (by omega)
    have h3 := dateToEpochDays_month_len y (m := 3) (by omega) (by omega)
    simp only [show ¬((1 : Nat) = 12) by omega, show ¬((2 : Nat) = 12) by omega,
               show ¬((3 : Nat) = 12) by omega, ↓reduceIte] at h1 h2 h3
    change dateToEpochDays ⟨y, 2, 1⟩ - dateToEpochDays ⟨y, 1, 1⟩ = (daysInMonth y 1 : Int) at h1
    change dateToEpochDays ⟨y, 3, 1⟩ - dateToEpochDays ⟨y, 2, 1⟩ = (daysInMonth y 2 : Int) at h2
    change dateToEpochDays ⟨y, 4, 1⟩ - dateToEpochDays ⟨y, 3, 1⟩ = (daysInMonth y 3 : Int) at h3
    unfold daysInQuarter
    simp only [show ¬((1 : Nat) = 4) by omega, ↓reduceIte]
    change dateToEpochDays ⟨y, 4, 1⟩ - dateToEpochDays ⟨y, 1, 1⟩ = _
    omega
  · unfold dateToEpochDays daysInQuarter; simp; omega
  · unfold dateToEpochDays daysInQuarter; simp; omega
  · unfold dateToEpochDays daysInQuarter; simp; omega

/-! ## 4. Strict Monotonicity of `dateToEpochDays` & Date Ordering -/

/-- Strict lexicographic `(year, month, day)` order on `CypherDate`. -/
def dateLt (a b : CypherDate) : Prop :=
  a.year < b.year ∨
    (a.year = b.year ∧ (a.month < b.month ∨ (a.month = b.month ∧ a.day < b.day)))

/-- Reflexive lexicographic `(year, month, day)` order on `CypherDate`. -/
def dateLe (a b : CypherDate) : Prop :=
  dateLt a b ∨ a = b

private theorem dateToEpochDays_year_mono {y₁ y₂ : Int} (h : y₁ < y₂) :
    dateToEpochDays ⟨y₁, 1, 1⟩ + (daysInYear y₁ : Int) ≤ dateToEpochDays ⟨y₂, 1, 1⟩ := by
  have hstep : ∀ k : Nat, dateToEpochDays ⟨y₁ + 1, 1, 1⟩ ≤ dateToEpochDays ⟨y₁ + 1 + k, 1, 1⟩ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hnext := dateToEpochDays_next_year (y₁ + 1 + k)
      have hpos : 0 < (daysInYear (y₁ + 1 + k) : Int) := by
        rcases daysInYear_eq (y₁ + 1 + k) with h365 | h366 <;> omega
      have heq : y₁ + 1 + ↑(k + 1) = y₁ + 1 + ↑k + 1 := by omega
      rw [heq]
      omega
  have hk := hstep (y₂ - (y₁ + 1)).toNat
  have heq : y₁ + 1 + ↑(y₂ - (y₁ + 1)).toNat = y₂ := by omega
  rw [heq] at hk
  have h1 := dateToEpochDays_next_year y₁
  omega

private theorem dateToEpochDays_in_year_bounds {d : CypherDate} (h : validDate d = true) :
    dateToEpochDays ⟨d.year, 1, 1⟩ ≤ dateToEpochDays d ∧
    dateToEpochDays d < dateToEpochDays ⟨d.year + 1, 1, 1⟩ := by
  rw [validDate_iff] at h
  rcases h with ⟨hm1, hm2, hd1, hd2⟩
  rw [dateToEpochDays_day_offset d.year d.month d.day]
  have hml := dateToEpochDays_month_len d.year hm1 hm2
  have hmon : ∀ m : Nat, 1 ≤ m → m ≤ 12 →
      dateToEpochDays ⟨d.year, 1, 1⟩ ≤ dateToEpochDays ⟨d.year, m, 1⟩ ∧
      (if m = 12 then dateToEpochDays ⟨d.year + 1, 1, 1⟩ else dateToEpochDays ⟨d.year, m + 1, 1⟩) ≤
        dateToEpochDays ⟨d.year + 1, 1, 1⟩ := by
    intro m hm1' hm2'
    have h1 := dateToEpochDays_month_len d.year (m := 1) (by omega) (by omega)
    have h2 := dateToEpochDays_month_len d.year (m := 2) (by omega) (by omega)
    have h3 := dateToEpochDays_month_len d.year (m := 3) (by omega) (by omega)
    have h4 := dateToEpochDays_month_len d.year (m := 4) (by omega) (by omega)
    have h5 := dateToEpochDays_month_len d.year (m := 5) (by omega) (by omega)
    have h6 := dateToEpochDays_month_len d.year (m := 6) (by omega) (by omega)
    have h7 := dateToEpochDays_month_len d.year (m := 7) (by omega) (by omega)
    have h8 := dateToEpochDays_month_len d.year (m := 8) (by omega) (by omega)
    have h9 := dateToEpochDays_month_len d.year (m := 9) (by omega) (by omega)
    have h10 := dateToEpochDays_month_len d.year (m := 10) (by omega) (by omega)
    have h11 := dateToEpochDays_month_len d.year (m := 11) (by omega) (by omega)
    have h12 := dateToEpochDays_month_len d.year (m := 12) (by omega) (by omega)
    simp only [show ¬((1:Nat)=12) by omega, show ¬((2:Nat)=12) by omega, show ¬((3:Nat)=12) by omega,
      show ¬((4:Nat)=12) by omega, show ¬((5:Nat)=12) by omega, show ¬((6:Nat)=12) by omega,
      show ¬((7:Nat)=12) by omega, show ¬((8:Nat)=12) by omega, show ¬((9:Nat)=12) by omega,
      show ¬((10:Nat)=12) by omega, show ¬((11:Nat)=12) by omega, ↓reduceIte] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    have hb2 := daysInMonth_bounds d.year (m := 2) (by omega) (by omega)
    have hm_c : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
                m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hm_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (unfold daysInMonth at h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; simp at *; omega)
  have hmb := hmon d.month hm1 hm2
  omega

private theorem dateToEpochDays_month_mono (y : Int) {m₁ m₂ : Nat}
    (h1 : 1 ≤ m₁) (hlt : m₁ < m₂) (h2 : m₂ ≤ 12) :
    dateToEpochDays ⟨y, m₁, 1⟩ + (daysInMonth y m₁ : Int) ≤ dateToEpochDays ⟨y, m₂, 1⟩ := by
  have hm1 : dateToEpochDays ⟨y, m₁ + 1, 1⟩ - dateToEpochDays ⟨y, m₁, 1⟩ = (daysInMonth y m₁ : Int) := by
    have h := dateToEpochDays_month_len y h1 (by omega : m₁ ≤ 12)
    have hne : m₁ ≠ 12 := by omega
    simp only [hne, ↓reduceIte] at h
    exact h
  have hstep : ∀ k : Nat, m₁ + 1 + k ≤ 12 →
      dateToEpochDays ⟨y, m₁ + 1, 1⟩ ≤ dateToEpochDays ⟨y, m₁ + 1 + k, 1⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlen := dateToEpochDays_month_len y (m := m₁ + 1 + k) (by omega) (by omega)
      have hne : m₁ + 1 + k ≠ 12 := by omega
      simp only [hne, ↓reduceIte] at hlen
      have heq : m₁ + 1 + (k + 1) = m₁ + 1 + k + 1 := by omega
      rw [heq]
      omega
  have hk := hstep (m₂ - (m₁ + 1)) (by omega)
  have heq : m₁ + 1 + (m₂ - (m₁ + 1)) = m₂ := by omega
  rw [heq] at hk
  omega

private theorem dateToEpochDays_lt_of_dateLt {d₁ d₂ : CypherDate}
    (h₁ : validDate d₁ = true) (h₂ : validDate d₂ = true) (hlt : dateLt d₁ d₂) :
    dateToEpochDays d₁ < dateToEpochDays d₂ := by
  have hv1 := (validDate_iff d₁).mp h₁
  have hv2 := (validDate_iff d₂).mp h₂
  rcases hlt with hy | ⟨hy, hm | ⟨hm, hd⟩⟩
  · have hb1 := dateToEpochDays_in_year_bounds h₁
    have hb2 := dateToEpochDays_in_year_bounds h₂
    have hym := dateToEpochDays_year_mono hy
    have hny := dateToEpochDays_next_year d₁.year
    omega
  · rw [dateToEpochDays_day_offset d₁.year d₁.month d₁.day,
        dateToEpochDays_day_offset d₂.year d₂.month d₂.day, ← hy]
    have hmm := dateToEpochDays_month_mono d₁.year hv1.1 hm hv2.2.1
    omega
  · rw [dateToEpochDays_day_offset d₁.year d₁.month d₁.day,
        dateToEpochDays_day_offset d₂.year d₂.month d₂.day, ← hy, ← hm]
    omega

/-- **Strict monotonicity of `dateToEpochDays`**: for any two valid proleptic
Gregorian dates, lexicographic `(year, month, day)` order is equivalent to
integer `<` on epoch day counts. -/
theorem dateLt_iff_epochDays_lt {d₁ d₂ : CypherDate}
    (h₁ : validDate d₁ = true) (h₂ : validDate d₂ = true) :
    dateLt d₁ d₂ ↔ dateToEpochDays d₁ < dateToEpochDays d₂ := by
  constructor
  · exact dateToEpochDays_lt_of_dateLt h₁ h₂
  · intro hlt
    by_cases h12 : dateLt d₁ d₂
    · exact h12
    · by_cases heq : d₁ = d₂
      · subst heq; omega
      · have h21 : dateLt d₂ d₁ := by
          unfold dateLt at h12 ⊢
          cases d₁ with | mk y₁ m₁ day₁ =>
          cases d₂ with | mk y₂ m₂ day₂ =>
          simp only [CypherDate.mk.injEq] at heq
          dsimp only at h12 ⊢
          omega
        have := dateToEpochDays_lt_of_dateLt h₂ h₁ h21
        omega

theorem dateLe_iff_epochDays_le {d₁ d₂ : CypherDate}
    (h₁ : validDate d₁ = true) (h₂ : validDate d₂ = true) :
    dateLe d₁ d₂ ↔ dateToEpochDays d₁ ≤ dateToEpochDays d₂ := by
  unfold dateLe
  rw [dateLt_iff_epochDays_lt h₁ h₂]
  constructor
  · rintro (hlt | rfl) <;> omega
  · intro hle
    by_cases hlt : dateToEpochDays d₁ < dateToEpochDays d₂
    · exact Or.inl hlt
    · right
      exact dateToEpochDays_inj h₁ h₂ (by omega)

theorem cmpDate_eq_lt_iff (d₁ d₂ : CypherDate) :
    cmpDate d₁ d₂ = .lt ↔ dateLt d₁ d₂ := by
  unfold cmpDate dateLt
  change ((compareOfLessAndEq d₁.year d₂.year).then
    ((compareOfLessAndEq d₁.month d₂.month).then (compareOfLessAndEq d₁.day d₂.day))) = .lt ↔ _
  unfold compareOfLessAndEq
  by_cases hy1 : d₁.year < d₂.year
  · simp [hy1]
  · by_cases hy2 : d₁.year = d₂.year
    · simp only [hy1, hy2, ↓reduceIte, Ordering.then_eq_lt]
      by_cases hm1 : d₁.month < d₂.month
      · simp [hm1]
      · by_cases hm2 : d₁.month = d₂.month
        · simp only [hm1, hm2, ↓reduceIte, Ordering.then_eq_lt]
          by_cases hd1 : d₁.day < d₂.day
          · simp [hd1]
          · by_cases hd2 : d₁.day = d₂.day <;> simp [hd1, hd2]
        · simp [hm1, hm2]
    · simp [hy1, hy2]

/-- `Temporal.cmpDate` agrees identically with `compare` on `dateToEpochDays` for valid dates. -/
theorem cmpDate_eq_compare_epochDays {d₁ d₂ : CypherDate}
    (h₁ : validDate d₁ = true) (h₂ : validDate d₂ = true) :
    cmpDate d₁ d₂ = compare (dateToEpochDays d₁) (dateToEpochDays d₂) := by
  have hlt1 : cmpDate d₁ d₂ = .lt ↔ dateToEpochDays d₁ < dateToEpochDays d₂ := by
    rw [cmpDate_eq_lt_iff, dateLt_iff_epochDays_lt h₁ h₂]
  have heq_iff : cmpDate d₁ d₂ = .eq ↔ d₁ = d₂ := by
    unfold cmpDate
    change ((compareOfLessAndEq d₁.year d₂.year).then
      ((compareOfLessAndEq d₁.month d₂.month).then (compareOfLessAndEq d₁.day d₂.day))) = .eq ↔ _
    unfold compareOfLessAndEq
    cases d₁ with | mk y₁ m₁ day₁ =>
    cases d₂ with | mk y₂ m₂ day₂ =>
    simp only [CypherDate.mk.injEq]
    dsimp only
    by_cases hy1 : y₁ < y₂
    · simp [hy1]; omega
    · by_cases hy2 : y₁ = y₂
      · simp only [hy1, hy2, ↓reduceIte, Ordering.then_eq_eq, true_and]
        by_cases hm1 : m₁ < m₂
        · simp [hm1]; omega
        · by_cases hm2 : m₁ = m₂
          · simp only [hm1, hm2, ↓reduceIte, Ordering.then_eq_eq, true_and]
            by_cases hd1 : day₁ < day₂
            · simp [hd1]; omega
            · by_cases hd2 : day₁ = day₂ <;> simp [hd1, hd2]
          · simp [hm1, hm2]
      · simp [hy1, hy2]
  change cmpDate d₁ d₂ = compareOfLessAndEq (dateToEpochDays d₁) (dateToEpochDays d₂)
  unfold compareOfLessAndEq
  by_cases hlt : dateToEpochDays d₁ < dateToEpochDays d₂
  · simp [hlt, hlt1.mpr hlt]
  · by_cases heq : dateToEpochDays d₁ = dateToEpochDays d₂
    · simp only [hlt, heq, ↓reduceIte, Int.lt_irrefl]
      exact heq_iff.mpr (dateToEpochDays_inj h₁ h₂ heq)
    · simp only [hlt, heq, ↓reduceIte]
      cases hc : cmpDate d₁ d₂
      · exfalso; exact hlt (hlt1.mp hc)
      · exfalso; have := heq_iff.mp hc; subst this; exact heq rfl
      · rfl

/-! ## 5. Calendar Projections: Day of Week, Quarter, Ordinal Day, ISO Week -/

theorem dayOfWeek_bounds (d : CypherDate) :
    1 ≤ dayOfWeek d ∧ dayOfWeek d ≤ 7 := by
  unfold dayOfWeek
  dsimp only
  have h0 : 0 ≤ ((dateToEpochDays d + 3) % 7 + 7) % 7 := by omega
  have h1 : ((dateToEpochDays d + 3) % 7 + 7) % 7 < 7 := by omega
  omega

theorem dayOfWeek_eq_emod (d : CypherDate) :
    dayOfWeek d = ((dateToEpochDays d + 3) % 7).toNat + 1 := by
  unfold dayOfWeek
  dsimp only
  have : ((dateToEpochDays d + 3) % 7 + 7) % 7 = (dateToEpochDays d + 3) % 7 := by omega
  rw [this]

theorem dayOfWeek_epochDaysToDate (z : Int) :
    dayOfWeek (epochDaysToDate z) = ((z + 3) % 7).toNat + 1 := by
  rw [dayOfWeek_eq_emod, dateToEpochDays_epochDaysToDate]

theorem quarter_bounds {d : CypherDate} (h : validDate d = true) :
    1 ≤ quarter d ∧ quarter d ≤ 4 := by
  rw [validDate_iff] at h
  unfold quarter
  omega

theorem ordinalDay_bounds {d : CypherDate} (h : validDate d = true) :
    1 ≤ ordinalDay d ∧ ordinalDay d ≤ daysInYear d.year := by
  have hb := dateToEpochDays_in_year_bounds h
  have hny := dateToEpochDays_next_year d.year
  unfold ordinalDay
  omega

theorem fromOrdinalDate_ordinalDay {d : CypherDate} (h : validDate d = true) :
    fromOrdinalDate d.year (ordinalDay d) = some d := by
  have hb := dateToEpochDays_in_year_bounds h
  have hob := ordinalDay_bounds h
  unfold fromOrdinalDate
  have hcond : (1 ≤ ordinalDay d && ordinalDay d ≤ daysInYear d.year) = true := by
    simp [Bool.and_eq_true]; omega
  rw [hcond]; simp only [↓reduceIte]
  unfold ordinalDay
  have heq : dateToEpochDays ⟨d.year, 1, 1⟩ +
      (((dateToEpochDays d - dateToEpochDays ⟨d.year, 1, 1⟩).toNat + 1 - 1 : Nat) : Int) =
      dateToEpochDays d := by omega
  rw [heq, epochDaysToDate_dateToEpochDays d h]

private theorem validDate_first_of_month (y : Int) {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    validDate ⟨y, m, 1⟩ = true := by
  rw [validDate_iff]
  dsimp only
  have := daysInMonth_bounds y h1 h2
  omega

theorem dayOfQuarter_bounds {d : CypherDate} (h : validDate d = true) :
    1 ≤ dayOfQuarter d ∧ dayOfQuarter d ≤ daysInQuarter d.year (quarter d) := by
  have hv := (validDate_iff d).mp h
  have hqb := quarter_bounds h
  unfold dayOfQuarter
  dsimp only
  let q := quarter d
  let qm := (q - 1) * 3 + 1
  have hq_range : qm ≤ d.month ∧ d.month ≤ qm + 2 := by
    show (quarter d - 1) * 3 + 1 ≤ d.month ∧ d.month ≤ (quarter d - 1) * 3 + 1 + 2
    unfold quarter; omega
  have hqm_bounds : 1 ≤ qm ∧ qm ≤ 12 := by
    show 1 ≤ (quarter d - 1) * 3 + 1 ∧ (quarter d - 1) * 3 + 1 ≤ 12; omega
  have hql := dateToEpochDays_quarter_len d.year hqb.1 hqb.2
  have hlo : dateToEpochDays ⟨d.year, qm, 1⟩ ≤ dateToEpochDays d := by
    have h1 := validDate_first_of_month d.year hqm_bounds.1 hqm_bounds.2
    rw [← dateLe_iff_epochDays_le h1 h]
    unfold dateLe dateLt
    dsimp only
    by_cases heqm : qm = d.month
    · by_cases heqd : 1 = d.day
      · right; cases d; simp at *; omega
      · left; right; exact ⟨rfl, Or.inr ⟨heqm, by omega⟩⟩
    · left; right; exact ⟨rfl, Or.inl (by omega)⟩
  have hhi : dateToEpochDays d <
      (if q = 4 then dateToEpochDays ⟨d.year + 1, 1, 1⟩ else dateToEpochDays ⟨d.year, q * 3 + 1, 1⟩) := by
    by_cases hq4 : q = 4
    · simp only [hq4, ↓reduceIte]
      exact (dateToEpochDays_in_year_bounds h).2
    · simp only [hq4, ↓reduceIte]
      have h2 := validDate_first_of_month d.year (m := q * 3 + 1) (by omega) (by omega)
      rw [← dateLt_iff_epochDays_lt h h2]
      unfold dateLt
      dsimp only
      right; exact ⟨rfl, Or.inl (by show d.month < quarter d * 3 + 1; unfold quarter; omega)⟩
  change (if q = 4 then dateToEpochDays ⟨d.year + 1, 1, 1⟩ else dateToEpochDays ⟨d.year, q * 3 + 1, 1⟩) -
      dateToEpochDays ⟨d.year, qm, 1⟩ = (daysInQuarter d.year q : Int) at hql
  change 1 ≤ (dateToEpochDays d - dateToEpochDays ⟨d.year, qm, 1⟩).toNat + 1 ∧
         (dateToEpochDays d - dateToEpochDays ⟨d.year, qm, 1⟩).toNat + 1 ≤ daysInQuarter d.year q
  by_cases hq4 : q = 4 <;> simp only [hq4, ↓reduceIte] at hql hhi ⊢ <;> omega

theorem fromQuarterDate_dayOfQuarter {d : CypherDate} (h : validDate d = true) :
    fromQuarterDate d.year (quarter d) (dayOfQuarter d) = some d := by
  have hqb := quarter_bounds h
  have hdoq := dayOfQuarter_bounds h
  unfold fromQuarterDate
  have hcond : (1 ≤ quarter d && quarter d ≤ 4 && 1 ≤ dayOfQuarter d &&
      dayOfQuarter d ≤ daysInQuarter d.year (quarter d)) = true := by
    simp [Bool.and_eq_true]; omega
  rw [hcond]; simp only [↓reduceIte]
  let qm := (quarter d - 1) * 3 + 1
  have hlo : dateToEpochDays ⟨d.year, qm, 1⟩ ≤ dateToEpochDays d := by
    have hv := (validDate_iff d).mp h
    have h1 := validDate_first_of_month d.year (m := qm) (by omega) (by omega)
    rw [← dateLe_iff_epochDays_le h1 h]
    unfold dateLe dateLt
    dsimp only
    have : qm ≤ d.month := by show (quarter d - 1) * 3 + 1 ≤ d.month; unfold quarter; omega
    by_cases heqm : qm = d.month
    · by_cases heqd : 1 = d.day
      · right; cases d; simp at *; omega
      · left; right; exact ⟨rfl, Or.inr ⟨heqm, by omega⟩⟩
    · left; right; exact ⟨rfl, Or.inl (by omega)⟩
  have heq : dateToEpochDays ⟨d.year, qm, 1⟩ + ((dayOfQuarter d - 1 : Nat) : Int) =
      dateToEpochDays d := by
    unfold dayOfQuarter; dsimp only
    change dateToEpochDays ⟨d.year, qm, 1⟩ + (((dateToEpochDays d - dateToEpochDays ⟨d.year, qm, 1⟩).toNat + 1 - 1 : Nat) : Int) =
      dateToEpochDays d
    omega
  change some (epochDaysToDate (dateToEpochDays ⟨d.year, qm, 1⟩ + ((dayOfQuarter d - 1 : Nat) : Int))) = some d
  rw [heq, epochDaysToDate_dateToEpochDays d h]

theorem isoWeek1Monday_bounds (y : Int) :
    dateToEpochDays ⟨y, 1, 1⟩ - 3 ≤ isoWeek1Monday y ∧
    isoWeek1Monday y ≤ dateToEpochDays ⟨y, 1, 1⟩ + 3 := by
  unfold isoWeek1Monday
  dsimp only
  have hdow := dayOfWeek_bounds ⟨y, 1, 4⟩
  have hjan4 : dateToEpochDays ⟨y, 1, 4⟩ = dateToEpochDays ⟨y, 1, 1⟩ + 3 := by
    rw [dateToEpochDays_day_offset]; omega
  omega

theorem isoWeek1Monday_mod_7 (y : Int) :
    (isoWeek1Monday y + 3) % 7 = 0 := by
  unfold isoWeek1Monday
  dsimp only
  rw [dayOfWeek_eq_emod]
  omega

theorem isoWeek1Monday_diff (y : Int) :
    isoWeek1Monday (y + 1) - isoWeek1Monday y = 364 ∨
    isoWeek1Monday (y + 1) - isoWeek1Monday y = 371 := by
  have hb0 := isoWeek1Monday_bounds y
  have hb1 := isoWeek1Monday_bounds (y + 1)
  have hny := dateToEpochDays_next_year y
  have hdy := daysInYear_eq y
  have hm0 := isoWeek1Monday_mod_7 y
  have hm1 := isoWeek1Monday_mod_7 (y + 1)
  omega

theorem isoWeeksInYear_eq (y : Int) :
    isoWeeksInYear y = 52 ∨ isoWeeksInYear y = 53 := by
  unfold isoWeeksInYear
  rcases isoWeek1Monday_diff y with h | h
  · rw [h]; left; decide
  · rw [h]; right; decide

theorem isoWeeksInYear_mul_7 (y : Int) :
    (isoWeeksInYear y : Int) * 7 = isoWeek1Monday (y + 1) - isoWeek1Monday y := by
  unfold isoWeeksInYear
  rcases isoWeek1Monday_diff y with h | h <;> rw [h] <;> decide

theorem isoWeekYearAndWeek_range {d : CypherDate} (h : validDate d = true) :
    isoWeek1Monday (weekYear d) ≤ dateToEpochDays d ∧
    dateToEpochDays d < isoWeek1Monday (weekYear d + 1) ∧
    week d = ((dateToEpochDays d - isoWeek1Monday (weekYear d)) / 7).toNat + 1 := by
  have hby := dateToEpochDays_in_year_bounds h
  have hbm := isoWeek1Monday_bounds (d.year - 1)
  have hb0 := isoWeek1Monday_bounds d.year
  have hb1 := isoWeek1Monday_bounds (d.year + 1)
  have hdiff0 := isoWeek1Monday_diff (d.year - 1)
  have hdiff1 := isoWeek1Monday_diff d.year
  have hdiff2 := isoWeek1Monday_diff (d.year + 1)
  have hpm : d.year - 1 + 1 = d.year := by omega
  rw [hpm] at hdiff0
  unfold weekYear week isoWeekYearAndWeek
  dsimp only
  by_cases hlt : dateToEpochDays d < isoWeek1Monday d.year
  · rw [if_pos hlt]
    simp only [Prod.fst, Prod.snd]
    rw [hpm]
    exact ⟨by omega, hlt, trivial⟩
  · rw [if_neg hlt]
    by_cases hge : dateToEpochDays d ≥ isoWeek1Monday (d.year + 1)
    · rw [if_pos hge]
      simp only [Prod.fst, Prod.snd]
      refine ⟨hge, by omega, ?_⟩
      have : dateToEpochDays d - isoWeek1Monday (d.year + 1) < 7 := by omega
      omega
    · rw [if_neg hge]
      simp only [Prod.fst, Prod.snd]
      exact ⟨by omega, by omega, trivial⟩

theorem isoWeekYearAndWeek_bounds {d : CypherDate} (h : validDate d = true) :
    1 ≤ week d ∧ week d ≤ isoWeeksInYear (weekYear d) := by
  have hr := isoWeekYearAndWeek_range h
  have hm := isoWeeksInYear_mul_7 (weekYear d)
  omega

/-- Fundamental ISO week-date decomposition identity. -/
theorem isoWeek_epochDays_eq {d : CypherDate} (h : validDate d = true) :
    isoWeek1Monday (weekYear d) + ((week d - 1 : Nat) : Int) * 7 + ((dayOfWeek d - 1 : Nat) : Int) =
    dateToEpochDays d := by
  have hr := isoWeekYearAndWeek_range h
  have hmod := isoWeek1Monday_mod_7 (weekYear d)
  rw [dayOfWeek_eq_emod]
  omega

theorem fromIsoWeekDate_roundtrip {d : CypherDate} (h : validDate d = true) :
    fromIsoWeekDate (weekYear d) (week d) (dayOfWeek d) = some d := by
  have hwb := isoWeekYearAndWeek_bounds h
  have hdow := dayOfWeek_bounds d
  unfold fromIsoWeekDate
  have hcond : (1 ≤ week d && week d ≤ isoWeeksInYear (weekYear d) &&
      1 ≤ dayOfWeek d && dayOfWeek d ≤ 7) = true := by
    simp [Bool.and_eq_true]; omega
  rw [hcond]; simp only [↓reduceIte]
  rw [isoWeek_epochDays_eq h, epochDaysToDate_dateToEpochDays d h]

/-- Every date produced by `fromIsoWeekDate wy w dow` is valid and has exact ISO
week-year `wy`, week `w`, and day-of-week `dow`. -/
theorem fromIsoWeekDate_props {wy : Int} {w dow : Nat} {d : CypherDate}
    (h : fromIsoWeekDate wy w dow = some d) :
    validDate d = true ∧ weekYear d = wy ∧ week d = w ∧ dayOfWeek d = dow := by
  unfold fromIsoWeekDate at h
  by_cases hc : (1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7) = true
  · rw [hc] at h; simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hw1, hw2⟩, hd1⟩, hd2⟩
    let ep : Int := isoWeek1Monday wy + ((w - 1 : Nat) : Int) * 7 + ((dow - 1 : Nat) : Int)
    have hv : validDate (epochDaysToDate ep) = true := validDate_epochDaysToDate ep
    have hmul := isoWeeksInYear_mul_7 wy
    have hep_lo : isoWeek1Monday wy ≤ ep := by omega
    have hep_hi : ep < isoWeek1Monday (wy + 1) := by omega
    have hr := isoWeekYearAndWeek_range hv
    rw [dateToEpochDays_epochDaysToDate] at hr
    have hmono : ∀ y₁ y₂ : Int, y₁ < y₂ → isoWeek1Monday y₁ + 364 ≤ isoWeek1Monday y₂ := by
      intro y₁ y₂ hlt
      have hstep : ∀ k : Nat, isoWeek1Monday (y₁ + 1) ≤ isoWeek1Monday (y₁ + 1 + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hd := isoWeek1Monday_diff (y₁ + 1 + k)
          have heq : y₁ + 1 + ↑(k + 1) = y₁ + 1 + ↑k + 1 := by omega
          rw [heq]; omega
      have hk := hstep (y₂ - (y₁ + 1)).toNat
      have heq : y₁ + 1 + ↑(y₂ - (y₁ + 1)).toNat = y₂ := by omega
      rw [heq] at hk
      have hd := isoWeek1Monday_diff y₁
      omega
    have hwy : weekYear (epochDaysToDate ep) = wy := by
      by_cases hlt : weekYear (epochDaysToDate ep) < wy
      · by_cases heq : weekYear (epochDaysToDate ep) + 1 = wy
        · rw [heq] at hr; omega
        · have := hmono (weekYear (epochDaysToDate ep) + 1) wy (by omega); omega
      · by_cases hgt : wy < weekYear (epochDaysToDate ep)
        · by_cases heq : wy + 1 = weekYear (epochDaysToDate ep)
          · rw [← heq] at hr; omega
          · have := hmono (wy + 1) (weekYear (epochDaysToDate ep)) (by omega); omega
        · omega
    have hw : week (epochDaysToDate ep) = w := by
      rw [hr.2.2, hwy]
      omega
    have hdow : dayOfWeek (epochDaysToDate ep) = dow := by
      rw [dayOfWeek_epochDaysToDate]
      have hmod := isoWeek1Monday_mod_7 wy
      omega
    exact ⟨hv, hwy, hw, hdow⟩
  · have hf : (1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7) = false :=
      Bool.eq_false_iff.mpr hc
    rw [hf] at h; simp at h

/-! ## 6. LocalTime Bijection & Strict Monotonicity -/

theorem validLocalTime_iff (t : CypherLocalTime) :
    validLocalTime t = true ↔
      t.hour < 24 ∧ t.minute < 60 ∧ t.second < 60 ∧ t.nanosecond < 1000000000 := by
  unfold validLocalTime
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem localTimeToNanos_bounds {t : CypherLocalTime} (h : validLocalTime t = true) :
    0 ≤ localTimeToNanos t ∧ localTimeToNanos t < 86400000000000 := by
  rw [validLocalTime_iff] at h
  unfold localTimeToNanos
  omega

theorem nanosToLocalTime_localTimeToNanos {t : CypherLocalTime} (h : validLocalTime t = true) :
    nanosToLocalTime (localTimeToNanos t) = t := by
  rw [validLocalTime_iff] at h
  unfold nanosToLocalTime localTimeToNanos
  dsimp only
  cases t
  simp only [CypherLocalTime.mk.injEq] at h ⊢
  omega

theorem validLocalTime_nanosToLocalTime_all (n : Int) :
    validLocalTime (nanosToLocalTime n) = true := by
  rw [validLocalTime_iff]
  unfold nanosToLocalTime
  dsimp only
  omega

theorem validLocalTime_nanosToLocalTime {n : Int} (_h0 : 0 ≤ n) (_h1 : n < 86400000000000) :
    validLocalTime (nanosToLocalTime n) = true :=
  validLocalTime_nanosToLocalTime_all n

theorem localTimeToNanos_nanosToLocalTime {n : Int} (h0 : 0 ≤ n) (h1 : n < 86400000000000) :
    localTimeToNanos (nanosToLocalTime n) = n := by
  unfold localTimeToNanos nanosToLocalTime
  dsimp only
  omega

theorem nanosToLocalTime_add_day (n : Int) :
    nanosToLocalTime (n + 86400000000000) = nanosToLocalTime n := by
  unfold nanosToLocalTime
  dsimp only
  have hm : ((n + 86400000000000) % 86400000000000 + 86400000000000) % 86400000000000 =
      (n % 86400000000000 + 86400000000000) % 86400000000000 := by omega
  rw [hm]

theorem localTimeToNanos_inj {t₁ t₂ : CypherLocalTime}
    (h₁ : validLocalTime t₁ = true) (h₂ : validLocalTime t₂ = true)
    (heq : localTimeToNanos t₁ = localTimeToNanos t₂) : t₁ = t₂ := by
  have := congrArg nanosToLocalTime heq
  rwa [nanosToLocalTime_localTimeToNanos h₁, nanosToLocalTime_localTimeToNanos h₂] at this

/-- Strict lexicographic `(hour, minute, second, nanosecond)` order on `CypherLocalTime`. -/
def localTimeLt (a b : CypherLocalTime) : Prop :=
  a.hour < b.hour ∨
    (a.hour = b.hour ∧
      (a.minute < b.minute ∨
        (a.minute = b.minute ∧
          (a.second < b.second ∨
            (a.second = b.second ∧ a.nanosecond < b.nanosecond)))))

/-- **Strict monotonicity of `localTimeToNanos`** with respect to lexicographic
`(hour, minute, second, nanosecond)` order. -/
theorem localTimeLt_iff_nanos_lt {t₁ t₂ : CypherLocalTime}
    (h₁ : validLocalTime t₁ = true) (h₂ : validLocalTime t₂ = true) :
    localTimeLt t₁ t₂ ↔ localTimeToNanos t₁ < localTimeToNanos t₂ := by
  rw [validLocalTime_iff] at h₁ h₂
  unfold localTimeLt localTimeToNanos
  omega

theorem cmpLocalTime_eq_lt_iff {t₁ t₂ : CypherLocalTime}
    (h₁ : validLocalTime t₁ = true) (h₂ : validLocalTime t₂ = true) :
    cmpLocalTime t₁ t₂ = .lt ↔ localTimeLt t₁ t₂ := by
  rw [localTimeLt_iff_nanos_lt h₁ h₂]
  unfold cmpLocalTime
  change compareOfLessAndEq (localTimeToNanos t₁) (localTimeToNanos t₂) = .lt ↔ _
  unfold compareOfLessAndEq
  by_cases hlt : localTimeToNanos t₁ < localTimeToNanos t₂
  · simp [hlt]
  · by_cases heq : localTimeToNanos t₁ = localTimeToNanos t₂ <;> simp [hlt, heq]

/-! ## 7. Truncation Laws (Validity, Idempotence, Non-Advancement) -/

theorem truncateDate_valid {unit : String} {d d' : CypherDate}
    (hv : validDate d = true) (ht : truncateDate unit d = some d') :
    validDate d' = true := by
  unfold truncateDate at ht
  split at ht
  · simp only [Option.some.injEq] at ht; subst ht; exact validDate_first_of_month _ (by omega) (by omega)
  · simp only [Option.some.injEq] at ht; subst ht; exact validDate_first_of_month _ (by omega) (by omega)
  · simp only [Option.some.injEq] at ht; subst ht; exact validDate_first_of_month _ (by omega) (by omega)
  · simp only [Option.some.injEq] at ht; subst ht; exact validDate_first_of_month _ (by omega) (by omega)
  · exact (fromIsoWeekDate_props ht).1
  · simp only [Option.some.injEq] at ht; subst ht
    have hqb := quarter_bounds hv
    exact validDate_first_of_month _ (by omega) (by omega)
  · simp only [Option.some.injEq] at ht; subst ht
    have hvd := (validDate_iff d).mp hv
    exact validDate_first_of_month _ hvd.1 hvd.2.1
  · exact (fromIsoWeekDate_props ht).1
  · simp only [Option.some.injEq] at ht; subst ht; exact hv
  · simp at ht

theorem truncateDate_idempotent {unit : String} {d d' : CypherDate}
    (hv : validDate d = true) (ht : truncateDate unit d = some d') :
    truncateDate unit d' = some d' := by
  unfold truncateDate at ht ⊢
  generalize hu : unit.toLower = u at ht ⊢
  split at ht
  · simp only [Option.some.injEq] at ht; subst ht
    simp only [Option.some.injEq, CypherDate.mk.injEq, and_true, ediv_eq_div]
    omega
  · simp only [Option.some.injEq] at ht; subst ht
    simp only [Option.some.injEq, CypherDate.mk.injEq, and_true, ediv_eq_div]
    omega
  · simp only [Option.some.injEq] at ht; subst ht
    simp only [Option.some.injEq, CypherDate.mk.injEq, and_true, ediv_eq_div]
    omega
  · simp only [Option.some.injEq] at ht; subst ht; rfl
  · have hp := fromIsoWeekDate_props ht
    rw [hp.2.1]
    exact ht
  · simp only [Option.some.injEq] at ht; subst ht
    have hqb := quarter_bounds hv
    simp only [Option.some.injEq, CypherDate.mk.injEq, true_and, and_true]
    unfold quarter; dsimp only
    omega
  · simp only [Option.some.injEq] at ht; subst ht; rfl
  · have hp := fromIsoWeekDate_props ht
    rw [hp.2.1, hp.2.2.1]
    exact ht
  · simp only [Option.some.injEq] at ht; subst ht; rfl
  · simp at ht

/-- Date truncation never moves forward in time. -/
theorem truncateDate_le {unit : String} {d d' : CypherDate}
    (hv : validDate d = true) (ht : truncateDate unit d = some d') :
    dateToEpochDays d' ≤ dateToEpochDays d := by
  have hv' := truncateDate_valid hv ht
  unfold truncateDate at ht
  split at ht
  · simp only [Option.some.injEq] at ht; subst ht
    rw [← dateLe_iff_epochDays_le hv' hv]
    have hvd := (validDate_iff d).mp hv
    unfold dateLe dateLt; dsimp only; simp only [ediv_eq_div]
    by_cases hlt : d.year / 1000 * 1000 < d.year
    · exact Or.inl (Or.inl hlt)
    · have heq : d.year / 1000 * 1000 = d.year := by omega
      by_cases hm : 1 < d.month
      · exact Or.inl (Or.inr ⟨heq, Or.inl hm⟩)
      · by_cases hd : 1 < d.day
        · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨by omega, hd⟩⟩)
        · right; cases d; simp at *; omega
  · simp only [Option.some.injEq] at ht; subst ht
    rw [← dateLe_iff_epochDays_le hv' hv]
    have hvd := (validDate_iff d).mp hv
    unfold dateLe dateLt; dsimp only; simp only [ediv_eq_div]
    by_cases hlt : d.year / 100 * 100 < d.year
    · exact Or.inl (Or.inl hlt)
    · have heq : d.year / 100 * 100 = d.year := by omega
      by_cases hm : 1 < d.month
      · exact Or.inl (Or.inr ⟨heq, Or.inl hm⟩)
      · by_cases hd : 1 < d.day
        · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨by omega, hd⟩⟩)
        · right; cases d; simp at *; omega
  · simp only [Option.some.injEq] at ht; subst ht
    rw [← dateLe_iff_epochDays_le hv' hv]
    have hvd := (validDate_iff d).mp hv
    unfold dateLe dateLt; dsimp only; simp only [ediv_eq_div]
    by_cases hlt : d.year / 10 * 10 < d.year
    · exact Or.inl (Or.inl hlt)
    · have heq : d.year / 10 * 10 = d.year := by omega
      by_cases hm : 1 < d.month
      · exact Or.inl (Or.inr ⟨heq, Or.inl hm⟩)
      · by_cases hd : 1 < d.day
        · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨by omega, hd⟩⟩)
        · right; cases d; simp at *; omega
  · simp only [Option.some.injEq] at ht; subst ht
    exact (dateToEpochDays_in_year_bounds hv).1
  · unfold fromIsoWeekDate at ht
    have hwy_ok : (1 ≤ 1 && 1 ≤ isoWeeksInYear (weekYear d) && 1 ≤ 1 && 1 ≤ 7) = true := by
      rcases isoWeeksInYear_eq (weekYear d) with h | h <;> simp [h]
    rw [hwy_ok] at ht; simp only [↓reduceIte, Option.some.injEq] at ht
    subst ht
    rw [dateToEpochDays_epochDaysToDate]
    have hr := isoWeekYearAndWeek_range hv
    omega
  · simp only [Option.some.injEq] at ht; subst ht
    rw [← dateLe_iff_epochDays_le hv' hv]
    have hvd := (validDate_iff d).mp hv
    have hqm : (quarter d - 1) * 3 + 1 ≤ d.month := by unfold quarter; omega
    unfold dateLe dateLt; dsimp only
    by_cases hm : (quarter d - 1) * 3 + 1 < d.month
    · exact Or.inl (Or.inr ⟨rfl, Or.inl hm⟩)
    · by_cases hd : 1 < d.day
      · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨by omega, hd⟩⟩)
      · right; cases d; simp at *; omega
  · simp only [Option.some.injEq] at ht; subst ht
    rw [dateToEpochDays_day_offset d.year d.month d.day]
    have hvd := (validDate_iff d).mp hv
    omega
  · unfold fromIsoWeekDate at ht
    have hwb := isoWeekYearAndWeek_bounds hv
    have hok : (1 ≤ week d && week d ≤ isoWeeksInYear (weekYear d) && 1 ≤ 1 && 1 ≤ 7) = true := by
      simp [Bool.and_eq_true]; omega
    rw [hok] at ht; simp only [↓reduceIte, Option.some.injEq] at ht
    subst ht
    rw [dateToEpochDays_epochDaysToDate]
    have heq := isoWeek_epochDays_eq hv
    omega
  · simp only [Option.some.injEq] at ht; subst ht; omega
  · simp at ht

theorem truncateLocalTime_valid {unit : String} {t t' : CypherLocalTime}
    (hv : validLocalTime t = true) (ht : truncateLocalTime unit t = some t') :
    validLocalTime t' = true := by
  rw [validLocalTime_iff] at hv ⊢
  unfold truncateLocalTime at ht
  split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;> dsimp only <;> omega

theorem truncateLocalTime_idempotent {unit : String} {t t' : CypherLocalTime}
    (_hv : validLocalTime t = true) (ht : truncateLocalTime unit t = some t') :
    truncateLocalTime unit t' = some t' := by
  unfold truncateLocalTime at ht ⊢
  generalize hu : unit.toLower = u at ht ⊢
  split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht
  · subst ht; rfl
  · subst ht; rfl
  · subst ht; rfl
  · subst ht; rfl
  · subst ht
    simp only [Option.some.injEq, CypherLocalTime.mk.injEq, true_and]
    omega
  · subst ht
    simp only [Option.some.injEq, CypherLocalTime.mk.injEq, true_and]
    omega

/-- LocalTime truncation never moves forward in time. -/
theorem truncateLocalTime_le {unit : String} {t t' : CypherLocalTime}
    (hv : validLocalTime t = true) (ht : truncateLocalTime unit t = some t') :
    localTimeToNanos t' ≤ localTimeToNanos t := by
  rw [validLocalTime_iff] at hv
  unfold truncateLocalTime at ht
  unfold localTimeToNanos
  split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;> dsimp only <;> omega

/-! ## 8. Duration Normalization Laws -/

theorem normDuration_nanos_bounds (m d s n : Int) :
    0 ≤ (normDuration m d s n).nanoseconds ∧ (normDuration m d s n).nanoseconds < 1000000000 := by
  unfold normDuration
  dsimp only
  have h0 : 0 ≤ Int.emod (s * 1000000000 + n) 1000000000 := Int.emod_nonneg _ (by omega)
  have h1 : Int.emod (s * 1000000000 + n) 1000000000 < 1000000000 := Int.emod_lt_of_pos _ (by omega)
  exact ⟨h0, h1⟩

theorem normDuration_totalNanos (m d s n : Int) :
    (normDuration m d s n).seconds * 1000000000 + (normDuration m d s n).nanoseconds =
    s * 1000000000 + n := by
  unfold normDuration
  dsimp only
  simp only [ediv_eq_div, emod_eq_mod]
  omega

theorem normDuration_idempotent (m d s n : Int) :
    let u := normDuration m d s n
    normDuration u.months u.days u.seconds u.nanoseconds = u := by
  unfold normDuration
  dsimp only
  have htot : Int.ediv (s * 1000000000 + n) 1000000000 * 1000000000 +
      Int.emod (s * 1000000000 + n) 1000000000 = s * 1000000000 + n := by
    simp only [ediv_eq_div, emod_eq_mod]; omega
  rw [htot]

/-! ## 9. NativeTemporal SQL Formula Agreement

Formalizations of the exact integer arithmetic expressions rendered to SQL by
`CypherLean.Sql.NativeTemporal`, proved to agree identically with
`CypherLean.Cypher.Temporal`. -/

/-- Exact integer semantics of `NativeTemporal.civilDays` (`NativeTemporal.lean:119-123`):
```sql
_y := y - (CASE WHEN m <= 2 THEN 1 ELSE 0 END)
dayOfYear := tdiv (153 * ((m + 9) % 12) + 2) 5 + day - 1
365 * _y + fdiv _y 4 - fdiv _y 100 + fdiv _y 400 + dayOfYear - 719468
```
-/
def sqlCivilDays (y m day : Int) : Int :=
  let shifted := y - if m ≤ 2 then 1 else 0
  let dayOfYear := Int.tdiv (153 * Int.tmod (m + 9) 12 + 2) 5 + day - 1
  365 * shifted + sqlFdiv shifted 4 - sqlFdiv shifted 100 + sqlFdiv shifted 400 +
    dayOfYear - 719468

/-- **Agreement of `NativeTemporal.civilDays` with `Temporal.dateToEpochDays`**:
For every `y : Int`, `1 ≤ m ≤ 12`, and `day : Nat`, the SQL civil-days formula
evaluates to the exact same epoch day count as Howard Hinnant's era-split formula. -/
theorem sqlCivilDays_eq (y : Int) (m day : Nat)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    sqlCivilDays y (m : Int) (day : Int) = dateToEpochDays ⟨y, m, day⟩ := by
  unfold sqlCivilDays dateToEpochDays
  dsimp only
  rw [sqlFdiv_eq_ediv _ 4 (by omega),
      sqlFdiv_eq_ediv _ 100 (by omega),
      sqlFdiv_eq_ediv _ 400 (by omega)]
  have hshift : (y - if (m : Int) ≤ 2 then 1 else 0) = (if m ≤ 2 then y - 1 else y) := by
    by_cases h : m ≤ 2
    · have h' : (m : Int) ≤ 2 := by omega
      simp [h, h']
    · have h' : ¬((m : Int) ≤ 2) := by omega
      simp [h, h']
  rw [hshift]
  generalize hy_def : (if m ≤ 2 then y - 1 else y) = y'
  have hmod_nonneg : 0 ≤ (m : Int) + 9 := by omega
  rw [tmod_eq_emod_of_nonneg hmod_nonneg (by omega), emod_eq_mod]
  have hmp : ((m : Int) + 9) % 12 = (m : Int) + if (m : Int) > 2 then -3 else 9 := by omega
  rw [hmp]
  have hnum_nonneg : 0 ≤ 153 * ((m : Int) + if (m : Int) > 2 then -3 else 9) + 2 := by omega
  rw [tdiv_eq_ediv_of_nonneg hnum_nonneg (by omega)]
  simp only [ediv_eq_div]
  generalize hera_def : y' / 400 = era
  generalize hyoe_def : y' - era * 400 = yoe
  have h4 : y' / 4 = yoe / 4 + 100 * era := by omega
  have h100 : y' / 100 = yoe / 100 + 4 * era := by omega
  omega

theorem sqlCivilDays_eq_dateToEpochDays (d : CypherDate)
    (hm1 : 1 ≤ d.month) (hm2 : d.month ≤ 12) :
    sqlCivilDays d.year d.month d.day = dateToEpochDays d :=
  sqlCivilDays_eq d.year d.month d.day hm1 hm2

/-- Exact validation predicate used by `NativeTemporal.calendarDate`
(`NativeTemporal.lean:165-167`): checks `1 ≤ m ≤ 12`, `1 ≤ day ≤ 31`, and that
decoding `sqlCivilDays y m day` keeps the same month (no day rollover). -/
def sqlCalendarDateCheck (y : Int) (m day : Nat) : Bool :=
  1 ≤ m && m ≤ 12 && 1 ≤ day && day ≤ 31 &&
    (epochDaysToDate (sqlCivilDays y m day)).month == m

/-- The rollover check in `NativeTemporal.calendarDate` is equivalent to `Temporal.validDate`. -/
theorem sqlCalendarDateCheck_eq_validDate (y : Int) (m day : Nat) :
    sqlCalendarDateCheck y m day = validDate ⟨y, m, day⟩ := by
  apply Bool.eq_iff_iff.mpr
  unfold sqlCalendarDateCheck
  rw [validDate_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hm1, hm2⟩, hd1⟩, hd31⟩, hmo⟩
    refine ⟨hm1, hm2, hd1, ?_⟩
    by_cases hle : day ≤ daysInMonth y m
    · exact hle
    · exfalso
      have hgt' : daysInMonth y m < day := by omega
      rw [sqlCivilDays_eq y m day hm1 hm2] at hmo
      rw [dateToEpochDays_day_offset y m day] at hmo
      have hm_ne_12 : m ≠ 12 := by
        intro h12; subst h12; unfold daysInMonth at hgt'; simp at hgt'; omega
      have hml := dateToEpochDays_month_len y hm1 hm2
      simp only [hm_ne_12, ↓reduceIte] at hml
      have hroll : dateToEpochDays ⟨y, m, 1⟩ + ((day : Int) - 1) =
          dateToEpochDays ⟨y, m + 1, day - daysInMonth y m⟩ := by
        rw [dateToEpochDays_day_offset y (m + 1) (day - daysInMonth y m)]
        omega
      rw [hroll] at hmo
      have hv_roll : validDate ⟨y, m + 1, day - daysInMonth y m⟩ = true := by
        rw [validDate_iff]; dsimp only
        have hmb1 := daysInMonth_bounds y hm1 hm2
        have hmb2 := daysInMonth_bounds y (m := m + 1) (by omega) (by omega)
        omega
      rw [epochDaysToDate_dateToEpochDays _ hv_roll] at hmo
      dsimp only at hmo
      omega
  · rintro ⟨hm1, hm2, hd1, hd2⟩
    have hmb := daysInMonth_bounds y hm1 hm2
    have hv : validDate ⟨y, m, day⟩ = true := (validDate_iff _).mpr ⟨hm1, hm2, hd1, hd2⟩
    refine ⟨⟨⟨⟨hm1, hm2⟩, hd1⟩, by omega⟩, ?_⟩
    rw [sqlCivilDays_eq y m day hm1 hm2,
        epochDaysToDate_dateToEpochDays _ hv]

/-- Exact integer semantics of the ISO week-1 Monday calculation in
`NativeTemporal.weekDate` (`NativeTemporal.lean:170-171`). -/
def sqlIsoWeek1Monday (wy : Int) : Int :=
  let j := sqlCivilDays wy 1 4
  j - sqlFmod (j + 3) 7

theorem sqlIsoWeek1Monday_eq (wy : Int) :
    sqlIsoWeek1Monday wy = isoWeek1Monday wy := by
  unfold sqlIsoWeek1Monday isoWeek1Monday
  dsimp only
  have h14 : sqlCivilDays wy 1 4 = dateToEpochDays ⟨wy, 1, 4⟩ :=
    sqlCivilDays_eq wy 1 4 (by omega) (by omega)
  rw [h14, sqlFmod_eq_emod _ 7 (by omega), emod_eq_mod, dayOfWeek_eq_emod]
  omega

/-- Exact semantics of `NativeTemporal.weekDate` (`NativeTemporal.lean:169-174`). -/
def sqlWeekDate (wy : Int) (w dow : Nat) : Option CypherDate :=
  let ep := sqlIsoWeek1Monday wy + ((w : Int) - 1) * 7 + ((dow : Int) - 1)
  let r := epochDaysToDate ep
  if 1 ≤ w && w ≤ 53 && 1 ≤ dow && dow ≤ 7 && weekYear r == wy then some r else none

/-- `NativeTemporal.weekDate` agrees identically with `Temporal.fromIsoWeekDate`. -/
theorem sqlWeekDate_eq_fromIsoWeekDate (wy : Int) (w dow : Nat) :
    sqlWeekDate wy w dow = fromIsoWeekDate wy w dow := by
  unfold sqlWeekDate fromIsoWeekDate
  rw [sqlIsoWeek1Monday_eq]
  dsimp only
  by_cases hw1 : 1 ≤ w
  · by_cases hd1 : 1 ≤ dow
    · by_cases hd7 : dow ≤ 7
      · have hep_eq : isoWeek1Monday wy + ((w : Int) - 1) * 7 + ((dow : Int) - 1) =
            isoWeek1Monday wy + ((w - 1 : Nat) : Int) * 7 + ((dow - 1 : Nat) : Int) := by omega
        rw [hep_eq]
        let ep := isoWeek1Monday wy + ((w - 1 : Nat) : Int) * 7 + ((dow - 1 : Nat) : Int)
        by_cases hwin : w ≤ isoWeeksInYear wy
        · have hw53 : w ≤ 53 := by
            rcases isoWeeksInYear_eq wy with h52 | h53 <;> omega
          have hsome : fromIsoWeekDate wy w dow = some (epochDaysToDate ep) := by
            unfold fromIsoWeekDate
            have hc : (1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7) = true := by
              simp [Bool.and_eq_true]; omega
            rw [hc]; simp [ep]
          have hwy : weekYear (epochDaysToDate ep) = wy := (fromIsoWeekDate_props hsome).2.1
          have hc1 : (1 ≤ w && w ≤ 53 && 1 ≤ dow && dow ≤ 7 && weekYear (epochDaysToDate ep) == wy) = true := by
            simp [Bool.and_eq_true, hwy]; omega
          have hc2 : (1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7) = true := by
            simp [Bool.and_eq_true]; omega
          change (if (1 ≤ w && w ≤ 53 && 1 ≤ dow && dow ≤ 7 && weekYear (epochDaysToDate ep) == wy) = true
                  then some (epochDaysToDate ep) else none) =
                 (if (1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7) = true
                  then some (epochDaysToDate ep) else none)
          rw [hc1, hc2]
        · have hc2 : (1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7) = false := by
            simp [hwin]
          change (if (1 ≤ w && w ≤ 53 && 1 ≤ dow && dow ≤ 7 && weekYear (epochDaysToDate ep) == wy) = true
                  then some (epochDaysToDate ep) else none) =
                 (if (1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7) = true
                  then some (epochDaysToDate ep) else none)
          rw [hc2]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hw53 : w ≤ 53
          · have h52 : isoWeeksInYear wy = 52 := by
              rcases isoWeeksInYear_eq wy with h | h <;> omega
            have hw_eq : w = 53 := by omega
            have hmul := isoWeeksInYear_mul_7 wy
            have hnext : ep = isoWeek1Monday (wy + 1) + ((1 - 1 : Nat) : Int) * 7 + ((dow - 1 : Nat) : Int) := by
              show isoWeek1Monday wy + ((w - 1 : Nat) : Int) * 7 + ((dow - 1 : Nat) : Int) = _
              omega
            have hsome' : fromIsoWeekDate (wy + 1) 1 dow = some (epochDaysToDate ep) := by
              unfold fromIsoWeekDate
              have hc : (1 ≤ 1 && 1 ≤ isoWeeksInYear (wy + 1) && 1 ≤ dow && dow ≤ 7) = true := by
                rcases isoWeeksInYear_eq (wy + 1) with h | h <;> simp [Bool.and_eq_true, h] <;> omega
              rw [hc]; simp [hnext]
            have hwy' : weekYear (epochDaysToDate ep) = wy + 1 := (fromIsoWeekDate_props hsome').2.1
            have hne : (weekYear (epochDaysToDate ep) == wy) = false := by
              rw [hwy']; simp; omega
            simp [hne]
          · simp [show ¬(w ≤ 53) from hw53]
      · simp [show ¬(dow ≤ 7) from hd7]
    · simp [show ¬(1 ≤ dow) from hd1]
  · simp [show ¬(1 ≤ w) from hw1]

/-- Exact semantics of `NativeTemporal.ordinalDate` (`NativeTemporal.lean:176-178`). -/
def sqlOrdinalDate (y : Int) (o : Nat) : Option CypherDate :=
  let ep := sqlCivilDays y 1 1 + (o : Int) - 1
  let r := epochDaysToDate ep
  if 1 ≤ o && o ≤ 366 && r.year == y then some r else none

/-- `NativeTemporal.ordinalDate` agrees identically with `Temporal.fromOrdinalDate`. -/
theorem sqlOrdinalDate_eq_fromOrdinalDate (y : Int) (o : Nat) :
    sqlOrdinalDate y o = fromOrdinalDate y o := by
  unfold sqlOrdinalDate fromOrdinalDate
  have h11 : sqlCivilDays y 1 1 = dateToEpochDays ⟨y, 1, 1⟩ :=
    sqlCivilDays_eq y 1 1 (by omega) (by omega)
  rw [h11]
  dsimp only
  by_cases ho1 : 1 ≤ o
  · have hep : dateToEpochDays ⟨y, 1, 1⟩ + (o : Int) - 1 =
        dateToEpochDays ⟨y, 1, 1⟩ + ((o - 1 : Nat) : Int) := by omega
    rw [hep]
    let ep := dateToEpochDays ⟨y, 1, 1⟩ + ((o - 1 : Nat) : Int)
    have hny := dateToEpochDays_next_year y
    have hdy := daysInYear_eq y
    by_cases hoin : o ≤ daysInYear y
    · have hv := validDate_epochDaysToDate ep
      have hb := dateToEpochDays_in_year_bounds hv
      rw [dateToEpochDays_epochDaysToDate] at hb
      have hy_eq : (epochDaysToDate ep).year = y := by
        by_cases hlt : (epochDaysToDate ep).year < y
        · have := dateToEpochDays_year_mono hlt
          have := dateToEpochDays_next_year (epochDaysToDate ep).year
          omega
        · by_cases hgt : y < (epochDaysToDate ep).year
          · have := dateToEpochDays_year_mono hgt
            omega
          · omega
      have hc1 : (1 ≤ o && o ≤ 366 && (epochDaysToDate ep).year == y) = true := by
        simp [Bool.and_eq_true, hy_eq]; omega
      have hc2 : (1 ≤ o && o ≤ daysInYear y) = true := by
        simp [Bool.and_eq_true]; omega
      change (if (1 ≤ o && o ≤ 366 && (epochDaysToDate ep).year == y) = true
              then some (epochDaysToDate ep) else none) =
             (if (1 ≤ o && o ≤ daysInYear y) = true
              then some (epochDaysToDate ep) else none)
      rw [hc1, hc2]
    · have hc2 : (1 ≤ o && o ≤ daysInYear y) = false := by
        simp [hoin]
      change (if (1 ≤ o && o ≤ 366 && (epochDaysToDate ep).year == y) = true
              then some (epochDaysToDate ep) else none) =
             (if (1 ≤ o && o ≤ daysInYear y) = true
              then some (epochDaysToDate ep) else none)
      rw [hc2]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases ho366 : o ≤ 366
      · have h365 : daysInYear y = 365 := by omega
        have ho_eq : o = 366 := by omega
        have hep_next : ep = dateToEpochDays ⟨y + 1, 1, 1⟩ := by
          show dateToEpochDays ⟨y, 1, 1⟩ + ((o - 1 : Nat) : Int) = _; omega
        rw [hep_next, epochDaysToDate_dateToEpochDays _ (validDate_first_of_month (y + 1) (by omega) (by omega))]
        simp; omega
      · simp [show ¬(o ≤ 366) from ho366]
  · simp [show ¬(1 ≤ o) from ho1]

/-- Exact semantics of `NativeTemporal.quarterDate` (`NativeTemporal.lean:180-183`). -/
def sqlQuarterDate (y : Int) (q dq : Nat) : Option CypherDate :=
  let ep := sqlCivilDays y (((q : Int) - 1) * 3 + 1) 1 + (dq : Int) - 1
  let r := epochDaysToDate ep
  if 1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ 92 && quarter r == q && r.year == y then some r else none

/-- `NativeTemporal.quarterDate` agrees identically with `Temporal.fromQuarterDate`. -/
theorem sqlQuarterDate_eq_fromQuarterDate (y : Int) (q dq : Nat) :
    sqlQuarterDate y q dq = fromQuarterDate y q dq := by
  unfold sqlQuarterDate fromQuarterDate
  dsimp only
  by_cases hq1 : 1 ≤ q
  · by_cases hq4 : q ≤ 4
    · by_cases hdq1 : 1 ≤ dq
      · have hqm_eq : (((q : Int) - 1) * 3 + 1) = (((q - 1) * 3 + 1 : Nat) : Int) := by omega
        have hciv : sqlCivilDays y (((q : Int) - 1) * 3 + 1) 1 =
            dateToEpochDays ⟨y, (q - 1) * 3 + 1, 1⟩ := by
          rw [hqm_eq]
          exact sqlCivilDays_eq y ((q - 1) * 3 + 1) 1 (by omega) (by omega)
        rw [hciv]
        have hep : dateToEpochDays ⟨y, (q - 1) * 3 + 1, 1⟩ + (dq : Int) - 1 =
            dateToEpochDays ⟨y, (q - 1) * 3 + 1, 1⟩ + ((dq - 1 : Nat) : Int) := by omega
        rw [hep]
        let qm := (q - 1) * 3 + 1
        let ep := dateToEpochDays ⟨y, qm, 1⟩ + ((dq - 1 : Nat) : Int)
        have hql := dateToEpochDays_quarter_len y hq1 hq4
        have hqb := daysInQuarter_bounds y hq1 hq4
        have hql' : (if q = 4 then dateToEpochDays ⟨y + 1, 1, 1⟩ else dateToEpochDays ⟨y, q * 3 + 1, 1⟩) -
            dateToEpochDays ⟨y, qm, 1⟩ = (daysInQuarter y q : Int) := hql
        by_cases hdin : dq ≤ daysInQuarter y q
        · have hv := validDate_epochDaysToDate ep
          have hlo : dateToEpochDays ⟨y, qm, 1⟩ ≤ dateToEpochDays (epochDaysToDate ep) := by
            rw [dateToEpochDays_epochDaysToDate]; omega
          have hhi : dateToEpochDays (epochDaysToDate ep) <
              (if q = 4 then dateToEpochDays ⟨y + 1, 1, 1⟩ else dateToEpochDays ⟨y, q * 3 + 1, 1⟩) := by
            rw [dateToEpochDays_epochDaysToDate]
            by_cases hq4' : q = 4
            · simp only [hq4', ↓reduceIte] at hql' hdin ⊢; omega
            · simp only [hq4', ↓reduceIte] at hql' ⊢; omega
          have hv_lo := validDate_first_of_month y (m := qm) (by omega) (by omega)
          have hle_d := (dateLe_iff_epochDays_le hv_lo hv).mpr hlo
          have hq_and_y : quarter (epochDaysToDate ep) = q ∧ (epochDaysToDate ep).year = y := by
            by_cases hq4' : q = 4
            · simp only [hq4', ↓reduceIte] at hhi
              have hv_hi := validDate_first_of_month (y + 1) (m := 1) (by omega) (by omega)
              have hlt_d := (dateLt_iff_epochDays_lt hv hv_hi).mpr hhi
              have hvd := (validDate_iff (epochDaysToDate ep)).mp hv
              unfold dateLe dateLt at hle_d hlt_d
              dsimp only at hle_d hlt_d
              have hy_lo : y ≤ (epochDaysToDate ep).year := by
                rcases hle_d with (hy' | ⟨hy', _⟩) | heq
                · omega
                · omega
                · rw [← heq]; exact Int.le_refl y
              have hy_hi : (epochDaysToDate ep).year ≤ y := by
                rcases hlt_d with hy' | ⟨hy', hm' | ⟨hm', hd'⟩⟩ <;> omega
              have hy_eq : (epochDaysToDate ep).year = y := by omega
              have hm_lo : 10 ≤ (epochDaysToDate ep).month := by
                rcases hle_d with (hy' | ⟨_, hm' | ⟨hm', _⟩⟩) | heq
                · omega
                · omega
                · omega
                · rw [← heq]; simp [qm, hq4']
              exact ⟨by unfold quarter; omega, hy_eq⟩
            · simp only [hq4', ↓reduceIte] at hhi
              have hv_hi := validDate_first_of_month y (m := q * 3 + 1) (by omega) (by omega)
              have hlt_d := (dateLt_iff_epochDays_lt hv hv_hi).mpr hhi
              have hvd := (validDate_iff (epochDaysToDate ep)).mp hv
              unfold dateLe dateLt at hle_d hlt_d
              dsimp only at hle_d hlt_d
              have hy_lo : y ≤ (epochDaysToDate ep).year := by
                rcases hle_d with (hy' | ⟨hy', _⟩) | heq
                · omega
                · omega
                · rw [← heq]; exact Int.le_refl y
              have hy_hi : (epochDaysToDate ep).year ≤ y := by
                rcases hlt_d with hy' | ⟨hy', _⟩ <;> omega
              have hy_eq : (epochDaysToDate ep).year = y := by omega
              have hm_lo : qm ≤ (epochDaysToDate ep).month := by
                rcases hle_d with (hy' | ⟨_, hm' | ⟨hm', _⟩⟩) | heq
                · omega
                · omega
                · omega
                · rw [← heq]; simp
              have hm_hi : (epochDaysToDate ep).month < q * 3 + 1 := by
                rcases hlt_d with hy' | ⟨_, hm' | ⟨hm', hd'⟩⟩ <;> omega
              exact ⟨by unfold quarter; omega, hy_eq⟩
          have hc1 : (1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ 92 &&
              quarter (epochDaysToDate ep) == q && (epochDaysToDate ep).year == y) = true := by
            simp [Bool.and_eq_true, hq_and_y.1, hq_and_y.2]; omega
          have hc2 : (1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ daysInQuarter y q) = true := by
            simp [Bool.and_eq_true]; omega
          change (if (1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ 92 &&
                      quarter (epochDaysToDate ep) == q && (epochDaysToDate ep).year == y) = true
                  then some (epochDaysToDate ep) else none) =
                 (if (1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ daysInQuarter y q) = true
                  then some (epochDaysToDate ep) else none)
          rw [hc1, hc2]
        · have hc2 : (1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ daysInQuarter y q) = false := by
            simp [hdin]
          change (if (1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ 92 &&
                      quarter (epochDaysToDate ep) == q && (epochDaysToDate ep).year == y) = true
                  then some (epochDaysToDate ep) else none) =
                 (if (1 ≤ q && q ≤ 4 && 1 ≤ dq && dq ≤ daysInQuarter y q) = true
                  then some (epochDaysToDate ep) else none)
          rw [hc2]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hdq92 : dq ≤ 92
          · have hq_ne_4 : q ≠ 4 := by
              intro h4; subst h4; unfold daysInQuarter at hdin; simp at hdin; omega
            have hq_ne_3 : q ≠ 3 := by
              intro h3; subst h3; unfold daysInQuarter at hdin; simp at hdin; omega
            simp only [hq_ne_4, ↓reduceIte] at hql
            have hep_roll : ep = dateToEpochDays ⟨y, q * 3 + 1, dq - daysInQuarter y q⟩ := by
              rw [dateToEpochDays_day_offset y (q * 3 + 1) (dq - daysInQuarter y q)]
              show dateToEpochDays ⟨y, (q - 1) * 3 + 1, 1⟩ + ((dq - 1 : Nat) : Int) = _
              omega
            have hv_roll : validDate ⟨y, q * 3 + 1, dq - daysInQuarter y q⟩ = true := by
              rw [validDate_iff]; dsimp only
              have hmb := daysInMonth_bounds y (m := q * 3 + 1) (by omega) (by omega)
              omega
            rw [hep_roll, epochDaysToDate_dateToEpochDays _ hv_roll]
            have hq_ne : quarter ⟨y, q * 3 + 1, dq - daysInQuarter y q⟩ ≠ q := by
              unfold quarter; dsimp only; omega
            simp [hq_ne]
          · simp [show ¬(dq ≤ 92) from hdq92]
      · simp [show ¬(1 ≤ dq) from hdq1]
    · simp [show ¬(q ≤ 4) from hq4]
  · simp [show ¬(1 ≤ q) from hq1]

/-- Exact integer semantics of `NativeTemporal.dayOfQuarter` (`NativeTemporal.lean:155-157`). -/
def sqlDayOfQuarter (d : CypherDate) : Int :=
  dateToEpochDays d - sqlCivilDays d.year (((quarter d : Int) - 1) * 3 + 1) 1 + 1

theorem sqlDayOfQuarter_eq {d : CypherDate} (h : validDate d = true) :
    sqlDayOfQuarter d = (dayOfQuarter d : Int) := by
  have hqb := quarter_bounds h
  have hqm_eq : (((quarter d : Int) - 1) * 3 + 1) = (((quarter d - 1) * 3 + 1 : Nat) : Int) := by omega
  unfold sqlDayOfQuarter dayOfQuarter
  dsimp only
  have hciv : sqlCivilDays d.year (((quarter d : Int) - 1) * 3 + 1) 1 =
      dateToEpochDays ⟨d.year, (quarter d - 1) * 3 + 1, 1⟩ := by
    rw [hqm_eq]
    exact sqlCivilDays_eq d.year ((quarter d - 1) * 3 + 1) 1 (by omega) (by omega)
  rw [hciv]
  have hlo : dateToEpochDays ⟨d.year, (quarter d - 1) * 3 + 1, 1⟩ ≤ dateToEpochDays d := by
    have hv := (validDate_iff d).mp h
    have hv1 := validDate_first_of_month d.year (m := (quarter d - 1) * 3 + 1) (by omega) (by omega)
    rw [← dateLe_iff_epochDays_le hv1 h]
    have hqm : (quarter d - 1) * 3 + 1 ≤ d.month := by unfold quarter; omega
    unfold dateLe dateLt; dsimp only
    by_cases heqm : (quarter d - 1) * 3 + 1 = d.month
    · by_cases heqd : 1 = d.day
      · right; cases d; simp at *; omega
      · left; right; exact ⟨rfl, Or.inr ⟨heqm, by omega⟩⟩
    · left; right; exact ⟨rfl, Or.inl (by omega)⟩
  omega

/-- Exact epoch-day semantics of `NativeTemporal.truncateDate` (`NativeTemporal.lean:229-244`). -/
def sqlTruncateDateEpochDays (unit : String) (d : CypherDate) : Option Int :=
  let ep := dateToEpochDays d
  let monday := ep - ((dayOfWeek d : Int) - 1)
  match unit.toLower with
  | "millennium" => some (sqlCivilDays (sqlFdiv d.year 1000 * 1000) 1 1)
  | "century" => some (sqlCivilDays (sqlFdiv d.year 100 * 100) 1 1)
  | "decade" => some (sqlCivilDays (sqlFdiv d.year 10 * 10) 1 1)
  | "year" => some (sqlCivilDays d.year 1 1)
  | "weekyear" => some (monday - ((week d : Int) - 1) * 7)
  | "quarter" => some (sqlCivilDays d.year (((quarter d : Int) - 1) * 3 + 1) 1)
  | "month" => some (sqlCivilDays d.year d.month 1)
  | "week" => some monday
  | "day" => some ep
  | _ => none

/-- **Full agreement of `NativeTemporal.truncateDate` with `Temporal.truncateDate`**
for every truncation unit `unit : String` and every valid date `d`, including the
nontrivial `"week"` and `"weekyear"` reductions. -/
theorem sqlTruncateDate_eq_truncateDate (unit : String) {d : CypherDate}
    (h : validDate d = true) :
    sqlTruncateDateEpochDays unit d = (truncateDate unit d).map dateToEpochDays := by
  unfold sqlTruncateDateEpochDays truncateDate
  dsimp only
  generalize hu : unit.toLower = u
  split
  · simp only [Option.map, Option.some.injEq]
    rw [sqlFdiv_eq_ediv _ 1000 (by omega)]
    exact sqlCivilDays_eq (Int.ediv d.year 1000 * 1000) 1 1 (by omega) (by omega)
  · simp only [Option.map, Option.some.injEq]
    rw [sqlFdiv_eq_ediv _ 100 (by omega)]
    exact sqlCivilDays_eq (Int.ediv d.year 100 * 100) 1 1 (by omega) (by omega)
  · simp only [Option.map, Option.some.injEq]
    rw [sqlFdiv_eq_ediv _ 10 (by omega)]
    exact sqlCivilDays_eq (Int.ediv d.year 10 * 10) 1 1 (by omega) (by omega)
  · simp only [Option.map, Option.some.injEq]
    exact sqlCivilDays_eq d.year 1 1 (by omega) (by omega)
  · simp only
    unfold fromIsoWeekDate
    have hok : (1 ≤ 1 && 1 ≤ isoWeeksInYear (weekYear d) && 1 ≤ 1 && 1 ≤ 7) = true := by
      rcases isoWeeksInYear_eq (weekYear d) with h | h <;> simp [h]
    rw [hok]; simp only [↓reduceIte, Option.map, Option.some.injEq]
    rw [dateToEpochDays_epochDaysToDate]
    have heq := isoWeek_epochDays_eq h
    have hwb := isoWeekYearAndWeek_bounds h
    have hdow := dayOfWeek_bounds d
    omega
  · simp only [Option.map, Option.some.injEq]
    have hqb := quarter_bounds h
    have hqm : (((quarter d : Int) - 1) * 3 + 1) = (((quarter d - 1) * 3 + 1 : Nat) : Int) := by omega
    rw [hqm]
    exact sqlCivilDays_eq d.year ((quarter d - 1) * 3 + 1) 1 (by omega) (by omega)
  · simp only [Option.map, Option.some.injEq]
    have hvd := (validDate_iff d).mp h
    exact sqlCivilDays_eq d.year d.month 1 hvd.1 hvd.2.1
  · simp only
    unfold fromIsoWeekDate
    have hwb := isoWeekYearAndWeek_bounds h
    have hdow := dayOfWeek_bounds d
    have hok : (1 ≤ week d && week d ≤ isoWeeksInYear (weekYear d) && 1 ≤ 1 && 1 ≤ 7) = true := by
      simp [Bool.and_eq_true]; omega
    rw [hok]; simp only [↓reduceIte, Option.map, Option.some.injEq]
    rw [dateToEpochDays_epochDaysToDate]
    have heq := isoWeek_epochDays_eq h
    omega
  · rfl
  · simp_all

/-- Exact integer semantics of `NativeTemporal.checkedTime` (`NativeTemporal.lean:291`). -/
def sqlLocalTimeNanos (h m s n : Int) : Int :=
  ((h * 60 + m) * 60 + s) * Sql.NativeTemporal.nsSecond + n

theorem sqlLocalTimeNanos_eq (t : CypherLocalTime) :
    sqlLocalTimeNanos t.hour t.minute t.second t.nanosecond = localTimeToNanos t := rfl

/-- Exact integer semantics of `NativeTemporal.timeComponent` (`NativeTemporal.lean:268-277`). -/
def sqlTimeComponent (key : String) (ns : Int) : Option Int :=
  let sub := Int.tmod ns Sql.NativeTemporal.nsSecond
  match key with
  | "hour" => some (Int.tdiv ns Sql.NativeTemporal.nsHour)
  | "minute" => some (Int.tmod (Int.tdiv ns Sql.NativeTemporal.nsMinute) 60)
  | "second" => some (Int.tmod (Int.tdiv ns Sql.NativeTemporal.nsSecond) 60)
  | "millisecond" => some (Int.tdiv sub 1000000)
  | "microsecond" => some (Int.tdiv sub 1000)
  | "nanosecond" => some sub
  | _ => none

theorem sqlTimeComponent_hour {t : CypherLocalTime} (h : validLocalTime t = true) :
    sqlTimeComponent "hour" (localTimeToNanos t) = some (t.hour : Int) := by
  have hb := localTimeToNanos_bounds h
  rw [validLocalTime_iff] at h
  simp only [sqlTimeComponent, Sql.NativeTemporal.nsHour, Sql.NativeTemporal.nsMinute,
    Sql.NativeTemporal.nsSecond, Option.some.injEq]
  rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
  unfold localTimeToNanos
  omega

theorem sqlTimeComponent_minute {t : CypherLocalTime} (h : validLocalTime t = true) :
    sqlTimeComponent "minute" (localTimeToNanos t) = some (t.minute : Int) := by
  have hb := localTimeToNanos_bounds h
  rw [validLocalTime_iff] at h
  simp only [sqlTimeComponent, Sql.NativeTemporal.nsMinute, Sql.NativeTemporal.nsSecond,
    Option.some.injEq]
  rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
  have hd0 : 0 ≤ localTimeToNanos t / (60 * 1000000000) := by omega
  rw [tmod_eq_emod_of_nonneg hd0 (by omega), emod_eq_mod]
  unfold localTimeToNanos
  omega

theorem sqlTimeComponent_second {t : CypherLocalTime} (h : validLocalTime t = true) :
    sqlTimeComponent "second" (localTimeToNanos t) = some (t.second : Int) := by
  have hb := localTimeToNanos_bounds h
  rw [validLocalTime_iff] at h
  simp only [sqlTimeComponent, Sql.NativeTemporal.nsSecond, Option.some.injEq]
  rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
  have hd0 : 0 ≤ localTimeToNanos t / 1000000000 := by omega
  rw [tmod_eq_emod_of_nonneg hd0 (by omega), emod_eq_mod]
  unfold localTimeToNanos
  omega

theorem sqlTimeComponent_nanosecond {t : CypherLocalTime} (h : validLocalTime t = true) :
    sqlTimeComponent "nanosecond" (localTimeToNanos t) = some (t.nanosecond : Int) := by
  have hb := localTimeToNanos_bounds h
  rw [validLocalTime_iff] at h
  simp only [sqlTimeComponent, Sql.NativeTemporal.nsSecond, Option.some.injEq]
  rw [tmod_eq_emod_of_nonneg hb.1 (by omega), emod_eq_mod]
  unfold localTimeToNanos
  omega

theorem sqlTimeComponent_millisecond {t : CypherLocalTime} (h : validLocalTime t = true) :
    sqlTimeComponent "millisecond" (localTimeToNanos t) = some ((t.nanosecond / 1000000 : Nat) : Int) := by
  have hb := localTimeToNanos_bounds h
  rw [validLocalTime_iff] at h
  simp only [sqlTimeComponent, Sql.NativeTemporal.nsSecond, Option.some.injEq]
  rw [tmod_eq_emod_of_nonneg hb.1 (by omega), emod_eq_mod]
  have hsub : localTimeToNanos t % 1000000000 = (t.nanosecond : Int) := by
    unfold localTimeToNanos; omega
  rw [hsub, tdiv_eq_ediv_of_nonneg (by omega) (by omega), ediv_eq_div]
  omega

theorem sqlTimeComponent_microsecond {t : CypherLocalTime} (h : validLocalTime t = true) :
    sqlTimeComponent "microsecond" (localTimeToNanos t) = some ((t.nanosecond / 1000 : Nat) : Int) := by
  have hb := localTimeToNanos_bounds h
  rw [validLocalTime_iff] at h
  simp only [sqlTimeComponent, Sql.NativeTemporal.nsSecond, Option.some.injEq]
  rw [tmod_eq_emod_of_nonneg hb.1 (by omega), emod_eq_mod]
  have hsub : localTimeToNanos t % 1000000000 = (t.nanosecond : Int) := by
    unfold localTimeToNanos; omega
  rw [hsub, tdiv_eq_ediv_of_nonneg (by omega) (by omega), ediv_eq_div]
  omega

/-- Exact integer semantics of `NativeTemporal.truncateTime` (`NativeTemporal.lean:327-336`). -/
def sqlTruncateTime (unit : String) (ns : Int) : Option Int :=
  let block := fun (size : Int) => some (Int.tdiv ns size * size)
  match unit.toLower with
  | "day" => some 0
  | "hour" => block Sql.NativeTemporal.nsHour
  | "minute" => block Sql.NativeTemporal.nsMinute
  | "second" => block Sql.NativeTemporal.nsSecond
  | "millisecond" => block 1000000
  | "microsecond" => block 1000
  | _ => none

/-- **Full agreement of `NativeTemporal.truncateTime` with `Temporal.truncateLocalTime`**
for every truncation unit `unit : String` and every valid `CypherLocalTime`. -/
theorem sqlTruncateTime_eq_truncateLocalTime (unit : String) {t : CypherLocalTime}
    (h : validLocalTime t = true) :
    sqlTruncateTime unit (localTimeToNanos t) = (truncateLocalTime unit t).map localTimeToNanos := by
  have hb := localTimeToNanos_bounds h
  rw [validLocalTime_iff] at h
  unfold sqlTruncateTime truncateLocalTime
  dsimp only
  generalize hu : unit.toLower = u
  split
  · simp [localTimeToNanos]
  · simp only [Option.map, Option.some.injEq, Sql.NativeTemporal.nsHour,
      Sql.NativeTemporal.nsMinute, Sql.NativeTemporal.nsSecond]
    rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
    unfold localTimeToNanos; dsimp only; omega
  · simp only [Option.map, Option.some.injEq, Sql.NativeTemporal.nsMinute,
      Sql.NativeTemporal.nsSecond]
    rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
    unfold localTimeToNanos; dsimp only; omega
  · simp only [Option.map, Option.some.injEq, Sql.NativeTemporal.nsSecond]
    rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
    unfold localTimeToNanos; dsimp only; omega
  · simp only [Option.map, Option.some.injEq]
    rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
    unfold localTimeToNanos; dsimp only; omega
  · simp only [Option.map, Option.some.injEq]
    rw [tdiv_eq_ediv_of_nonneg hb.1 (by omega), ediv_eq_div]
    unfold localTimeToNanos; dsimp only; omega
  · simp_all

/-- Exact integer semantics of the Euclidean-to-truncating sign adjustment in
`NativeTemporal.formatDuration` (`NativeTemporal.lean:397-398`). -/
def sqlFormatDurationSplit (s n : Int) : Int × Int :=
  if s < 0 ∧ n > 0 then (s + 1, n - Sql.NativeTemporal.nsSecond) else (s, n)

/-- On any normalized duration (`normDuration`), `NativeTemporal.formatDuration`'s
sign adjustment recovers the exact truncating-division pair `(tdiv, tmod)` used
by `Temporal.formatDuration`. -/
theorem sqlFormatDurationSplit_eq (m d s n : Int) :
    let u := normDuration m d s n
    let totalNanos := u.seconds * 1000000000 + u.nanoseconds
    sqlFormatDurationSplit u.seconds u.nanoseconds =
      (Int.tdiv totalNanos 1000000000, Int.tmod totalNanos 1000000000) := by
  dsimp only
  have hnb := normDuration_nanos_bounds m d s n
  generalize hus_def : (normDuration m d s n).seconds = us
  generalize hun_def : (normDuration m d s n).nanoseconds = un
  rw [hun_def] at hnb
  unfold sqlFormatDurationSplit Sql.NativeTemporal.nsSecond
  by_cases hneg : us < 0 ∧ un > 0
  · simp only [hneg, and_self, ↓reduceIte, Prod.mk.injEq]
    have hneg_tot : 0 ≤ -(us * 1000000000 + un) := by omega
    have htdiv_neg : Int.tdiv (-(us * 1000000000 + un)) 1000000000 = -(us + 1) := by
      rw [tdiv_eq_ediv_of_nonneg hneg_tot (by omega), ediv_eq_div]; omega
    have htmod_neg : Int.tmod (-(us * 1000000000 + un)) 1000000000 = 1000000000 - un := by
      rw [tmod_eq_emod_of_nonneg hneg_tot (by omega), emod_eq_mod]; omega
    have h1 := Int.neg_tdiv (us * 1000000000 + un) 1000000000
    have h2 := Int.neg_tmod (us * 1000000000 + un) 1000000000
    omega
  · simp only [hneg, ↓reduceIte, Prod.mk.injEq]
    by_cases hus : 0 ≤ us
    · have htot0 : 0 ≤ us * 1000000000 + un := by omega
      rw [tdiv_eq_ediv_of_nonneg htot0 (by omega), ediv_eq_div,
          tmod_eq_emod_of_nonneg htot0 (by omega), emod_eq_mod]
      omega
    · have hun0 : un = 0 := by omega
      have htot_eq : us * 1000000000 + un = us * 1000000000 := by omega
      rw [htot_eq, Int.mul_tdiv_cancel _ (by omega), Int.mul_tmod_left]
      exact ⟨rfl, hun0⟩

/-- `NativeTemporal.zones` is strictly sorted in lexicographic string order,
so `NativeTemporal.zoneId` preserves `Temporal.orderDateTime`'s zone ordering. -/
theorem zoneId_monotone :
    ∀ i j : Fin Sql.NativeTemporal.zones.length, i < j →
      compare (Sql.NativeTemporal.zones.get i) (Sql.NativeTemporal.zones.get j) = .lt := by
  decide

end CypherLean.Proof.TemporalLaws
