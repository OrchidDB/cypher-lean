import Lean.Data.Json

/-!
# openCypher 9 temporal types

Models the six temporal value types of openCypher 9:
* `Date` (proleptic Gregorian calendar date)
* `LocalTime` (time of day without timezone)
* `Time` (time of day with UTC offset in seconds)
* `LocalDateTime` (date + local time)
* `DateTime` (date + local time + UTC offset + optional zone name)
* `Duration` (4-component openCypher duration: months, days, seconds, nanoseconds)

All operations are total and structurally recursive so proofs can unfold them
directly.
-/

namespace CypherLean.Cypher

structure CypherDate where
  year : Int
  month : Nat
  day : Nat
  deriving DecidableEq, Repr, Inhabited

structure CypherLocalTime where
  hour : Nat
  minute : Nat
  second : Nat
  nanosecond : Nat
  deriving DecidableEq, Repr, Inhabited

structure CypherTime where
  localTime : CypherLocalTime
  offsetSeconds : Int
  deriving DecidableEq, Repr, Inhabited

structure CypherLocalDateTime where
  date : CypherDate
  time : CypherLocalTime
  deriving DecidableEq, Repr, Inhabited

structure CypherDateTime where
  date : CypherDate
  time : CypherLocalTime
  offsetSeconds : Int
  zone : Option String := none
  deriving DecidableEq, Repr, Inhabited

structure CypherDuration where
  months : Int
  days : Int
  seconds : Int
  nanoseconds : Int
  deriving DecidableEq, Repr, Inhabited

namespace Temporal

def isLeapYear (y : Int) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y : Int) (m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

def validDate (d : CypherDate) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

def validLocalTime (t : CypherLocalTime) : Bool :=
  t.hour < 24 && t.minute < 60 && t.second < 60 && t.nanosecond < 1000000000

def validOffset (off : Int) : Bool :=
  -64800 ≤ off && off ≤ 64800

/-- Civil date to days since 1970-01-01 (Howard Hinnant's algorithm). -/
def dateToEpochDays (d : CypherDate) : Int :=
  let y := if d.month ≤ 2 then d.year - 1 else d.year
  let era := (if y ≥ 0 then y else y - 399) / 400
  let yoe := y - era * 400
  let m : Int := d.month
  let doy := (153 * (m + (if m > 2 then -3 else 9)) + 2) / 5 + (d.day : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Days since 1970-01-01 to civil date (inverse of `dateToEpochDays`). -/
def epochDaysToDate (z : Int) : CypherDate :=
  let z' := z + 719468
  let era := (if z' ≥ 0 then z' else z' - 146096) / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := mp + (if mp < 10 then 3 else -9)
  let yFinal := if m ≤ 2 then y + 1 else y
  ⟨yFinal, m.toNat, d.toNat⟩

def localTimeToNanos (t : CypherLocalTime) : Int :=
  (((t.hour : Int) * 60 + t.minute) * 60 + t.second) * 1000000000 + t.nanosecond

def nanosToLocalTime (ns : Int) : CypherLocalTime :=
  let dayNanos : Int := 86400000000000
  let m := ((ns % dayNanos) + dayNanos) % dayNanos
  let totalSec := (m / 1000000000).toNat
  let nano := (m % 1000000000).toNat
  let sec := totalSec % 60
  let totalMin := totalSec / 60
  let min := totalMin % 60
  let hr := totalMin / 60
  ⟨hr, min, sec, nano⟩

/-- UTC epoch nanoseconds for a `DateTime`. -/
def dateTimeToEpochNanos (dt : CypherDateTime) : Int :=
  (dateToEpochDays dt.date * 86400 - dt.offsetSeconds) * 1000000000 + localTimeToNanos dt.time

/-- Normalized duration: seconds and nanoseconds share sign and `|nanos| < 10^9`. -/
def normDuration (months days seconds nanos : Int) : CypherDuration :=
  let totalNanos := seconds * 1000000000 + nanos
  let s := Int.tdiv totalNanos 1000000000
  let n := Int.tmod totalNanos 1000000000
  ⟨months, days, s, n⟩

/-- Day of week: 1 = Monday .. 7 = Sunday (ISO 8601). -/
def dayOfWeek (d : CypherDate) : Nat :=
  let dow := ((dateToEpochDays d + 3) % 7 + 7) % 7
  dow.toNat + 1

def ordinalDay (d : CypherDate) : Nat :=
  (dateToEpochDays d - dateToEpochDays ⟨d.year, 1, 1⟩).toNat + 1

def quarter (d : CypherDate) : Nat := (d.month - 1) / 3 + 1

def dayOfQuarter (d : CypherDate) : Nat :=
  let qm := (quarter d - 1) * 3 + 1
  (dateToEpochDays d - dateToEpochDays ⟨d.year, qm, 1⟩).toNat + 1

/-! ## Comparisons & Ordering -/

def cmpDate (a b : CypherDate) : Ordering :=
  (compare a.year b.year).then ((compare a.month b.month).then (compare a.day b.day))

def cmpLocalTime (a b : CypherLocalTime) : Ordering :=
  compare (localTimeToNanos a) (localTimeToNanos b)

def cmpTime (a b : CypherTime) : Ordering :=
  let ua := localTimeToNanos a.localTime - a.offsetSeconds * 1000000000
  let ub := localTimeToNanos b.localTime - b.offsetSeconds * 1000000000
  compare ua ub

def orderTime (a b : CypherTime) : Ordering :=
  (cmpTime a b).then (compare a.offsetSeconds b.offsetSeconds)

def cmpLocalDateTime (a b : CypherLocalDateTime) : Ordering :=
  (cmpDate a.date b.date).then (cmpLocalTime a.time b.time)

def cmpDateTime (a b : CypherDateTime) : Ordering :=
  compare (dateTimeToEpochNanos a) (dateTimeToEpochNanos b)

def orderDateTime (a b : CypherDateTime) : Ordering :=
  (cmpDateTime a b).then (compare a.offsetSeconds b.offsetSeconds)

def orderDuration (a b : CypherDuration) : Ordering :=
  (compare a.months b.months).then
    ((compare a.days b.days).then
      ((compare a.seconds b.seconds).then (compare a.nanoseconds b.nanoseconds)))

/-! ## Arithmetic -/

def addMonthsToDate (d : CypherDate) (m : Int) : CypherDate :=
  let totalMonths := d.year * 12 + (d.month : Int) - 1 + m
  let y := Int.ediv totalMonths 12
  let mo := (Int.emod totalMonths 12).toNat + 1
  let maxDay := daysInMonth y mo
  ⟨y, mo, min d.day maxDay⟩

def addDurationDate (d : CypherDate) (dur : CypherDuration) : CypherDate :=
  let d1 := addMonthsToDate d dur.months
  epochDaysToDate (dateToEpochDays d1 + dur.days)

def subDurationDate (d : CypherDate) (dur : CypherDuration) : CypherDate :=
  addDurationDate d ⟨-dur.months, -dur.days, -dur.seconds, -dur.nanoseconds⟩

def addDurationLocalTime (t : CypherLocalTime) (dur : CypherDuration) : CypherLocalTime :=
  nanosToLocalTime (localTimeToNanos t + dur.seconds * 1000000000 + dur.nanoseconds)

def subDurationLocalTime (t : CypherLocalTime) (dur : CypherDuration) : CypherLocalTime :=
  nanosToLocalTime (localTimeToNanos t - dur.seconds * 1000000000 - dur.nanoseconds)

def addDurationTime (t : CypherTime) (dur : CypherDuration) : CypherTime :=
  ⟨addDurationLocalTime t.localTime dur, t.offsetSeconds⟩

def subDurationTime (t : CypherTime) (dur : CypherDuration) : CypherTime :=
  ⟨subDurationLocalTime t.localTime dur, t.offsetSeconds⟩

def addDurationLocalDateTime (dt : CypherLocalDateTime) (dur : CypherDuration) : CypherLocalDateTime :=
  let d1 := addMonthsToDate dt.date dur.months
  let totalNanos := localTimeToNanos dt.time + dur.seconds * 1000000000 + dur.nanoseconds
  let dayNanos : Int := 86400000000000
  let extraDays := Int.ediv totalNanos dayNanos
  let remNanos := Int.emod totalNanos dayNanos
  let d2 := epochDaysToDate (dateToEpochDays d1 + dur.days + extraDays)
  ⟨d2, nanosToLocalTime remNanos⟩

def subDurationLocalDateTime (dt : CypherLocalDateTime) (dur : CypherDuration) : CypherLocalDateTime :=
  addDurationLocalDateTime dt ⟨-dur.months, -dur.days, -dur.seconds, -dur.nanoseconds⟩

def addDurationDateTime (dt : CypherDateTime) (dur : CypherDuration) : CypherDateTime :=
  let ldt := addDurationLocalDateTime ⟨dt.date, dt.time⟩ dur
  ⟨ldt.date, ldt.time, dt.offsetSeconds, dt.zone⟩

def subDurationDateTime (dt : CypherDateTime) (dur : CypherDuration) : CypherDateTime :=
  addDurationDateTime dt ⟨-dur.months, -dur.days, -dur.seconds, -dur.nanoseconds⟩

def addDuration (a b : CypherDuration) : CypherDuration :=
  normDuration (a.months + b.months) (a.days + b.days) (a.seconds + b.seconds) (a.nanoseconds + b.nanoseconds)

def subDuration (a b : CypherDuration) : CypherDuration :=
  normDuration (a.months - b.months) (a.days - b.days) (a.seconds - b.seconds) (a.nanoseconds - b.nanoseconds)

def mulDurationInt (d : CypherDuration) (k : Int) : CypherDuration :=
  normDuration (d.months * k) (d.days * k) (d.seconds * k) (d.nanoseconds * k)

/-! ## Formatting (ISO 8601) -/

def padNat (w : Nat) (n : Nat) : String :=
  let s := toString n
  if s.length < w then String.mk (List.replicate (w - s.length) '0') ++ s else s

def formatYear (y : Int) : String :=
  if y < 0 then "-" ++ padNat 4 y.natAbs else padNat 4 y.natAbs

def formatDate (d : CypherDate) : String :=
  s!"{formatYear d.year}-{padNat 2 d.month}-{padNat 2 d.day}"

def formatLocalTime (t : CypherLocalTime) : String :=
  let base := s!"{padNat 2 t.hour}:{padNat 2 t.minute}:{padNat 2 t.second}"
  if t.nanosecond == 0 then base
  else
    let frac := padNat 9 t.nanosecond
    let trimmed := String.mk (frac.toList.reverse.dropWhile (· == '0')).reverse
    s!"{base}.{trimmed}"

def formatOffset (off : Int) : String :=
  if off == 0 then "Z"
  else
    let sign := if off < 0 then "-" else "+"
    let a := off.natAbs
    let h := a / 3600
    let m := (a % 3600) / 60
    let s := a % 60
    if s == 0 then s!"{sign}{padNat 2 h}:{padNat 2 m}"
    else s!"{sign}{padNat 2 h}:{padNat 2 m}:{padNat 2 s}"

def formatTime (t : CypherTime) : String :=
  formatLocalTime t.localTime ++ formatOffset t.offsetSeconds

def formatLocalDateTime (dt : CypherLocalDateTime) : String :=
  formatDate dt.date ++ "T" ++ formatLocalTime dt.time

def formatDateTime (dt : CypherDateTime) : String :=
  let base := formatDate dt.date ++ "T" ++ formatLocalTime dt.time ++ formatOffset dt.offsetSeconds
  match dt.zone with
  | some z => s!"{base}[{z}]"
  | none => base

def formatDuration (d : CypherDuration) : String :=
  let mPart := if d.months != 0 then s!"{d.months}M" else ""
  let dPart := if d.days != 0 then s!"{d.days}D" else ""
  let tPart :=
    if d.seconds == 0 && d.nanoseconds == 0 then ""
    else if d.nanoseconds == 0 then s!"T{d.seconds}S"
    else
      let neg := d.seconds < 0 || d.nanoseconds < 0
      let sign := if neg then "-" else ""
      let frac := padNat 9 d.nanoseconds.natAbs
      let trimmed := String.mk (frac.toList.reverse.dropWhile (· == '0')).reverse
      s!"T{sign}{d.seconds.natAbs}.{trimmed}S"
  let body := mPart ++ dPart ++ tPart
  if body.isEmpty then "PT0S" else "P" ++ body

/-! ## ISO 8601 Parsing -/

def parseDateStr (s : String) : Option CypherDate :=
  let parts := s.splitOn "-"
  match parts with
  | [ys, ms, ds] => do
    let y ← ys.toInt?
    let m ← ms.toNat?
    let d ← ds.toNat?
    let dt : CypherDate := ⟨y, m, d⟩
    if validDate dt then some dt else none
  | [ys, ms] => do
    let y ← ys.toInt?
    let m ← ms.toNat?
    let dt : CypherDate := ⟨y, m, 1⟩
    if validDate dt then some dt else none
  | [ys] => do
    let y ← ys.toInt?
    some ⟨y, 1, 1⟩
  | _ => none

def parseFracNanos (frac : String) : Option Nat := do
  if frac.isEmpty || frac.length > 9 then none
  else
    let n ← frac.toNat?
    let scale := 10 ^ (9 - frac.length)
    some (n * scale)

def parseLocalTimeStr (s : String) : Option CypherLocalTime :=
  let (main, nanoStr) := match s.splitOn "." with
    | [m] => (m, none)
    | [m, f] => (m, some f)
    | _ => ("", none)
  match main.splitOn ":" with
  | [hs, ms, ss] => do
    let h ← hs.toNat?
    let m ← ms.toNat?
    let sec ← ss.toNat?
    let ns ← match nanoStr with | some f => parseFracNanos f | none => some 0
    let t : CypherLocalTime := ⟨h, m, sec, ns⟩
    if validLocalTime t then some t else none
  | [hs, ms] => do
    let h ← hs.toNat?
    let m ← ms.toNat?
    let t : CypherLocalTime := ⟨h, m, 0, 0⟩
    if validLocalTime t then some t else none
  | [hs] => do
    let h ← hs.toNat?
    let t : CypherLocalTime := ⟨h, 0, 0, 0⟩
    if validLocalTime t then some t else none
  | _ => none

def parseOffsetStr (s : String) : Option Int :=
  if s == "Z" || s == "z" then some 0
  else
    let sign : Option Int :=
      if s.startsWith "+" then some 1
      else if s.startsWith "-" then some (-1)
      else none
    match sign with
    | none => none
    | some sgn =>
      let rest := s.drop 1
      match rest.splitOn ":" with
      | [hs, ms] => do
        let h ← hs.toNat?
        let m ← ms.toNat?
        let off := sgn * ((h : Int) * 3600 + (m : Int) * 60)
        if validOffset off then some off else none
      | [hs, ms, ss] => do
        let h ← hs.toNat?
        let m ← ms.toNat?
        let sec ← ss.toNat?
        let off := sgn * ((h : Int) * 3600 + (m : Int) * 60 + sec)
        if validOffset off then some off else none
      | [hs] => do
        let h ← hs.toNat?
        let off := sgn * ((h : Int) * 3600)
        if validOffset off then some off else none
      | _ => none

def splitTimeOffset (s : String) : Option (String × String) :=
  if s.endsWith "Z" || s.endsWith "z" then
    some (s.dropRight 1, "Z")
  else
    match s.splitOn "+" with
    | [t, o] => some (t, "+" ++ o)
    | _ =>
      match s.splitOn "-" with
      | [t, o] => some (t, "-" ++ o)
      | _ => none

def parseTimeStr (s : String) : Option CypherTime := do
  let (ts, os) ← splitTimeOffset s
  let lt ← parseLocalTimeStr ts
  let off ← parseOffsetStr os
  some ⟨lt, off⟩

def parseLocalDateTimeStr (s : String) : Option CypherLocalDateTime :=
  match s.splitOn "T" with
  | [ds, ts] => do
    let d ← parseDateStr ds
    let t ← parseLocalTimeStr ts
    some ⟨d, t⟩
  | _ => none

def parseDateTimeStr (s : String) : Option CypherDateTime :=
  let (core, zone) := match s.splitOn "[" with
    | [c, z] => if z.endsWith "]" then (c, some (z.dropRight 1)) else (c, none)
    | _ => (s, none)
  match core.splitOn "T" with
  | [ds, ts] => do
    let d ← parseDateStr ds
    let t ← parseTimeStr ts
    some ⟨d, t.localTime, t.offsetSeconds, zone⟩
  | _ => none

/-- Parse ISO-8601 duration strings like `P1Y2M3DT4H5M6.5S`. -/
def parseDurationParts (inTime : Bool) (cs : List Char) (numBuf : List Char)
    (months days seconds nanos : Int) : Option CypherDuration :=
  match cs with
  | [] => if numBuf.isEmpty then some (normDuration months days seconds nanos) else none
  | 'T' :: rest =>
    if numBuf.isEmpty && !inTime then parseDurationParts true rest [] months days seconds nanos
    else none
  | c :: rest =>
    if c.isDigit || c == '-' || c == '.' then
      parseDurationParts inTime rest (numBuf ++ [c]) months days seconds nanos
    else
      let numStr := String.mk numBuf
      if !inTime then
        match numStr.toInt?, c with
        | some v, 'Y' => parseDurationParts false rest [] (months + v * 12) days seconds nanos
        | some v, 'M' => parseDurationParts false rest [] (months + v) days seconds nanos
        | some v, 'W' => parseDurationParts false rest [] months (days + v * 7) seconds nanos
        | some v, 'D' => parseDurationParts false rest [] months (days + v) seconds nanos
        | _, _ => none
      else
        match c with
        | 'H' => match numStr.toInt? with
          | some v => parseDurationParts true rest [] months days (seconds + v * 3600) nanos
          | none => none
        | 'M' => match numStr.toInt? with
          | some v => parseDurationParts true rest [] months days (seconds + v * 60) nanos
          | none => none
        | 'S' =>
          match numStr.splitOn "." with
          | [whole] => match whole.toInt? with
            | some v => parseDurationParts true rest [] months days (seconds + v) nanos
            | none => none
          | [whole, frac] => do
            let v ← whole.toInt?
            let fn ← parseFracNanos frac
            let fnSigned : Int := if whole.startsWith "-" then -(fn : Int) else (fn : Int)
            parseDurationParts true rest [] months days (seconds + v) (nanos + fnSigned)
          | _ => none
        | _ => none

def parseDurationStr (s : String) : Option CypherDuration :=
  if s.startsWith "P" then
    parseDurationParts false (s.drop 1).toList [] 0 0 0 0
  else if s.startsWith "-P" then
    (parseDurationParts false (s.drop 2).toList [] 0 0 0 0).map fun d =>
      ⟨-d.months, -d.days, -d.seconds, -d.nanoseconds⟩
  else none

end Temporal

end CypherLean.Cypher
