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

All operations are total so proofs can unfold them directly.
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

def daysInYear (y : Int) : Nat :=
  if isLeapYear y then 366 else 365

def daysInMonth (y : Int) (m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

def daysInQuarter (y : Int) (q : Nat) : Nat :=
  match q with
  | 1 => daysInMonth y 1 + daysInMonth y 2 + daysInMonth y 3
  | 2 => 91
  | 3 => 92
  | 4 => 92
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
  let era := Int.ediv y 400
  let yoe := y - era * 400
  let m : Int := d.month
  let doy := (153 * (m + (if m > 2 then -3 else 9)) + 2) / 5 + (d.day : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Days since 1970-01-01 to civil date (inverse of `dateToEpochDays`). -/
def epochDaysToDate (z : Int) : CypherDate :=
  let z' := z + 719468
  let era := Int.ediv z' 146097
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

def dateTimeToEpochSeconds (dt : CypherDateTime) : Int :=
  dateToEpochDays dt.date * 86400 - dt.offsetSeconds +
    ((dt.time.hour : Int) * 3600 + (dt.time.minute : Int) * 60 + dt.time.second)

def dateTimeToEpochMillis (dt : CypherDateTime) : Int :=
  dateTimeToEpochSeconds dt * 1000 + (dt.time.nanosecond / 1000000 : Nat)

/-- Normalized duration (matching openCypher 9 / java.time): `seconds` is floored
(Euclidean division) and `nanoseconds` is in `0..999_999_999`. -/
def normDuration (months days seconds nanos : Int) : CypherDuration :=
  let totalNanos := seconds * 1000000000 + nanos
  let s := Int.ediv totalNanos 1000000000
  let n := Int.emod totalNanos 1000000000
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

/-- Monday of ISO week 1 for year `y` (the week containing Jan 4). -/
def isoWeek1Monday (y : Int) : Int :=
  let jan4 : CypherDate := ⟨y, 1, 4⟩
  dateToEpochDays jan4 - (dayOfWeek jan4 - 1 : Nat)

/-- Number of ISO weeks in year `y` (52 or 53). -/
def isoWeeksInYear (y : Int) : Nat :=
  ((isoWeek1Monday (y + 1) - isoWeek1Monday y) / 7).toNat

/-- ISO week-based year and week number (1..53). -/
def isoWeekYearAndWeek (d : CypherDate) : Int × Nat :=
  let ep := dateToEpochDays d
  let w1 := isoWeek1Monday d.year
  if ep < w1 then
    let wy := d.year - 1
    let pw1 := isoWeek1Monday wy
    (wy, ((ep - pw1) / 7).toNat + 1)
  else
    let nw1 := isoWeek1Monday (d.year + 1)
    if ep ≥ nw1 then
      (d.year + 1, 1)
    else
      (d.year, ((ep - w1) / 7).toNat + 1)

def weekYear (d : CypherDate) : Int := (isoWeekYearAndWeek d).1
def week (d : CypherDate) : Nat := (isoWeekYearAndWeek d).2

def fromIsoWeekDate (wy : Int) (w : Nat) (dow : Nat) : Option CypherDate :=
  if 1 ≤ w && w ≤ isoWeeksInYear wy && 1 ≤ dow && dow ≤ 7 then
    some (epochDaysToDate (isoWeek1Monday wy + (w - 1 : Nat) * 7 + (dow - 1 : Nat)))
  else none

def fromQuarterDate (y : Int) (q : Nat) (doq : Nat) : Option CypherDate :=
  if 1 ≤ q && q ≤ 4 && 1 ≤ doq && doq ≤ daysInQuarter y q then
    let qm := (q - 1) * 3 + 1
    some (epochDaysToDate (dateToEpochDays ⟨y, qm, 1⟩ + (doq - 1 : Nat)))
  else none

def fromOrdinalDate (y : Int) (ord : Nat) : Option CypherDate :=
  if 1 ≤ ord && ord ≤ daysInYear y then
    some (epochDaysToDate (dateToEpochDays ⟨y, 1, 1⟩ + (ord - 1 : Nat)))
  else none

/-! ## IANA Timezone Offsets (openCypher TCK zones + UTC/GMT) -/

/-- Last Sunday of month `m` in year `y`. -/
def lastSundayOf (y : Int) (m : Nat) : Nat :=
  let last := daysInMonth y m
  let dow := dayOfWeek ⟨y, m, last⟩ -- 1=Mon..7=Sun
  last - (dow % 7)

/-- `nth` Sunday of month `m` in year `y` (1-indexed). -/
def nthSundayOf (y : Int) (m : Nat) (nth : Nat) : Nat :=
  let dow1 := dayOfWeek ⟨y, m, 1⟩
  let firstSun := if dow1 == 7 then 1 else 8 - dow1
  firstSun + (nth - 1) * 7

/-- Compute UTC offset in seconds for known IANA timezone names at a local date/time. -/
def ianaOffsetSeconds (zone : String) (d : CypherDate) (t : CypherLocalTime) : Option Int :=
  match zone with
  | "UTC" | "Etc/UTC" | "GMT" | "Etc/GMT" | "Z" => some 0
  | "Pacific/Honolulu" => some (-36000) -- UTC-10 year-round (no DST since 1947)
  | "Australia/Eucla" => some 31500     -- UTC+08:45 year-round
  | "Europe/Stockholm" =>
    if d.year < 1879 then some 3208 -- Stockholm LMT (+00:53:28) before 1879-01-01
    else if d.year < 1980 then some 3600
    else
      -- EU DST: 1980-1995 ended last Sun Sep; 1996+ ends last Sun Oct
      let endMonth := if d.year ≥ 1996 then 10 else 9
      let isDst :=
        if d.month < 3 || d.month > endMonth then false
        else if d.month > 3 && d.month < endMonth then true
        else if d.month == 3 then
          let s := lastSundayOf d.year 3
          d.day > s || (d.day == s && t.hour ≥ 2)
        else
          let s := lastSundayOf d.year endMonth
          d.day < s || (d.day == s && t.hour < 3)
      some (if isDst then 7200 else 3600)
  | "Europe/London" =>
    let isDst :=
      if d.month < 3 || d.month > 10 then false
      else if d.month > 3 && d.month < 10 then true
      else if d.month == 3 then
        let s := lastSundayOf d.year 3
        d.day > s || (d.day == s && t.hour ≥ 1)
      else
        let s := lastSundayOf d.year 10
        d.day < s || (d.day == s && t.hour < 2)
    some (if isDst then 3600 else 0)
  | "America/New_York" =>
    -- US DST: since 2007 2nd Sun Mar -> 1st Sun Nov; 1987-2006 1st Sun Apr -> last Sun Oct; 1967-1986 last Sun Apr -> last Sun Oct
    let (sm, sd, em, ed) :=
      if d.year ≥ 2007 then (3, nthSundayOf d.year 3 2, 11, nthSundayOf d.year 11 1)
      else if d.year ≥ 1987 then (4, nthSundayOf d.year 4 1, 10, lastSundayOf d.year 10)
      else (4, lastSundayOf d.year 4, 10, lastSundayOf d.year 10)
    let isDst :=
      if d.month < sm || d.month > em then false
      else if d.month > sm && d.month < em then true
      else if d.month == sm then d.day > sd || (d.day == sd && t.hour ≥ 2)
      else d.day < ed || (d.day == ed && t.hour < 2)
    some (if isDst then -14400 else -18000)
  | _ => none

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
  (cmpDateTime a b).then
    ((compare a.offsetSeconds b.offsetSeconds).then
      (compare (a.zone.getD "") (b.zone.getD "")))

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
  let totalNanos := dur.seconds * 1000000000 + dur.nanoseconds
  let extraDays := Int.tdiv totalNanos 86400000000000
  epochDaysToDate (dateToEpochDays d1 + dur.days + extraDays)

def subDurationDate (d : CypherDate) (dur : CypherDuration) : CypherDate :=
  addDurationDate d (normDuration (-dur.months) (-dur.days) (-dur.seconds) (-dur.nanoseconds))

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
  let d1 := addMonthsToDate dt.date dur.months
  let d2 := epochDaysToDate (dateToEpochDays d1 + dur.days)
  -- For zoned DateTime, calendar addition keeps local wall time and adjusts offset if DST changed,
  -- then time-component addition operates on the instant.
  let off1 := match dt.zone with
    | some z => (ianaOffsetSeconds z d2 dt.time).getD dt.offsetSeconds
    | none => dt.offsetSeconds
  let baseNanos := (dateToEpochDays d2 * 86400 - off1) * 1000000000 + localTimeToNanos dt.time
  let targetNanos := baseNanos + dur.seconds * 1000000000 + dur.nanoseconds
  let dayNanos : Int := 86400000000000
  let localNanos := targetNanos + off1 * 1000000000
  let epDays := Int.ediv localNanos dayNanos
  let remNanos := Int.emod localNanos dayNanos
  let df := epochDaysToDate epDays
  let tf := nanosToLocalTime remNanos
  match dt.zone with
  | some z =>
    let off2 := (ianaOffsetSeconds z df tf).getD off1
    if off2 == off1 then ⟨df, tf, off2, some z⟩
    else
      let ln2 := targetNanos + off2 * 1000000000
      ⟨epochDaysToDate (Int.ediv ln2 dayNanos), nanosToLocalTime (Int.emod ln2 dayNanos), off2, some z⟩
  | none => ⟨df, tf, off1, none⟩

def subDurationDateTime (dt : CypherDateTime) (dur : CypherDuration) : CypherDateTime :=
  addDurationDateTime dt ⟨-dur.months, -dur.days, -dur.seconds, -dur.nanoseconds⟩

def addDuration (a b : CypherDuration) : CypherDuration :=
  normDuration (a.months + b.months) (a.days + b.days) (a.seconds + b.seconds) (a.nanoseconds + b.nanoseconds)

def subDuration (a b : CypherDuration) : CypherDuration :=
  normDuration (a.months - b.months) (a.days - b.days) (a.seconds - b.seconds) (a.nanoseconds - b.nanoseconds)

def mulDurationInt (d : CypherDuration) (k : Int) : CypherDuration :=
  normDuration (d.months * k) (d.days * k) (d.seconds * k) (d.nanoseconds * k)

/-- Approximate duration scaling by float (openCypher 9 rules: 30.436875 days/month). -/
def scaleDurationFloat (d : CypherDuration) (f : Float) : CypherDuration :=
  let mf := Float.ofInt d.months * f
  let mi := mf.toInt64.toInt
  let mFrac := mf - Float.ofInt mi
  let df := Float.ofInt d.days * f + mFrac * 30.436875
  let di := df.toInt64.toInt
  let dFrac := df - Float.ofInt di
  let totalSecF := (Float.ofInt d.seconds + Float.ofInt d.nanoseconds / 1e9) * f + dFrac * 86400.0
  let totalNanos := (totalSecF * 1e9).toInt64.toInt
  normDuration mi di 0 totalNanos

/-! ## Formatting (ISO 8601 / openCypher 9) -/

def padNat (w : Nat) (n : Nat) : String :=
  let s := toString n
  if s.length < w then String.mk (List.replicate (w - s.length) '0') ++ s else s

def formatYear (y : Int) : String :=
  if y < 0 then "-" ++ padNat 4 y.natAbs
  else if y > 9999 then "+" ++ toString y.natAbs
  else padNat 4 y.natAbs

def formatDate (d : CypherDate) : String :=
  s!"{formatYear d.year}-{padNat 2 d.month}-{padNat 2 d.day}"

def formatLocalTime (t : CypherLocalTime) : String :=
  if t.second == 0 && t.nanosecond == 0 then
    s!"{padNat 2 t.hour}:{padNat 2 t.minute}"
  else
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
  let y := Int.tdiv d.months 12
  let mo := Int.tmod d.months 12
  let yPart := if y != 0 then s!"{y}Y" else ""
  let mPart := if mo != 0 then s!"{mo}M" else ""
  let dPart := if d.days != 0 then s!"{d.days}D" else ""
  let totalNanos := d.seconds * 1000000000 + d.nanoseconds
  let tSec := Int.tdiv totalNanos 1000000000
  let tNano := Int.tmod totalNanos 1000000000
  let h := Int.tdiv tSec 3600
  let remAfterH := Int.tmod tSec 3600
  let mi := Int.tdiv remAfterH 60
  let s := Int.tmod remAfterH 60
  let hPart := if h != 0 then s!"{h}H" else ""
  let miPart := if mi != 0 then s!"{mi}M" else ""
  let sPart :=
    if s == 0 && tNano == 0 then ""
    else if tNano == 0 then s!"{s}S"
    else
      let neg := totalNanos < 0
      let sign := if neg then "-" else ""
      let frac := padNat 9 tNano.natAbs
      let trimmed := String.mk (frac.toList.reverse.dropWhile (· == '0')).reverse
      s!"{sign}{s.natAbs}.{trimmed}S"
  let timeBody := hPart ++ miPart ++ sPart
  let tPart := if timeBody.isEmpty then "" else "T" ++ timeBody
  let body := yPart ++ mPart ++ dPart ++ tPart
  if body.isEmpty then "PT0S" else "P" ++ body

/-! ## ISO 8601 Parsing -/

def allDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

def parseYearStr (s : String) : Option Int :=
  if s.startsWith "+" then
    let rest := s.drop 1
    if rest.length ≥ 4 && allDigits rest then rest.toNat?.map Int.ofNat else none
  else if s.startsWith "-" then
    let rest := s.drop 1
    if rest.length ≥ 4 && allDigits rest then rest.toNat?.map (fun n => -(n : Int)) else none
  else
    if s.length == 4 && allDigits s then s.toNat?.map Int.ofNat else none

/-- Parse ISO-8601 date strings (extended, basic/compact, week, quarter, ordinal). -/
def parseDateStr (s : String) : Option CypherDate :=
  let (sign, body) : Int × String :=
    if s.startsWith "-" then (-1, s.drop 1)
    else if s.startsWith "+" then (1, s.drop 1)
    else (1, s)
  -- Check for Week (`W`) or Quarter (`Q`) anywhere in `body`
  if body.contains 'W' || body.contains 'w' then
    let up := body.toUpper
    match up.splitOn "W" with
    | [yPart, wRest] => do
      let ys := if yPart.endsWith "-" then yPart.dropRight 1 else yPart
      if !(ys.length ≥ 4 && allDigits ys) then none
      let y := sign * (← ys.toNat?)
      let hadDash := yPart.endsWith "-"
      if hadDash then
        match wRest.splitOn "-" with
        | [ws, ds] => do
          if !(ws.length == 2 && ds.length == 1 && allDigits ws && allDigits ds) then none
          fromIsoWeekDate y (← ws.toNat?) (← ds.toNat?)
        | [ws] => do
          if !(ws.length == 2 && allDigits ws) then none
          fromIsoWeekDate y (← ws.toNat?) 1
        | _ => none
      else
        if wRest.length == 3 && allDigits wRest then do
          fromIsoWeekDate y (← (wRest.take 2).toNat?) (← (wRest.drop 2).toNat?)
        else if wRest.length == 2 && allDigits wRest then do
          fromIsoWeekDate y (← wRest.toNat?) 1
        else none
    | _ => none
  else if body.contains 'Q' || body.contains 'q' then
    let up := body.toUpper
    match up.splitOn "Q" with
    | [yPart, qRest] => do
      let ys := if yPart.endsWith "-" then yPart.dropRight 1 else yPart
      if !(ys.length ≥ 4 && allDigits ys) then none
      let y := sign * (← ys.toNat?)
      let hadDash := yPart.endsWith "-"
      if hadDash then
        match qRest.splitOn "-" with
        | [qs, ds] => do
          if !(qs.length == 1 && ds.length == 2 && allDigits qs && allDigits ds) then none
          fromQuarterDate y (← qs.toNat?) (← ds.toNat?)
        | [qs] => do
          if !(qs.length == 1 && allDigits qs) then none
          fromQuarterDate y (← qs.toNat?) 1
        | _ => none
      else
        if qRest.length == 3 && allDigits qRest then do
          fromQuarterDate y (← (qRest.take 1).toNat?) (← (qRest.drop 1).toNat?)
        else if qRest.length == 1 && allDigits qRest then do
          fromQuarterDate y (← qRest.toNat?) 1
        else none
    | _ => none
  else
    match body.splitOn "-" with
    | [ys, ms, ds] => do
      if !(ys.length ≥ 4 && allDigits ys && (ms.length == 1 || ms.length == 2) && allDigits ms &&
           (ds.length == 1 || ds.length == 2) && allDigits ds) then none
      let y := sign * (← ys.toNat?)
      let dt : CypherDate := ⟨y, ← ms.toNat?, ← ds.toNat?⟩
      if validDate dt then some dt else none
    | [ys, rest] => do
      if !(ys.length ≥ 4 && allDigits ys && allDigits rest) then none
      let y := sign * (← ys.toNat?)
      if rest.length == 3 then
        fromOrdinalDate y (← rest.toNat?)
      else if rest.length == 1 || rest.length == 2 then
        let dt : CypherDate := ⟨y, ← rest.toNat?, 1⟩
        if validDate dt then some dt else none
      else none
    | [only] => do
      if !allDigits only then none
      if only.length == 4 then
        some ⟨sign * (← only.toNat?), 1, 1⟩
      else if only.length == 6 then
        let y := sign * (← (only.take 4).toNat?)
        let dt : CypherDate := ⟨y, ← (only.drop 4).toNat?, 1⟩
        if validDate dt then some dt else none
      else if only.length == 7 then
        let y := sign * (← (only.take 4).toNat?)
        fromOrdinalDate y (← (only.drop 4).toNat?)
      else if only.length == 8 then
        let y := sign * (← (only.take 4).toNat?)
        let mo ← ((only.drop 4).take 2).toNat?
        let d ← (only.drop 6).toNat?
        let dt : CypherDate := ⟨y, mo, d⟩
        if validDate dt then some dt else none
      else if sign == -1 || s.startsWith "+" then
        if only.length ≥ 4 then some ⟨sign * (← only.toNat?), 1, 1⟩ else none
      else none
    | _ => none

def parseFracNanos (frac : String) : Option Nat := do
  if frac.isEmpty || frac.length > 9 || !allDigits frac then none
  else
    let n ← frac.toNat?
    let scale := 10 ^ (9 - frac.length)
    some (n * scale)

/-- Parse fractional part of a float-like decimal string (using `.` or `,`) scaled by `unitNanos`. -/
def parseFracScaled (frac : String) (unitNanos : Int) : Option Int := do
  if frac.isEmpty || !allDigits frac then none
  else
    let n ← frac.toNat?
    let denom : Int := (10 ^ frac.length : Nat)
    some ((n : Int) * unitNanos / denom)

def parseLocalTimeStr (s : String) : Option CypherLocalTime :=
  let s := if s.startsWith "T" || s.startsWith "t" then s.drop 1 else s
  let sNorm := s.replace "," "."
  let (main, nanoStr) := match sNorm.splitOn "." with
    | [m] => (m, none)
    | [m, f] => (m, some f)
    | _ => ("", none)
  if main.contains ':' then
    match main.splitOn ":" with
    | [hs, ms, ss] => do
      if !(hs.length == 2 && ms.length == 2 && ss.length == 2 && allDigits hs && allDigits ms && allDigits ss) then none
      let h ← hs.toNat?; let m ← ms.toNat?; let sec ← ss.toNat?
      let ns ← match nanoStr with | some f => parseFracNanos f | none => some 0
      let t : CypherLocalTime := ⟨h, m, sec, ns⟩
      if validLocalTime t then some t else none
    | [hs, ms] => do
      if !(hs.length == 2 && ms.length == 2 && allDigits hs && allDigits ms) then none
      let h ← hs.toNat?; let m ← ms.toNat?
      let extraNanos ← match nanoStr with | some f => parseFracScaled f 60000000000 | none => some 0
      let base : CypherLocalTime := ⟨h, m, 0, 0⟩
      if !validLocalTime base then none
      else
        let sec := (extraNanos / 1000000000).toNat
        let ns := (extraNanos % 1000000000).toNat
        let t : CypherLocalTime := ⟨h, m, sec, ns⟩
        if validLocalTime t then some t else none
    | _ => none
  else
    if !allDigits main then none
    else if main.length == 6 then do
      let h ← (main.take 2).toNat?
      let m ← ((main.drop 2).take 2).toNat?
      let sec ← (main.drop 4).toNat?
      let ns ← match nanoStr with | some f => parseFracNanos f | none => some 0
      let t : CypherLocalTime := ⟨h, m, sec, ns⟩
      if validLocalTime t then some t else none
    else if main.length == 4 then do
      let h ← (main.take 2).toNat?
      let m ← (main.drop 2).toNat?
      let extraNanos ← match nanoStr with | some f => parseFracScaled f 60000000000 | none => some 0
      let base : CypherLocalTime := ⟨h, m, 0, 0⟩
      if !validLocalTime base then none
      else
        let sec := (extraNanos / 1000000000).toNat
        let ns := (extraNanos % 1000000000).toNat
        let t : CypherLocalTime := ⟨h, m, sec, ns⟩
        if validLocalTime t then some t else none
    else if main.length == 2 then do
      let h ← main.toNat?
      let extraNanos ← match nanoStr with | some f => parseFracScaled f 3600000000000 | none => some 0
      if h ≥ 24 then none
      else
        let totalSec := (extraNanos / 1000000000).toNat
        let ns := (extraNanos % 1000000000).toNat
        let m := totalSec / 60
        let sec := totalSec % 60
        let t : CypherLocalTime := ⟨h, m, sec, ns⟩
        if validLocalTime t then some t else none
    else none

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
      if rest.contains ':' then
        match rest.splitOn ":" with
        | [hs, ms] => do
          if !(hs.length == 2 && ms.length == 2 && allDigits hs && allDigits ms) then none
          let h ← hs.toNat?; let m ← ms.toNat?
          if m ≥ 60 then none
          let off := sgn * ((h : Int) * 3600 + (m : Int) * 60)
          if validOffset off then some off else none
        | [hs, ms, ss] => do
          if !(hs.length == 2 && ms.length == 2 && ss.length == 2 && allDigits hs && allDigits ms && allDigits ss) then none
          let h ← hs.toNat?; let m ← ms.toNat?; let sec ← ss.toNat?
          if m ≥ 60 || sec ≥ 60 then none
          let off := sgn * ((h : Int) * 3600 + (m : Int) * 60 + sec)
          if validOffset off then some off else none
        | _ => none
      else if !allDigits rest then none
      else if rest.length == 2 then do
        let h ← rest.toNat?
        let off := sgn * ((h : Int) * 3600)
        if validOffset off then some off else none
      else if rest.length == 4 then do
        let h ← (rest.take 2).toNat?; let m ← (rest.drop 2).toNat?
        if m ≥ 60 then none
        let off := sgn * ((h : Int) * 3600 + (m : Int) * 60)
        if validOffset off then some off else none
      else if rest.length == 6 then do
        let h ← (rest.take 2).toNat?; let m ← ((rest.drop 2).take 2).toNat?; let sec ← (rest.drop 4).toNat?
        if m ≥ 60 || sec ≥ 60 then none
        let off := sgn * ((h : Int) * 3600 + (m : Int) * 60 + sec)
        if validOffset off then some off else none
      else none

def splitTimeOffset (s : String) : String × Option String :=
  if s.endsWith "Z" || s.endsWith "z" then
    (s.dropRight 1, some "Z")
  else
    match s.splitOn "+" with
    | [t, o] => (t, some ("+" ++ o))
    | _ =>
      match s.splitOn "-" with
      | [t, o] => (t, some ("-" ++ o))
      | _ => (s, none)

def parseTimeStr (s : String) : Option CypherTime := do
  let (ts, osOpt) := splitTimeOffset s
  let lt ← parseLocalTimeStr ts
  let off ← match osOpt with
    | some os => parseOffsetStr os
    | none => some 0 -- default UTC offset when omitted in openCypher time('14:30')
  some ⟨lt, off⟩

def splitDateTimeSep (s : String) : Option (String × String) :=
  match s.splitOn "T" with
  | [ds, ts] => some (ds, ts)
  | _ =>
    match s.splitOn "t" with
    | [ds, ts] => some (ds, ts)
    | _ =>
      match s.splitOn " " with
      | [ds, ts] => some (ds, ts)
      | _ => none

def parseLocalDateTimeStr (s : String) : Option CypherLocalDateTime :=
  match splitDateTimeSep s with
  | some (ds, ts) => do
    let d ← parseDateStr ds
    let t ← parseLocalTimeStr ts
    some ⟨d, t⟩
  | none => do
    let d ← parseDateStr s
    some ⟨d, ⟨0, 0, 0, 0⟩⟩

def parseDateTimeStr (s : String) : Option CypherDateTime :=
  let (core, zone) := match s.splitOn "[" with
    | [c, z] => if z.endsWith "]" then (c, some (z.dropRight 1)) else (c, none)
    | _ => (s, none)
  match splitDateTimeSep core with
  | some (ds, ts) => do
    let d ← parseDateStr ds
    let (ltStr, osOpt) := splitTimeOffset ts
    let lt ← parseLocalTimeStr ltStr
    let off ← match osOpt, zone with
      | some os, _ => parseOffsetStr os
      | none, some z => ianaOffsetSeconds z d lt
      | none, none => some 0
    some ⟨d, lt, off, zone⟩
  | none => do
    let d ← parseDateStr core
    let lt : CypherLocalTime := ⟨0, 0, 0, 0⟩
    let off ← match zone with
      | some z => ianaOffsetSeconds z d lt
      | none => some 0
    some ⟨d, lt, off, zone⟩

/-- Parse a decimal number `whole[.frac]` into `(whole, fracScaled)` where `frac` is scaled by `scale`. -/
def parseDecimalScaled (numStr : String) (scale : Int) : Option (Int × Int) :=
  let numStr := numStr.replace "," "."
  match numStr.splitOn "." with
  | [whole] => do
    let v ← whole.toInt?
    some (v, 0)
  | [whole, frac] => do
    let v ← whole.toInt?
    let f ← parseFracScaled frac scale
    let fSigned := if whole.startsWith "-" then -f else f
    some (v, fSigned)
  | _ => none

/-- Parse ISO-8601 duration strings like `P1Y2M3DT4H5M6.5S` or `P2015-02-11T12:30:00`. -/
def parseDurationParts (inTime : Bool) (cs : List Char) (numBuf : List Char)
    (months days seconds nanos : Int) : Option CypherDuration :=
  match cs with
  | [] => if numBuf.isEmpty then some (normDuration months days seconds nanos) else none
  | 'T' :: rest | 't' :: rest =>
    if numBuf.isEmpty && !inTime then parseDurationParts true rest [] months days seconds nanos
    else none
  | c :: rest =>
    if c.isDigit || c == '-' || c == '+' || c == '.' || c == ',' then
      parseDurationParts inTime rest (numBuf ++ [c]) months days seconds nanos
    else
      let numStr := String.mk numBuf
      let cu := c.toUpper
      if !inTime then
        match cu with
        | 'Y' => do
          let (v, f) ← parseDecimalScaled numStr 12
          parseDurationParts false rest [] (months + v * 12 + f) days seconds nanos
        | 'M' => do
          -- 1 average month = 30.436875 days = 2629746 seconds
          let (v, f) ← parseDecimalScaled numStr 2629746000000000
          let extraDays := Int.tdiv f 86400000000000
          let remNanos := Int.tmod f 86400000000000
          parseDurationParts false rest [] (months + v) (days + extraDays) seconds (nanos + remNanos)
        | 'W' => do
          let (v, f) ← parseDecimalScaled numStr 604800000000000
          let extraDays := Int.tdiv f 86400000000000
          let remNanos := Int.tmod f 86400000000000
          parseDurationParts false rest [] months (days + v * 7 + extraDays) seconds (nanos + remNanos)
        | 'D' => do
          let (v, f) ← parseDecimalScaled numStr 86400000000000
          parseDurationParts false rest [] months (days + v) seconds (nanos + f)
        | _ => none
      else
        match cu with
        | 'H' => do
          let (v, f) ← parseDecimalScaled numStr 3600000000000
          parseDurationParts true rest [] months days (seconds + v * 3600) (nanos + f)
        | 'M' => do
          let (v, f) ← parseDecimalScaled numStr 60000000000
          parseDurationParts true rest [] months days (seconds + v * 60) (nanos + f)
        | 'S' => do
          let (v, f) ← parseDecimalScaled numStr 1000000000
          parseDurationParts true rest [] months days (seconds + v) (nanos + f)
        | _ => none

def parseDurationStr (s : String) : Option CypherDuration :=
  let (sgn, body) : Int × String :=
    if s.startsWith "-P" || s.startsWith "-p" then (-1, s.drop 2)
    else if s.startsWith "+P" || s.startsWith "+p" then (1, s.drop 2)
    else if s.startsWith "P" || s.startsWith "p" then (1, s.drop 1)
    else (0, "")
  if sgn == 0 || body.isEmpty then none
  else
    -- Check for ISO-8601 date-time duration format `PYYYY-MM-DDTHH:MM:SS`
    let parsed : Option CypherDuration :=
      if body.contains ':' || (body.contains '-' && !body.startsWith "-" &&
          (match body.splitOn "T" with | [dp, _] => (dp.splitOn "-").length == 3 | _ => false)) then
        match splitDateTimeSep body with
        | some (dp, tp) =>
          match dp.splitOn "-" with
          | [ys, ms, ds] => do
            let y ← ys.toInt?; let mo ← ms.toInt?; let d ← ds.toInt?
            let lt ← parseLocalTimeStr tp
            some (normDuration (y * 12 + mo) d ((lt.hour : Int) * 3600 + (lt.minute : Int) * 60 + lt.second) lt.nanosecond)
          | _ => none
        | none => none
      else
        parseDurationParts false body.toList [] 0 0 0 0
    parsed.map fun dur =>
      if sgn == -1 then ⟨-dur.months, -dur.days, -dur.seconds, -dur.nanoseconds⟩ else dur

/-! ## Truncation (`*.truncate`) -/

def truncateDate (unit : String) (d : CypherDate) : Option CypherDate :=
  match unit.toLower with
  | "millennium" => some ⟨Int.ediv d.year 1000 * 1000, 1, 1⟩
  | "century" => some ⟨Int.ediv d.year 100 * 100, 1, 1⟩
  | "decade" => some ⟨Int.ediv d.year 10 * 10, 1, 1⟩
  | "year" => some ⟨d.year, 1, 1⟩
  | "weekyear" => fromIsoWeekDate (weekYear d) 1 1
  | "quarter" => some ⟨d.year, (quarter d - 1) * 3 + 1, 1⟩
  | "month" => some ⟨d.year, d.month, 1⟩
  | "week" => fromIsoWeekDate (weekYear d) (week d) 1
  | "day" => some d
  | _ => none

def truncateLocalTime (unit : String) (t : CypherLocalTime) : Option CypherLocalTime :=
  match unit.toLower with
  | "day" => some ⟨0, 0, 0, 0⟩
  | "hour" => some ⟨t.hour, 0, 0, 0⟩
  | "minute" => some ⟨t.hour, t.minute, 0, 0⟩
  | "second" => some ⟨t.hour, t.minute, t.second, 0⟩
  | "millisecond" => some ⟨t.hour, t.minute, t.second, (t.nanosecond / 1000000) * 1000000⟩
  | "microsecond" => some ⟨t.hour, t.minute, t.second, (t.nanosecond / 1000) * 1000⟩
  | _ => none

def isTimeUnit (unit : String) : Bool :=
  ["hour", "minute", "second", "millisecond", "microsecond"].contains unit.toLower

/-! ## `duration.between`, `duration.inMonths`, `duration.inDays`, `duration.inSeconds` -/

/-- Exact calendar months and remaining days between two dates `a` and `b` (`b - a`). -/
def monthsDaysBetween (a b : CypherDate) : Int × Int :=
  let rawMonths := (b.year - a.year) * 12 + ((b.month : Int) - (a.month : Int))
  let dir : Int := if dateToEpochDays b ≥ dateToEpochDays a then 1 else -1
  let months :=
    if dir == 1 then
      let cand := addMonthsToDate a rawMonths
      if dateToEpochDays cand > dateToEpochDays b then rawMonths - 1 else rawMonths
    else
      let cand := addMonthsToDate a rawMonths
      if dateToEpochDays cand < dateToEpochDays b then rawMonths + 1 else rawMonths
  let afterMonths := addMonthsToDate a months
  (months, dateToEpochDays b - dateToEpochDays afterMonths)

def durationBetweenDates (a b : CypherDate) : CypherDuration :=
  let (mo, dy) := monthsDaysBetween a b
  ⟨mo, dy, 0, 0⟩

def durationBetweenLocalTimes (a b : CypherLocalTime) : CypherDuration :=
  normDuration 0 0 0 (localTimeToNanos b - localTimeToNanos a)

def durationBetweenTimes (a b : CypherTime) : CypherDuration :=
  let diff := (localTimeToNanos b.localTime - b.offsetSeconds * 1000000000) -
              (localTimeToNanos a.localTime - a.offsetSeconds * 1000000000)
  normDuration 0 0 0 diff

def durationBetweenLocalDateTimes (a b : CypherLocalDateTime) : CypherDuration :=
  let dayNanos : Int := 86400000000000
  let aN := localTimeToNanos a.time
  let bN := localTimeToNanos b.time
  let aEp := dateToEpochDays a.date
  let bEp := dateToEpochDays b.date
  let forward := bEp > aEp || (bEp == aEp && bN ≥ aN)
  if forward then
    let (bDateAdj, nanoDiff) :=
      if bN ≥ aN then (b.date, bN - aN)
      else (epochDaysToDate (bEp - 1), bN + dayNanos - aN)
    let (mo, dy) := monthsDaysBetween a.date bDateAdj
    normDuration mo dy 0 nanoDiff
  else
    let (bDateAdj, nanoDiff) :=
      if bN ≤ aN then (b.date, bN - aN)
      else (epochDaysToDate (bEp + 1), bN - dayNanos - aN)
    let (mo, dy) := monthsDaysBetween a.date bDateAdj
    normDuration mo dy 0 nanoDiff

def durationBetweenDateTimes (a b : CypherDateTime) : CypherDuration :=
  -- Convert `b` to `a`'s offset for calendar comparison when offsets differ
  let bAdjNanos := dateTimeToEpochNanos b + a.offsetSeconds * 1000000000
  let dayNanos : Int := 86400000000000
  let bAdj : CypherLocalDateTime :=
    ⟨epochDaysToDate (Int.ediv bAdjNanos dayNanos), nanosToLocalTime (Int.emod bAdjNanos dayNanos)⟩
  durationBetweenLocalDateTimes ⟨a.date, a.time⟩ bAdj

end Temporal

end CypherLean.Cypher
