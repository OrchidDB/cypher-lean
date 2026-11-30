import CypherLean.Cypher.Graph

/-!
# openCypher 9 scalar functions

Every non-aggregating function of openCypher 9 except `rand()`, which is
nondeterministic and therefore an error here. Names are case-insensitive.
Unless stated otherwise a `null` argument gives `null`.
-/

namespace CypherLean.Cypher

open Value

def aggregateNames : List String :=
  ["count", "sum", "avg", "min", "max", "collect", "stdev", "stdevp", "percentilecont",
   "percentiledisc"]

def isAggregateName (name : String) : Bool := aggregateNames.contains name.toLower

/-! ## Strings -/

def strContains (s t : String) : Bool :=
  t.isEmpty || (s.splitOn t).length > 1

def strReplace (s search repl : String) : String :=
  if search.isEmpty then s else String.intercalate repl (s.splitOn search)

def strSubstring (s : String) (start : Nat) (len : Option Nat) : String :=
  let cs := s.toList.drop start
  String.mk (match len with | some n => cs.take n | none => cs)

/-- Float rendering: integral values print with `.0`, others without trailing
zeros. -/
def floatToString (f : Float) : String :=
  if f.isNaN then "NaN"
  else if f == Value.posInf then "Infinity"
  else if f == -Value.posInf then "-Infinity"
  else if f == f.floor && f.abs < 1e15 then
    let i : Int := if f < 0 then -((-f).toUInt64.toNat : Int) else (f.toUInt64.toNat : Int)
    s!"{i}.0"
  else
    let s := toString f
    if s.contains '.' && !s.contains 'e' then
      let t := (s.toList.reverse.dropWhile (· == '0')).reverse
      String.mk t
    else s

def parseIntStr (s : String) : Option Int :=
  let t := s.trim
  match t.toList with
  | '-' :: cs => (String.mk cs).toNat?.map (fun n => -(n : Int))
  | '+' :: cs => (String.mk cs).toNat?.map (fun n => (n : Int))
  | _ => t.toNat?.map (fun n => (n : Int))

/-- Decimal floats `[-]d+[.d+][e[-]d+]`. -/
def parseFloatStr (s : String) : Option Float :=
  let t := s.trim
  let (neg, body) := match t.toList with
    | '-' :: cs => (true, String.mk cs)
    | '+' :: cs => (false, String.mk cs)
    | cs => (false, String.mk cs)
  let (mant, ex) := match body.splitOn "e" with
    | [m] => (m, some 0)
    | [m, e] => (m, parseIntStr e)
    | _ => (body, none)
  let (mant, ex) := match mant.splitOn "E", ex with
    | [m], e => (m, e)
    | [m, e], _ => (m, parseIntStr e)
    | _, e => (mant, e)
  match mant.splitOn ".", ex with
  | [ip], some e => do
    let i ← (if ip.isEmpty then none else ip.toNat?)
    let v := (Float.ofNat i) * (10.0 : Float) ^ (Float.ofInt e)
    pure (if neg then -v else v)
  | [ip, fp], some e => do
    let i ← (if ip.isEmpty then some 0 else ip.toNat?)
    let f ← (if fp.isEmpty then some 0 else fp.toNat?)
    let v := (Float.ofNat i + Float.ofNat f / (10.0 : Float) ^ (Float.ofNat fp.length)) *
      (10.0 : Float) ^ (Float.ofInt e)
    pure (if neg then -v else v)
  | _, _ => none

def floatToInt? (f : Float) : Option Int :=
  if f.isNaN || f.abs ≥ 9.2233720368547758e18 then none
  else
    let t := if f < 0 then -(f.abs.floor) else f.floor
    some (if t < 0 then -((-t).toUInt64.toNat : Int) else (t.toUInt64.toNat : Int))

/-! ## Graph-reading functions -/

def pathNodes : Nat → List (Nat × Nat) → List Value
  | s, steps => .node s :: steps.map (fun p => .node p.2)

def pathRels (steps : List (Nat × Nat)) : List Value := steps.map (fun p => .rel p.1)

private def rangeLoop (a b step : Int) (fuel : Nat) (acc : List Value) : List Value :=
  match fuel with
  | 0 => acc.reverse
  | fuel + 1 =>
    if (step > 0 && a > b) || (step < 0 && a < b) then acc.reverse
    else rangeLoop (a + step) b step fuel (.int a :: acc)

def range (a b step : Int) (fuel : Nat) : List Value :=
  rangeLoop a b step fuel []

def numArg (name : String) : Value → Result Float
  | .int i => .ok (Float.ofInt i)
  | .float f => .ok f
  | v => .error s!"{name}: expected a number, got {v.typeName}"

def mathFn (name : String) (f : Float → Float) : List Value → Result Value
  | [.null] => .ok .null
  | [v] => do let x ← numArg name v; pure (.float (f x))
  | _ => .error s!"{name}: wrong number of arguments"

def pi : Float := 3.141592653589793

private def mapOptInt (es : List (String × Value)) (k : String) : Result (Option Int) :=
  match es.find? (·.1 == k) with
  | none | some (_, .null) => .ok none
  | some (_, .int i) => .ok (some i)
  | some (_, v) => .error s!"expected integer for {k}, got {v.typeName}"

private def mapOptStr (es : List (String × Value)) (k : String) : Result (Option String) :=
  match es.find? (·.1 == k) with
  | none | some (_, .null) => .ok none
  | some (_, .string s) => .ok (some s)
  | some (_, v) => .error s!"expected string for {k}, got {v.typeName}"

private def mapOptNumFloat (es : List (String × Value)) (k : String) : Result (Option Float) :=
  match es.find? (·.1 == k) with
  | none | some (_, .null) => .ok none
  | some (_, .int i) => .ok (some (Float.ofInt i))
  | some (_, .float f) => .ok (some f)
  | some (_, v) => .error s!"expected number for {k}, got {v.typeName}"

private def extractDateBase (es : List (String × Value)) : Result (Option CypherDate) :=
  match es.find? (·.1 == "date") with
  | some (_, .date d) => .ok (some d)
  | some (_, .localDateTime dt) => .ok (some dt.date)
  | some (_, .dateTime dt) => .ok (some dt.date)
  | some (_, .null) | none =>
    match es.find? (·.1 == "datetime") with
    | some (_, .localDateTime dt) => .ok (some dt.date)
    | some (_, .dateTime dt) => .ok (some dt.date)
    | some (_, .date d) => .ok (some d)
    | some (_, .null) | none => .ok none
    | some (_, v) => .error s!"cannot extract date from {v.typeName}"
  | some (_, v) => .error s!"cannot extract date from {v.typeName}"

private def extractLocalTimeBase (es : List (String × Value)) : Result (Option CypherLocalTime) :=
  match es.find? (·.1 == "time") with
  | some (_, .localTime t) => .ok (some t)
  | some (_, .time t) => .ok (some t.localTime)
  | some (_, .localDateTime dt) => .ok (some dt.time)
  | some (_, .dateTime dt) => .ok (some dt.time)
  | some (_, .null) | none =>
    match es.find? (·.1 == "datetime") with
    | some (_, .localDateTime dt) => .ok (some dt.time)
    | some (_, .dateTime dt) => .ok (some dt.time)
    | some (_, .null) | none => .ok none
    | some (_, v) => .error s!"cannot extract time from {v.typeName}"
  | some (_, v) => .error s!"cannot extract time from {v.typeName}"

private def extractZoneBase (es : List (String × Value)) : Option (Int × Option String) :=
  match es.find? (·.1 == "time") with
  | some (_, .time t) => some (t.offsetSeconds, none)
  | some (_, .dateTime dt) => some (dt.offsetSeconds, dt.zone)
  | _ =>
    match es.find? (·.1 == "datetime") with
    | some (_, .dateTime dt) => some (dt.offsetSeconds, dt.zone)
    | _ => none

private def buildDateFromMap (es : List (String × Value)) : Result CypherDate := do
  let base ← extractDateBase es
  let yOpt ← mapOptInt es "year"
  let moOpt ← mapOptInt es "month"
  let dOpt ← mapOptInt es "day"
  let wOpt ← mapOptInt es "week"
  let dowOpt ← mapOptInt es "dayOfWeek"
  let qOpt ← mapOptInt es "quarter"
  let doqOpt ← mapOptInt es "dayOfQuarter"
  let ordOpt ← mapOptInt es "ordinalDay"
  let toPosNat (name : String) : Option Int → Result (Option Nat)
    | none => .ok none
    | some i => if i < 1 then .error s!"{name} must be positive" else .ok (some i.toNat)
  let mo ← toPosNat "month" moOpt
  let dy ← toPosNat "day" dOpt
  let wk ← toPosNat "week" wOpt
  let dow ← toPosNat "dayOfWeek" dowOpt
  let q ← toPosNat "quarter" qOpt
  let doq ← toPosNat "dayOfQuarter" doqOpt
  let ord ← toPosNat "ordinalDay" ordOpt
  let y := yOpt.getD (match base with | some b => b.year | none => 1970)
  if wk.isSome || dow.isSome then
    if mo.isSome || dy.isSome || q.isSome || doq.isSome || ord.isSome then
      throw "conflicting date components"
    let wy := yOpt.getD (match base with | some b => Temporal.weekYear b | none => 1970)
    let w := wk.getD (match base with | some b => Temporal.week b | none => 1)
    let dw := dow.getD (match base with | some b => Temporal.dayOfWeek b | none => 1)
    match Temporal.fromIsoWeekDate wy w dw with
    | some dt => .ok dt
    | none => .error "invalid week date components"
  else if q.isSome || doq.isSome then
    if mo.isSome || dy.isSome || ord.isSome then
      throw "conflicting date components"
    let qv := q.getD (match base with | some b => Temporal.quarter b | none => 1)
    let dq := doq.getD (match base with | some b => Temporal.dayOfQuarter b | none => 1)
    match Temporal.fromQuarterDate y qv dq with
    | some dt => .ok dt
    | none => .error "invalid quarter date components"
  else if let some ov := ord then
    if mo.isSome || dy.isSome then throw "conflicting date components"
    match Temporal.fromOrdinalDate y ov with
    | some dt => .ok dt
    | none => .error "invalid ordinal date components"
  else
    let moVal := mo.getD (match base with | some b => b.month | none => 1)
    let dyVal := dy.getD (match base with | some b => b.day | none => 1)
    let dt : CypherDate := ⟨y, moVal, dyVal⟩
    if Temporal.validDate dt then .ok dt else .error "invalid date components"

private def buildLocalTimeFromMap (es : List (String × Value)) : Result CypherLocalTime := do
  let base ← extractLocalTimeBase es
  let toNonNeg (name : String) : Option Int → Result (Option Nat)
    | none => .ok none
    | some i => if i < 0 then .error s!"{name} must be non-negative" else .ok (some i.toNat)
  let hOpt ← toNonNeg "hour" (← mapOptInt es "hour")
  let mOpt ← toNonNeg "minute" (← mapOptInt es "minute")
  let sOpt ← toNonNeg "second" (← mapOptInt es "second")
  let msOpt ← toNonNeg "millisecond" (← mapOptInt es "millisecond")
  let usOpt ← toNonNeg "microsecond" (← mapOptInt es "microsecond")
  let nsOpt ← toNonNeg "nanosecond" (← mapOptInt es "nanosecond")
  let h := hOpt.getD (match base with | some b => b.hour | none => 0)
  let mi := mOpt.getD (match base with | some b => b.minute | none => 0)
  let sec := sOpt.getD (match base with | some b => b.second | none => 0)
  let baseNs := match base with | some b => b.nanosecond | none => 0
  let ns :=
    if msOpt.isSome || usOpt.isSome || nsOpt.isSome then
      let ms := msOpt.getD 0
      let us := usOpt.getD 0
      let n := nsOpt.getD 0
      if ms ≥ 1000 || us ≥ 1000000 || n ≥ 1000000000 then 1000000000
      else ms * 1000000 + us * 1000 + n
    else baseNs
  let t : CypherLocalTime := ⟨h, mi, sec, ns⟩
  if Temporal.validLocalTime t then .ok t else .error "invalid localtime components"

private def resolveTimezoneForTime (es : List (String × Value)) : Result Int := do
  match ← mapOptStr es "timezone" with
  | some tz =>
    match Temporal.parseOffsetStr tz with
    | some off => .ok off
    | none => .error s!"invalid timezone offset for time: {tz}"
  | none =>
    match extractZoneBase es with
    | some (off, _) => .ok off
    | none => .ok 0

private def resolveTimezoneForDateTime (es : List (String × Value)) (d : CypherDate) (t : CypherLocalTime) :
    Result (Int × Option String) := do
  match ← mapOptStr es "timezone" with
  | some tz =>
    match Temporal.parseOffsetStr tz with
    | some off => .ok (off, none)
    | none =>
      match Temporal.ianaOffsetSeconds tz d t with
      | some off => .ok (off, some tz)
      | none => .error s!"unknown timezone: {tz}"
  | none =>
    match extractZoneBase es with
    | some (off, z) =>
      match z with
      | some zn => .ok ((Temporal.ianaOffsetSeconds zn d t).getD off, some zn)
      | none => .ok (off, none)
    | none => .ok (0, none)

private def buildDateTimeFromEpoch (secs : Int) (nanos : Int) (tzOpt : Option String) : Result CypherDateTime := do
  let totalNanos := secs * 1000000000 + nanos
  let dayNanos : Int := 86400000000000
  let utcDate := Temporal.epochDaysToDate (Int.ediv totalNanos dayNanos)
  let utcTime := Temporal.nanosToLocalTime (Int.emod totalNanos dayNanos)
  match tzOpt with
  | none => .ok ⟨utcDate, utcTime, 0, none⟩
  | some tz =>
    match Temporal.parseOffsetStr tz with
    | some off =>
      let loc := totalNanos + off * 1000000000
      .ok ⟨Temporal.epochDaysToDate (Int.ediv loc dayNanos), Temporal.nanosToLocalTime (Int.emod loc dayNanos), off, none⟩
    | none =>
      match Temporal.ianaOffsetSeconds tz utcDate utcTime with
      | some off =>
        let loc := totalNanos + off * 1000000000
        let d1 := Temporal.epochDaysToDate (Int.ediv loc dayNanos)
        let t1 := Temporal.nanosToLocalTime (Int.emod loc dayNanos)
        let off2 := (Temporal.ianaOffsetSeconds tz d1 t1).getD off
        let loc2 := totalNanos + off2 * 1000000000
        .ok ⟨Temporal.epochDaysToDate (Int.ediv loc2 dayNanos), Temporal.nanosToLocalTime (Int.emod loc2 dayNanos), off2, some tz⟩
      | none => .error s!"unknown timezone: {tz}"

private def buildDurationFromMap (es : List (String × Value)) : Result CypherDuration := do
  let getF (k : String) : Result Float := do pure ((← mapOptNumFloat es k).getD 0.0)
  let yrs ← getF "years"
  let qtrs ← getF "quarters"
  let mos ← getF "months"
  let wks ← getF "weeks"
  let dys ← getF "days"
  let hrs ← getF "hours"
  let mins ← getF "minutes"
  let secs ← getF "seconds"
  let ms ← getF "milliseconds"
  let us ← getF "microseconds"
  let ns ← getF "nanoseconds"
  let totalMonthsF := yrs * 12.0 + qtrs * 3.0 + mos
  let monthsInt := totalMonthsF.toInt64.toInt
  let monthsFrac := totalMonthsF - Float.ofInt monthsInt
  let totalDaysF := wks * 7.0 + dys + monthsFrac * 30.436875
  let daysInt := totalDaysF.toInt64.toInt
  let daysFrac := totalDaysF - Float.ofInt daysInt
  let totalSecsF := hrs * 3600.0 + mins * 60.0 + secs + daysFrac * 86400.0
  let secsInt := totalSecsF.toInt64.toInt
  let secsFrac := totalSecsF - Float.ofInt secsInt
  let extraNanos := (secsFrac * 1e9 + ms * 1e6 + us * 1e3 + ns).round.toInt64.toInt
  .ok (Temporal.normDuration monthsInt daysInt secsInt extraNanos)

private def fixedClockDate : CypherDate := ⟨2026, 1, 1⟩
private def fixedClockTime : CypherLocalTime := ⟨0, 0, 0, 0⟩

private def applyDateAdjust (d : CypherDate) (adj : List (String × Value)) : Result CypherDate := do
  if adj.isEmpty then .ok d
  else buildDateFromMap (("date", .date d) :: adj)

private def applyLocalTimeAdjust (t : CypherLocalTime) (adj : List (String × Value)) : Result CypherLocalTime := do
  if adj.isEmpty then .ok t
  else
    let toNonNeg (name : String) : Option Int → Result (Option Nat)
      | none => .ok none
      | some i => if i < 0 then .error s!"{name} must be non-negative" else .ok (some i.toNat)
    let hOpt ← toNonNeg "hour" (← mapOptInt adj "hour")
    let mOpt ← toNonNeg "minute" (← mapOptInt adj "minute")
    let sOpt ← toNonNeg "second" (← mapOptInt adj "second")
    let msOpt ← toNonNeg "millisecond" (← mapOptInt adj "millisecond")
    let usOpt ← toNonNeg "microsecond" (← mapOptInt adj "microsecond")
    let nsOpt ← toNonNeg "nanosecond" (← mapOptInt adj "nanosecond")
    let h := hOpt.getD t.hour
    let mi := mOpt.getD t.minute
    let sec := sOpt.getD t.second
    let addNs := msOpt.getD 0 * 1000000 + usOpt.getD 0 * 1000 + nsOpt.getD 0
    let ns := t.nanosecond + addNs
    let t' : CypherLocalTime := ⟨h, mi, sec, ns⟩
    if Temporal.validLocalTime t' then .ok t' else .error "invalid localtime adjustment"

private def truncateDateFn (unit : String) (v : Value) (adj : List (String × Value)) : Result Value := do
  let d ← match v with
    | .date d => .ok d
    | .localDateTime dt => .ok dt.date
    | .dateTime dt => .ok dt.date
    | _ => .error s!"date.truncate: unsupported input {v.typeName}"
  match Temporal.truncateDate unit d with
  | some d' => .ok (.date (← applyDateAdjust d' adj))
  | none => .error s!"date.truncate: invalid unit {unit}"

private def truncateLocalTimeFn (unit : String) (v : Value) (adj : List (String × Value)) : Result Value := do
  let t ← match v with
    | .localTime t => .ok t
    | .time t => .ok t.localTime
    | .localDateTime dt => .ok dt.time
    | .dateTime dt => .ok dt.time
    | _ => .error s!"localtime.truncate: unsupported input {v.typeName}"
  match Temporal.truncateLocalTime unit t with
  | some t' => .ok (.localTime (← applyLocalTimeAdjust t' adj))
  | none => .error s!"localtime.truncate: invalid unit {unit}"

private def truncateTimeFn (unit : String) (v : Value) (adj : List (String × Value)) : Result Value := do
  let (t, off) ← match v with
    | .time t => .ok (t.localTime, t.offsetSeconds)
    | .localTime t => .ok (t, 0)
    | .localDateTime dt => .ok (dt.time, 0)
    | .dateTime dt => .ok (dt.time, dt.offsetSeconds)
    | _ => .error s!"time.truncate: unsupported input {v.typeName}"
  match Temporal.truncateLocalTime unit t with
  | some t' =>
    let t'' ← applyLocalTimeAdjust t' adj
    let off' ← match ← mapOptStr adj "timezone" with
      | some tz => match Temporal.parseOffsetStr tz with
        | some o => .ok o
        | none => .error s!"invalid timezone: {tz}"
      | none => .ok off
    .ok (.time ⟨t'', off'⟩)
  | none => .error s!"time.truncate: invalid unit {unit}"

private def truncateLocalDateTimeFn (unit : String) (v : Value) (adj : List (String × Value)) : Result Value := do
  let (d, t) ← match v with
    | .localDateTime dt => .ok (dt.date, dt.time)
    | .dateTime dt => .ok (dt.date, dt.time)
    | .date d => .ok (d, ⟨0, 0, 0, 0⟩)
    | _ => .error s!"localdatetime.truncate: unsupported input {v.typeName}"
  if Temporal.isTimeUnit unit then
    match Temporal.truncateLocalTime unit t with
    | some t' =>
      let d' ← applyDateAdjust d adj
      let t'' ← applyLocalTimeAdjust t' adj
      .ok (.localDateTime ⟨d', t''⟩)
    | none => .error s!"localdatetime.truncate: invalid unit {unit}"
  else
    match Temporal.truncateDate unit d with
    | some d' =>
      let d'' ← applyDateAdjust d' adj
      let t'' ← applyLocalTimeAdjust ⟨0, 0, 0, 0⟩ adj
      .ok (.localDateTime ⟨d'', t''⟩)
    | none => .error s!"localdatetime.truncate: invalid unit {unit}"

private def truncateDateTimeFn (unit : String) (v : Value) (adj : List (String × Value)) : Result Value := do
  let (d, t, off, zone) ← match v with
    | .dateTime dt => .ok (dt.date, dt.time, dt.offsetSeconds, dt.zone)
    | .localDateTime dt => .ok (dt.date, dt.time, 0, none)
    | .date d => .ok (d, ⟨0, 0, 0, 0⟩, 0, none)
    | _ => .error s!"datetime.truncate: unsupported input {v.typeName}"
  let (d0, t0) ←
    if Temporal.isTimeUnit unit then
      match Temporal.truncateLocalTime unit t with
      | some t' => .ok (d, t')
      | none => .error s!"datetime.truncate: invalid unit {unit}"
    else
      match Temporal.truncateDate unit d with
      | some d' => .ok (d', ⟨0, 0, 0, 0⟩)
      | none => .error s!"datetime.truncate: invalid unit {unit}"
  let d1 ← applyDateAdjust d0 adj
  let t1 ← applyLocalTimeAdjust t0 adj
  let (off1, z1) ← match ← mapOptStr adj "timezone" with
    | some _ => resolveTimezoneForDateTime adj d1 t1
    | none =>
      match zone with
      | some zn => .ok ((Temporal.ianaOffsetSeconds zn d1 t1).getD off, some zn)
      | none => .ok (off, none)
  .ok (.dateTime ⟨d1, t1, off1, z1⟩)

private def inSecsDT (da db : CypherDateTime) : CypherDuration :=
  Temporal.normDuration 0 0 0 (Temporal.dateTimeToEpochNanos db - Temporal.dateTimeToEpochNanos da)

private def promoteWithZone (d : CypherDate) (t : CypherLocalTime) (off : Int) (zone : Option String) : CypherDateTime :=
  let off' := match zone with
    | some z => (Temporal.ianaOffsetSeconds z d t).getD off
    | none => off
  ⟨d, t, off', zone⟩

private def durationBetweenVal (a b : Value) : Result CypherDuration :=
  match a, b with
  | .date da, .date db => .ok (Temporal.durationBetweenDates da db)
  | .localTime ta, .localTime tb => .ok (Temporal.durationBetweenLocalTimes ta tb)
  | .time ta, .time tb => .ok (Temporal.durationBetweenTimes ta tb)
  | .localDateTime da, .localDateTime db => .ok (Temporal.durationBetweenLocalDateTimes da db)
  | .dateTime da, .dateTime db => .ok (Temporal.durationBetweenDateTimes da db)
  | .date da, .localDateTime db => .ok (Temporal.durationBetweenLocalDateTimes ⟨da, ⟨0, 0, 0, 0⟩⟩ db)
  | .localDateTime da, .date db => .ok (Temporal.durationBetweenLocalDateTimes da ⟨db, ⟨0, 0, 0, 0⟩⟩)
  | .date da, .dateTime db => .ok (Temporal.durationBetweenDateTimes (promoteWithZone da ⟨0, 0, 0, 0⟩ db.offsetSeconds db.zone) db)
  | .dateTime da, .date db => .ok (Temporal.durationBetweenDateTimes da (promoteWithZone db ⟨0, 0, 0, 0⟩ da.offsetSeconds da.zone))
  | .localDateTime da, .dateTime db => .ok (Temporal.durationBetweenDateTimes (promoteWithZone da.date da.time db.offsetSeconds db.zone) db)
  | .dateTime da, .localDateTime db => .ok (Temporal.durationBetweenDateTimes da (promoteWithZone db.date db.time da.offsetSeconds da.zone))
  | .localTime ta, .time tb => .ok (Temporal.durationBetweenLocalTimes ta tb.localTime)
  | .time ta, .localTime tb => .ok (Temporal.durationBetweenLocalTimes ta.localTime tb)
  -- Mixed Date / Time-only pairs: time-only inherits the other's date
  | .date _, .localTime tb => .ok (Temporal.durationBetweenLocalTimes ⟨0, 0, 0, 0⟩ tb)
  | .localTime ta, .date _ => .ok (Temporal.durationBetweenLocalTimes ta ⟨0, 0, 0, 0⟩)
  | .date _, .time tb => .ok (Temporal.durationBetweenLocalTimes ⟨0, 0, 0, 0⟩ tb.localTime)
  | .time ta, .date _ => .ok (Temporal.durationBetweenLocalTimes ta.localTime ⟨0, 0, 0, 0⟩)
  | .localTime ta, .localDateTime db => .ok (Temporal.durationBetweenLocalTimes ta db.time)
  | .localDateTime da, .localTime tb => .ok (Temporal.durationBetweenLocalTimes da.time tb)
  | .localTime ta, .dateTime db => .ok (inSecsDT (promoteWithZone db.date ta db.offsetSeconds db.zone) db)
  | .dateTime da, .localTime tb => .ok (inSecsDT da (promoteWithZone da.date tb da.offsetSeconds da.zone))
  | .time ta, .localDateTime db => .ok (Temporal.durationBetweenLocalTimes ta.localTime db.time)
  | .localDateTime da, .time tb => .ok (Temporal.durationBetweenLocalTimes da.time tb.localTime)
  | .time ta, .dateTime db => .ok (Temporal.durationBetweenTimes ta ⟨db.time, db.offsetSeconds⟩)
  | .dateTime da, .time tb => .ok (Temporal.durationBetweenTimes ⟨da.time, da.offsetSeconds⟩ tb)
  | _, _ => .error s!"duration.between: incompatible types {a.typeName} and {b.typeName}"

private def durationInMonthsVal (a b : Value) : Result CypherDuration := do
  let dur ← durationBetweenVal a b
  .ok ⟨dur.months, 0, 0, 0⟩

private def inDaysLDT (da db : CypherLocalDateTime) : CypherDuration :=
  let d := Temporal.dateToEpochDays db.date - Temporal.dateToEpochDays da.date
  let aN := Temporal.localTimeToNanos da.time
  let bN := Temporal.localTimeToNanos db.time
  let adj := if d > 0 && bN < aN then d - 1 else if d < 0 && bN > aN then d + 1 else d
  ⟨0, adj, 0, 0⟩

private def inDaysDT (da db : CypherDateTime) : CypherDuration :=
  let dayNanos : Int := 86400000000000
  let diff := Temporal.dateTimeToEpochNanos db - Temporal.dateTimeToEpochNanos da
  ⟨0, Int.tdiv diff dayNanos, 0, 0⟩

private def durationInDaysVal (a b : Value) : Result CypherDuration :=
  match a, b with
  | .date da, .date db => .ok ⟨0, Temporal.dateToEpochDays db - Temporal.dateToEpochDays da, 0, 0⟩
  | .localDateTime da, .localDateTime db => .ok (inDaysLDT da db)
  | .dateTime da, .dateTime db => .ok (inDaysDT da db)
  | .date da, .localDateTime db => .ok (inDaysLDT ⟨da, ⟨0, 0, 0, 0⟩⟩ db)
  | .localDateTime da, .date db => .ok (inDaysLDT da ⟨db, ⟨0, 0, 0, 0⟩⟩)
  | .date da, .dateTime db => .ok (inDaysDT (promoteWithZone da ⟨0, 0, 0, 0⟩ db.offsetSeconds db.zone) db)
  | .dateTime da, .date db => .ok (inDaysDT da (promoteWithZone db ⟨0, 0, 0, 0⟩ da.offsetSeconds da.zone))
  | .localDateTime da, .dateTime db => .ok (inDaysDT (promoteWithZone da.date da.time db.offsetSeconds db.zone) db)
  | .dateTime da, .localDateTime db => .ok (inDaysDT da (promoteWithZone db.date db.time da.offsetSeconds da.zone))
  | .date _, .localTime _ | .localTime _, .date _ | .date _, .time _ | .time _, .date _
  | .localTime _, .localDateTime _ | .localDateTime _, .localTime _
  | .localTime _, .dateTime _ | .dateTime _, .localTime _
  | .time _, .localDateTime _ | .localDateTime _, .time _
  | .time _, .dateTime _ | .dateTime _, .time _
  | .localTime _, .localTime _ | .time _, .time _ | .localTime _, .time _ | .time _, .localTime _ =>
    .ok ⟨0, 0, 0, 0⟩
  | _, _ => .error s!"duration.inDays: incompatible types {a.typeName} and {b.typeName}"

private def inSecsLDT (da db : CypherLocalDateTime) : CypherDuration :=
  let dayNanos : Int := 86400000000000
  let diff := (Temporal.dateToEpochDays db.date - Temporal.dateToEpochDays da.date) * dayNanos +
              (Temporal.localTimeToNanos db.time - Temporal.localTimeToNanos da.time)
  Temporal.normDuration 0 0 0 diff

private def durationInSecondsVal (a b : Value) : Result CypherDuration :=
  match a, b with
  | .localTime ta, .localTime tb => .ok (Temporal.durationBetweenLocalTimes ta tb)
  | .time ta, .time tb => .ok (Temporal.durationBetweenTimes ta tb)
  | .date da, .date db => .ok (Temporal.normDuration 0 0 ((Temporal.dateToEpochDays db - Temporal.dateToEpochDays da) * 86400) 0)
  | .localDateTime da, .localDateTime db => .ok (inSecsLDT da db)
  | .dateTime da, .dateTime db => .ok (inSecsDT da db)
  | .date da, .localDateTime db => .ok (inSecsLDT ⟨da, ⟨0, 0, 0, 0⟩⟩ db)
  | .localDateTime da, .date db => .ok (inSecsLDT da ⟨db, ⟨0, 0, 0, 0⟩⟩)
  | .date da, .dateTime db => .ok (inSecsDT (promoteWithZone da ⟨0, 0, 0, 0⟩ db.offsetSeconds db.zone) db)
  | .dateTime da, .date db => .ok (inSecsDT da (promoteWithZone db ⟨0, 0, 0, 0⟩ da.offsetSeconds da.zone))
  | .localDateTime da, .dateTime db => .ok (inSecsDT (promoteWithZone da.date da.time db.offsetSeconds db.zone) db)
  | .dateTime da, .localDateTime db => .ok (inSecsDT da (promoteWithZone db.date db.time da.offsetSeconds da.zone))
  | .localTime ta, .time tb => .ok (Temporal.durationBetweenLocalTimes ta tb.localTime)
  | .time ta, .localTime tb => .ok (Temporal.durationBetweenLocalTimes ta.localTime tb)
  | .date _, .localTime tb => .ok (Temporal.durationBetweenLocalTimes ⟨0, 0, 0, 0⟩ tb)
  | .localTime ta, .date _ => .ok (Temporal.durationBetweenLocalTimes ta ⟨0, 0, 0, 0⟩)
  | .date _, .time tb => .ok (Temporal.durationBetweenLocalTimes ⟨0, 0, 0, 0⟩ tb.localTime)
  | .time ta, .date _ => .ok (Temporal.durationBetweenLocalTimes ta.localTime ⟨0, 0, 0, 0⟩)
  | .localTime ta, .localDateTime db => .ok (Temporal.durationBetweenLocalTimes ta db.time)
  | .localDateTime da, .localTime tb => .ok (Temporal.durationBetweenLocalTimes da.time tb)
  | .localTime ta, .dateTime db => .ok (inSecsDT (promoteWithZone db.date ta db.offsetSeconds db.zone) db)
  | .dateTime da, .localTime tb => .ok (inSecsDT da (promoteWithZone da.date tb da.offsetSeconds da.zone))
  | .time ta, .localDateTime db => .ok (Temporal.durationBetweenLocalTimes ta.localTime db.time)
  | .localDateTime da, .time tb => .ok (Temporal.durationBetweenLocalTimes da.time tb.localTime)
  | .time ta, .dateTime db => .ok (Temporal.durationBetweenTimes ta ⟨db.time, db.offsetSeconds⟩)
  | .dateTime da, .time tb => .ok (Temporal.durationBetweenTimes ⟨da.time, da.offsetSeconds⟩ tb)
  | _, _ => .error s!"duration.inSeconds: incompatible types {a.typeName} and {b.typeName}"

/-- A scalar function call. `name` is lower-cased by the caller. -/
def callFn (G : Graph) (name : String) (args : List Value) : Result Value :=
  match name, args with
  | "coalesce", vs => .ok ((vs.find? (!·.isNull)).getD .null)
  | "exists", [v] => .ok (.bool !v.isNull)
  -- lists
  | "head", [.null] => .ok .null
  | "head", [.list xs] => .ok (xs.headD .null)
  | "last", [.null] => .ok .null
  | "last", [.list xs] => .ok (xs.getLastD .null)
  | "tail", [.null] => .ok .null
  | "tail", [.list xs] => .ok (.list xs.tail)
  | "size", [.null] => .ok .null
  | "size", [.list xs] => .ok (.int xs.length)
  | "size", [.string s] => .ok (.int s.length)
  | "length", [.null] => .ok .null
  | "length", [.path _ steps] => .ok (.int steps.length)
  | "length", [.string s] => .ok (.int s.length)
  | "reverse", [.null] => .ok .null
  | "reverse", [.list xs] => .ok (.list xs.reverse)
  | "reverse", [.string s] => .ok (.string (String.mk s.toList.reverse))
  | "range", [.int a, .int b] => .ok (.list (range a b 1 ((b - a).toNat + 1)))
  | "range", [.int a, .int b, .int st] =>
    if st = 0 then .error "range: step must not be zero"
    else .ok (.list (range a b st (((b - a) / st).toNat + 1)))
  -- graph
  | "id", [.null] => .ok .null
  | "id", [.node i] => .ok (.int i)
  | "id", [.rel i] => .ok (.int i)
  | "labels", [.null] => .ok .null
  | "labels", [.node i] =>
    .ok (.list (((G.node? i).map (·.labels)).getD [] |>.map Value.string))
  | "type", [.null] => .ok .null
  | "type", [.rel i] => .ok (((G.rel? i).map (fun r => Value.string r.type)).getD .null)
  | "properties", [.null] => .ok .null
  | "properties", [.node i] => .ok (mkMap (((G.node? i).map (·.props)).getD []))
  | "properties", [.rel i] => .ok (mkMap (((G.rel? i).map (·.props)).getD []))
  | "properties", [.map es] => .ok (.map es)
  | "keys", [.null] => .ok .null
  | "keys", [.node i] =>
    .ok (.list ((((G.node? i).map (·.props)).getD []).map (fun p => Value.string p.1)))
  | "keys", [.rel i] =>
    .ok (.list ((((G.rel? i).map (·.props)).getD []).map (fun p => Value.string p.1)))
  | "keys", [.map es] => .ok (.list (es.map (fun p => Value.string p.1)))
  | "startnode", [.null] => .ok .null
  | "startnode", [.rel i] => .ok (((G.rel? i).map (fun r => Value.node r.src)).getD .null)
  | "endnode", [.null] => .ok .null
  | "endnode", [.rel i] => .ok (((G.rel? i).map (fun r => Value.node r.dst)).getD .null)
  | "nodes", [.null] => .ok .null
  | "nodes", [.path s steps] => .ok (.list (pathNodes s steps))
  | "relationships", [.null] => .ok .null
  | "relationships", [.path _ steps] => .ok (.list (pathRels steps))
  -- conversion
  | "toboolean", [.null] => .ok .null
  | "toboolean", [.bool b] => .ok (.bool b)
  | "toboolean", [.string s] =>
    .ok (match s.trim.toLower with | "true" => .bool true | "false" => .bool false | _ => .null)
  | "tointeger", [.null] => .ok .null
  | "tointeger", [.int i] => .ok (.int i)
  | "tointeger", [.float f] => .ok ((floatToInt? f).map Value.int |>.getD .null)
  | "tointeger", [.string s] => .ok (match parseIntStr s with
      | some i => .int i
      | none => ((parseFloatStr s).bind floatToInt?).map Value.int |>.getD .null)
  | "tofloat", [.null] => .ok .null
  | "tofloat", [.int i] => .ok (.float (Float.ofInt i))
  | "tofloat", [.float f] => .ok (.float f)
  | "tofloat", [.string s] => .ok ((parseFloatStr s).map Value.float |>.getD .null)
  | "tostring", [.null] => .ok .null
  | "tostring", [.string s] => .ok (.string s)
  | "tostring", [.int i] => .ok (.string (toString i))
  | "tostring", [.float f] => .ok (.string (floatToString f))
  | "tostring", [.bool b] => .ok (.string (if b then "true" else "false"))
  | "tostring", [.date d] => .ok (.string (Temporal.formatDate d))
  | "tostring", [.localTime t] => .ok (.string (Temporal.formatLocalTime t))
  | "tostring", [.time t] => .ok (.string (Temporal.formatTime t))
  | "tostring", [.localDateTime dt] => .ok (.string (Temporal.formatLocalDateTime dt))
  | "tostring", [.dateTime dt] => .ok (.string (Temporal.formatDateTime dt))
  | "tostring", [.duration d] => .ok (.string (Temporal.formatDuration d))
  -- temporal constructors & clock functions
  | "date", [] | "date.transaction", [] | "date.statement", [] | "date.realtime", [] =>
    .ok (.date fixedClockDate)
  | "date", [.null] | "date.transaction", [.null] | "date.statement", [.null] | "date.realtime", [.null] =>
    .ok .null
  | "date.transaction", [.string _] | "date.statement", [.string _] | "date.realtime", [.string _] =>
    .ok (.date fixedClockDate)
  | "date", [.date d] => .ok (.date d)
  | "date", [.localDateTime dt] => .ok (.date dt.date)
  | "date", [.dateTime dt] => .ok (.date dt.date)
  | "date", [.string s] =>
    match Temporal.parseDateStr s with
    | some d => .ok (.date d)
    | none => .error s!"invalid date string: {s}"
  | "date", [.map es] => do .ok (.date (← buildDateFromMap es))
  | "localtime", [] | "localtime.transaction", [] | "localtime.statement", [] | "localtime.realtime", [] =>
    .ok (.localTime fixedClockTime)
  | "localtime", [.null] | "localtime.transaction", [.null] | "localtime.statement", [.null] | "localtime.realtime", [.null] =>
    .ok .null
  | "localtime.transaction", [.string _] | "localtime.statement", [.string _] | "localtime.realtime", [.string _] =>
    .ok (.localTime fixedClockTime)
  | "localtime", [.localTime t] => .ok (.localTime t)
  | "localtime", [.time t] => .ok (.localTime t.localTime)
  | "localtime", [.localDateTime dt] => .ok (.localTime dt.time)
  | "localtime", [.dateTime dt] => .ok (.localTime dt.time)
  | "localtime", [.string s] =>
    match Temporal.parseLocalTimeStr s with
    | some t => .ok (.localTime t)
    | none => .error s!"invalid localtime string: {s}"
  | "localtime", [.map es] => do .ok (.localTime (← buildLocalTimeFromMap es))
  | "time", [] | "time.transaction", [] | "time.statement", [] | "time.realtime", [] =>
    .ok (.time ⟨fixedClockTime, 0⟩)
  | "time", [.null] | "time.transaction", [.null] | "time.statement", [.null] | "time.realtime", [.null] =>
    .ok .null
  | "time.transaction", [.string tz] | "time.statement", [.string tz] | "time.realtime", [.string tz] =>
    match Temporal.parseOffsetStr tz with
    | some off => .ok (.time ⟨fixedClockTime, off⟩)
    | none => .ok (.time ⟨fixedClockTime, (Temporal.ianaOffsetSeconds tz fixedClockDate fixedClockTime).getD 0⟩)
  | "time", [.time t] => .ok (.time t)
  | "time", [.dateTime dt] => .ok (.time ⟨dt.time, dt.offsetSeconds⟩)
  | "time", [.localDateTime dt] => .ok (.time ⟨dt.time, 0⟩)
  | "time", [.localTime t] => .ok (.time ⟨t, 0⟩)
  | "time", [.string s] =>
    match Temporal.parseTimeStr s with
    | some t => .ok (.time t)
    | none => .error s!"invalid time string: {s}"
  | "time", [.map es] => do
    let off ← resolveTimezoneForTime es
    let es' := match extractZoneBase es, (← mapOptStr es "timezone") with
      | some (oldOff, _), some _ =>
        match extractLocalTimeBase es with
        | .ok (some bt) =>
          let shifted := Temporal.nanosToLocalTime (Temporal.localTimeToNanos bt + (off - oldOff) * 1000000000)
          ("time", .localTime shifted) :: (es.filter fun p => p.1 != "time" && p.1 != "datetime")
        | _ => es
      | _, _ => es
    let lt ← buildLocalTimeFromMap es'
    .ok (.time ⟨lt, off⟩)
  | "localdatetime", [] | "localdatetime.transaction", [] | "localdatetime.statement", [] | "localdatetime.realtime", [] =>
    .ok (.localDateTime ⟨fixedClockDate, fixedClockTime⟩)
  | "localdatetime", [.null] | "localdatetime.transaction", [.null] | "localdatetime.statement", [.null] | "localdatetime.realtime", [.null] =>
    .ok .null
  | "localdatetime.transaction", [.string _] | "localdatetime.statement", [.string _] | "localdatetime.realtime", [.string _] =>
    .ok (.localDateTime ⟨fixedClockDate, fixedClockTime⟩)
  | "localdatetime", [.localDateTime dt] => .ok (.localDateTime dt)
  | "localdatetime", [.dateTime dt] => .ok (.localDateTime ⟨dt.date, dt.time⟩)
  | "localdatetime", [.date d] => .ok (.localDateTime ⟨d, ⟨0, 0, 0, 0⟩⟩)
  | "localdatetime", [.string s] =>
    match Temporal.parseLocalDateTimeStr s with
    | some dt => .ok (.localDateTime dt)
    | none => .error s!"invalid localdatetime string: {s}"
  | "localdatetime", [.map es] => do
    let d ← buildDateFromMap es
    let t ← buildLocalTimeFromMap es
    .ok (.localDateTime ⟨d, t⟩)
  | "datetime", [] | "datetime.transaction", [] | "datetime.statement", [] | "datetime.realtime", [] =>
    .ok (.dateTime ⟨fixedClockDate, fixedClockTime, 0, none⟩)
  | "datetime", [.null] | "datetime.transaction", [.null] | "datetime.statement", [.null] | "datetime.realtime", [.null] =>
    .ok .null
  | "datetime.transaction", [.string tz] | "datetime.statement", [.string tz] | "datetime.realtime", [.string tz] => do
    let (off, z) ← resolveTimezoneForDateTime [("timezone", .string tz)] fixedClockDate fixedClockTime
    .ok (.dateTime ⟨fixedClockDate, fixedClockTime, off, z⟩)
  | "datetime", [.dateTime dt] => .ok (.dateTime dt)
  | "datetime", [.localDateTime dt] => .ok (.dateTime ⟨dt.date, dt.time, 0, none⟩)
  | "datetime", [.date d] => .ok (.dateTime ⟨d, ⟨0, 0, 0, 0⟩, 0, none⟩)
  | "datetime", [.string s] =>
    match Temporal.parseDateTimeStr s with
    | some dt => .ok (.dateTime dt)
    | none => .error s!"invalid datetime string: {s}"
  | "datetime", [.map es] => do
    let epSec ← mapOptInt es "epochSeconds"
    let epMs ← mapOptInt es "epochMillis"
    if let some s := epSec then
      let ns := (← mapOptInt es "nanosecond").getD 0
      let tz ← mapOptStr es "timezone"
      .ok (.dateTime (← buildDateTimeFromEpoch s ns tz))
    else if let some ms := epMs then
      let tz ← mapOptStr es "timezone"
      let s := Int.ediv ms 1000
      let ns := Int.emod ms 1000 * 1000000
      .ok (.dateTime (← buildDateTimeFromEpoch s ns tz))
    else
      let tzOpt ← mapOptStr es "timezone"
      match extractZoneBase es, tzOpt with
      | some (oldOff, oldZone), some tz =>
        let baseDate ← buildDateFromMap es
        let baseTime := (← extractLocalTimeBase es).getD ⟨0, 0, 0, 0⟩
        let effOldOff := match oldZone with
          | some zn => (Temporal.ianaOffsetSeconds zn baseDate baseTime).getD oldOff
          | none => oldOff
        let baseEpochNanos := Temporal.dateTimeToEpochNanos ⟨baseDate, baseTime, effOldOff, none⟩
        let shifted ← buildDateTimeFromEpoch 0 baseEpochNanos (some tz)
        let esOverrides := es.filter fun p => p.1 != "date" && p.1 != "time" && p.1 != "datetime"
        let d ← buildDateFromMap (("date", .date shifted.date) :: esOverrides)
        let t ← buildLocalTimeFromMap (("time", .localTime shifted.time) :: esOverrides)
        let (off, z) ← resolveTimezoneForDateTime es d t
        .ok (.dateTime ⟨d, t, off, z⟩)
      | _, _ =>
        let d ← buildDateFromMap es
        let t ← buildLocalTimeFromMap es
        let (off, z) ← resolveTimezoneForDateTime es d t
        .ok (.dateTime ⟨d, t, off, z⟩)
  | "datetime.fromepoch", [.null, _] | "datetime.fromepoch", [_, .null] => .ok .null
  | "datetime.fromepoch", [.int s, .int ns] => do
    .ok (.dateTime (← buildDateTimeFromEpoch s ns none))
  | "datetime.fromepoch", [.float s, .int ns] => do
    .ok (.dateTime (← buildDateTimeFromEpoch s.toInt64.toInt ns none))
  | "datetime.fromepochmillis", [.null] => .ok .null
  | "datetime.fromepochmillis", [.int ms] => do
    let s := Int.ediv ms 1000
    let ns := Int.emod ms 1000 * 1000000
    .ok (.dateTime (← buildDateTimeFromEpoch s ns none))
  | "duration", [.null] => .ok .null
  | "duration", [.duration d] => .ok (.duration d)
  | "duration", [.string s] =>
    match Temporal.parseDurationStr s with
    | some d => .ok (.duration d)
    | none => .error s!"invalid duration string: {s}"
  | "duration", [.map es] => do .ok (.duration (← buildDurationFromMap es))
  -- temporal truncation
  | "date.truncate", [.null, _] | "date.truncate", [_, .null]
  | "date.truncate", [.null, _, _] | "date.truncate", [_, .null, _] => .ok .null
  | "date.truncate", [.string u, v] => truncateDateFn u v []
  | "date.truncate", [.string u, v, .map adj] => truncateDateFn u v adj
  | "localtime.truncate", [.null, _] | "localtime.truncate", [_, .null]
  | "localtime.truncate", [.null, _, _] | "localtime.truncate", [_, .null, _] => .ok .null
  | "localtime.truncate", [.string u, v] => truncateLocalTimeFn u v []
  | "localtime.truncate", [.string u, v, .map adj] => truncateLocalTimeFn u v adj
  | "time.truncate", [.null, _] | "time.truncate", [_, .null]
  | "time.truncate", [.null, _, _] | "time.truncate", [_, .null, _] => .ok .null
  | "time.truncate", [.string u, v] => truncateTimeFn u v []
  | "time.truncate", [.string u, v, .map adj] => truncateTimeFn u v adj
  | "localdatetime.truncate", [.null, _] | "localdatetime.truncate", [_, .null]
  | "localdatetime.truncate", [.null, _, _] | "localdatetime.truncate", [_, .null, _] => .ok .null
  | "localdatetime.truncate", [.string u, v] => truncateLocalDateTimeFn u v []
  | "localdatetime.truncate", [.string u, v, .map adj] => truncateLocalDateTimeFn u v adj
  | "datetime.truncate", [.null, _] | "datetime.truncate", [_, .null]
  | "datetime.truncate", [.null, _, _] | "datetime.truncate", [_, .null, _] => .ok .null
  | "datetime.truncate", [.string u, v] => truncateDateTimeFn u v []
  | "datetime.truncate", [.string u, v, .map adj] => truncateDateTimeFn u v adj
  -- duration.between / inMonths / inDays / inSeconds
  | "duration.between", [.null, _] | "duration.between", [_, .null] => .ok .null
  | "duration.between", [a, b] => do .ok (.duration (← durationBetweenVal a b))
  | "duration.inmonths", [.null, _] | "duration.inmonths", [_, .null] => .ok .null
  | "duration.inmonths", [a, b] => do .ok (.duration (← durationInMonthsVal a b))
  | "duration.indays", [.null, _] | "duration.indays", [_, .null] => .ok .null
  | "duration.indays", [a, b] => do .ok (.duration (← durationInDaysVal a b))
  | "duration.inseconds", [.null, _] | "duration.inseconds", [_, .null] => .ok .null
  | "duration.inseconds", [a, b] => do .ok (.duration (← durationInSecondsVal a b))
  -- math
  | "abs", [.null] => .ok .null
  | "abs", [.int i] => checkInt i.natAbs
  | "abs", [.float f] => .ok (.float f.abs)
  | "sign", [.null] => .ok .null
  | "sign", [.int i] => .ok (.int i.sign)
  | "sign", [.float f] => .ok (.int (if f > 0 then 1 else if f < 0 then -1 else 0))
  | "ceil", vs => mathFn "ceil" Float.ceil vs
  | "floor", vs => mathFn "floor" Float.floor vs
  | "round", vs => mathFn "round" (fun x => (x + 0.5).floor) vs
  | "sqrt", vs => mathFn "sqrt" Float.sqrt vs
  | "exp", vs => mathFn "exp" Float.exp vs
  | "log", vs => mathFn "log" Float.log vs
  | "log10", vs => mathFn "log10" Float.log10 vs
  | "sin", vs => mathFn "sin" Float.sin vs
  | "cos", vs => mathFn "cos" Float.cos vs
  | "tan", vs => mathFn "tan" Float.tan vs
  | "cot", vs => mathFn "cot" (fun x => 1.0 / Float.tan x) vs
  | "asin", vs => mathFn "asin" Float.asin vs
  | "acos", vs => mathFn "acos" Float.acos vs
  | "atan", vs => mathFn "atan" Float.atan vs
  | "degrees", vs => mathFn "degrees" (fun x => x * 180.0 / pi) vs
  | "radians", vs => mathFn "radians" (fun x => x * pi / 180.0) vs
  | "haversin", vs => mathFn "haversin" (fun x => (1.0 - Float.cos x) / 2.0) vs
  | "atan2", [.null, _] | "atan2", [_, .null] => .ok .null
  | "atan2", [a, b] => do
    let y ← numArg "atan2" a; let x ← numArg "atan2" b; pure (.float (Float.atan2 y x))
  | "e", [] => .ok (.float (Float.exp 1.0))
  | "pi", [] => .ok (.float pi)
  | "rand", [] => .error "rand() is nondeterministic and not modeled"
  -- strings
  | "tolower", [.null] => .ok .null
  | "tolower", [.string s] => .ok (.string s.toLower)
  | "toupper", [.null] => .ok .null
  | "toupper", [.string s] => .ok (.string s.toUpper)
  | "trim", [.null] => .ok .null
  | "trim", [.string s] => .ok (.string s.trim)
  | "ltrim", [.null] => .ok .null
  | "ltrim", [.string s] => .ok (.string s.trimLeft)
  | "rtrim", [.null] => .ok .null
  | "rtrim", [.string s] => .ok (.string s.trimRight)
  | "left", [.null, _] => .ok .null
  | "left", [.string s, .int n] =>
    if n < 0 then .error "left: negative length" else .ok (.string (String.mk (s.toList.take n.toNat)))
  | "right", [.null, _] => .ok .null
  | "right", [.string s, .int n] =>
    if n < 0 then .error "right: negative length"
    else .ok (.string (String.mk (s.toList.drop (s.length - n.toNat))))
  | "substring", [.null, _] | "substring", [.null, _, _] => .ok .null
  | "substring", [.string s, .int a] =>
    if a < 0 then .error "substring: negative start" else .ok (.string (strSubstring s a.toNat none))
  | "substring", [.string s, .int a, .int l] =>
    if a < 0 || l < 0 then .error "substring: negative argument"
    else .ok (.string (strSubstring s a.toNat (some l.toNat)))
  | "replace", [.null, _, _] | "replace", [_, .null, _] | "replace", [_, _, .null] => .ok .null
  | "replace", [.string s, .string a, .string b] => .ok (.string (strReplace s a b))
  | "split", [.null, _] | "split", [_, .null] => .ok .null
  | "split", [.string s, .string d] => .ok (.list ((s.splitOn d).map Value.string))
  | n, vs => .error s!"unknown function {n}/{vs.length} or wrong argument types"

end CypherLean.Cypher
