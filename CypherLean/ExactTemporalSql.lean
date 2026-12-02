import CypherLean.Mapping

/-! PostgreSQL expressions for the exact temporal carrier used by the mapped SQL backend. -/
namespace CypherLean

private def jsonCarrier : Ty → Bool
  | .jsonb => true
  | .list item => jsonCarrier item
  | _ => false

def Mapping.hasJsonColumns (mapping : Mapping) : Bool :=
  mapping.tables.any fun t => t.columns.any (jsonCarrier ∘ (·.type))

end CypherLean

namespace CypherLean.Sql

private def field (value : String) (index : Nat) : String :=
  s!"({value} -> '$temporal' ->> {index})"

def exactRank (value : String) : String :=
  s!"(CASE WHEN jsonb_typeof({value} -> '$temporal' -> 0) = 'number' THEN {field value 0}::INT END)"

private def number (value : String) (index : Nat) : String :=
  field value index ++ "::NUMERIC"

def exactInstant (value : String) : String :=
  s!"ARRAY[{number value 1}, {number value 2}]"

def exactDate (value : String) : String :=
  s!"(SELECT CASE WHEN d IS NOT NULL THEN jsonb_build_object('$date', TO_CHAR(d, 'YYYY-MM-DD'), " ++
    "'$temporal', jsonb_build_array(9, (d - DATE 'epoch')::BIGINT * 86400, 0, 0, '')) END " ++
    s!"FROM (SELECT {value}::DATE AS d OFFSET 0) AS _date)"

private def parts (months days nanos : String) : String :=
  s!"(SELECT jsonb_build_object('$duration', 'P' || COALESCE(NULLIF(" ++
    "CASE WHEN TRUNC(m / 12) <> 0 THEN TRUNC(m / 12)::TEXT || 'Y' ELSE '' END || " ++
    "CASE WHEN MOD(m, 12) <> 0 THEN MOD(m, 12)::TEXT || 'M' ELSE '' END || " ++
    "CASE WHEN d <> 0 THEN d::TEXT || 'D' ELSE '' END || " ++
    "CASE WHEN n = 0 THEN '' ELSE 'T' || " ++
    "CASE WHEN TRUNC(n / 3600000000000) <> 0 THEN TRUNC(n / 3600000000000)::TEXT || 'H' ELSE '' END || " ++
    "CASE WHEN MOD(TRUNC(n / 60000000000), 60) <> 0 THEN MOD(TRUNC(n / 60000000000), 60)::TEXT || 'M' ELSE '' END || " ++
    "CASE WHEN MOD(n, 60000000000) = 0 THEN '' ELSE " ++
      "CASE WHEN n < 0 THEN '-' ELSE '' END || TRUNC(MOD(ABS(n), 60000000000) / 1000000000)::TEXT || " ++
      "CASE WHEN MOD(n, 1000000000) = 0 THEN '' ELSE '.' || " ++
        "RTRIM(LPAD(MOD(ABS(n), 1000000000)::TEXT, 9, '0'), '0') END || 'S' END END, ''), 'T0S'), " ++
    "'$temporal', jsonb_build_array(8, m, d, FLOOR(n / 1000000000), n - FLOOR(n / 1000000000) * 1000000000)) " ++
    s!"FROM (SELECT {months} AS m, {days} AS d, {nanos} AS n OFFSET 0) AS _duration)"

private def totalDurationNanos (value : String) : String :=
  s!"({number value 3} * 1000000000 + {number value 4})"

private def durationScale (duration factor : String) : String :=
  "(SELECT " ++ parts "TRUNC(m)" "TRUNC(d)"
    (s!"TRUNC({totalDurationNanos duration} * f + (d - TRUNC(d)) * 86400000000000)") ++
  s!" FROM (SELECT ({factor}) AS f OFFSET 0) AS _scale " ++
  s!"CROSS JOIN LATERAL (SELECT {number duration 1} * f AS m) AS _mo " ++
  s!"CROSS JOIN LATERAL (SELECT {number duration 2} * f + (m - TRUNC(m)) * 30.436875 AS d) AS _day)"

private def clockText : String :=
  "TO_CHAR(TIMESTAMP 'epoch' + local_s * INTERVAL '1 second', 'HH24:MI') || " ++
  "CASE WHEN MOD(local_s, 60) = 0 AND ns = 0 THEN '' ELSE ':' || " ++
  "TO_CHAR(TIMESTAMP 'epoch' + local_s * INTERVAL '1 second', 'SS') || " ++
  "CASE WHEN ns = 0 THEN '' ELSE '.' || RTRIM(LPAD(ns::TEXT, 9, '0'), '0') END END"

private def offsetText : String :=
  "CASE WHEN off = 0 THEN 'Z' ELSE CASE WHEN off < 0 THEN '-' ELSE '+' END || " ++
  "LPAD((ABS(off) / 3600)::TEXT, 2, '0') || ':' || LPAD((ABS(off) / 60 % 60)::TEXT, 2, '0') || " ++
  "CASE WHEN ABS(off) % 60 = 0 THEN '' ELSE ':' || LPAD((ABS(off) % 60)::TEXT, 2, '0') END END"

def exactComponent (key : String) : Option String := do
  let family := exactRank "_v"
  let seconds := number "_v" 1
  let nanos := number "_v" 2
  let off := number "_v" 3
  let clock := s!"MOD(MOD({seconds} + {off}, 86400) + 86400, 86400)"
  let timePart := fun value => s!"CASE WHEN {family} BETWEEN 10 AND 13 THEN {value} END"
  let epochPart := fun value => s!"CASE WHEN {family} = 13 THEN {value} END"
  let offsetPart := fun value => s!"CASE WHEN {family} IN (11, 13) THEN {value} END"
  let offset := s!"(SELECT {offsetText} FROM (SELECT {off}::INT AS off) AS _tz)"
  match key with
  | "hour" => some (timePart s!"TRUNC({clock} / 3600)")
  | "minute" => some (timePart s!"MOD(TRUNC({clock} / 60), 60)")
  | "second" => some (timePart s!"MOD({clock}, 60)")
  | "nanosecond" => some (timePart nanos)
  | "microsecond" => some (timePart s!"TRUNC({nanos} / 1000)")
  | "millisecond" => some (timePart s!"TRUNC({nanos} / 1000000)")
  | "epochSeconds" => some (epochPart seconds)
  | "epochMillis" => some (epochPart s!"({seconds} * 1000 + TRUNC({nanos} / 1000000))")
  | "offsetSeconds" => some (offsetPart off)
  | "offsetMinutes" => some (offsetPart s!"TRUNC({off} / 60)")
  | "offset" => some (offsetPart offset)
  | "timezone" => some (offsetPart s!"COALESCE(NULLIF({field "_v" 4}, ''), {offset})")
  | _ => none

private def dateAndDuration (value duration sign : String) : String :=
  "(SELECT jsonb_build_object(CASE family WHEN 9 THEN '$date' WHEN 10 THEN '$localtime' " ++
  "WHEN 11 THEN '$time' WHEN 12 THEN '$localdatetime' ELSE '$datetime' END, " ++
  "CASE WHEN family IN (9, 12, 13) THEN TO_CHAR(DATE 'epoch' + FLOOR(local_s / 86400.0)::INT, 'YYYY-MM-DD') " ++
    "|| CASE WHEN family = 9 THEN '' ELSE 'T' END ELSE '' END || " ++
  s!"CASE WHEN family = 9 THEN '' ELSE {clockText} END || " ++
  s!"CASE WHEN family IN (11, 13) THEN {offsetText} ELSE '' END || " ++
  "CASE WHEN family = 13 AND zone <> '' THEN '[' || zone || ']' ELSE '' END, " ++
  "'$temporal', jsonb_build_array(family, CASE WHEN family = 9 THEN local_s ELSE local_s - off END, " ++
    "CASE WHEN family = 9 THEN 0 ELSE ns END, off, zone)) " ++
  s!"FROM (SELECT {exactRank value} AS family, {number value 1}::BIGINT AS seconds, " ++
    s!"{number value 2} AS fraction, {number value 3}::INT AS old_off, {field value 4} AS zone, " ++
    s!"({sign} * {number duration 1})::INT AS months, ({sign} * {number duration 2})::INT AS days, " ++
    s!"{sign} * {totalDurationNanos duration} AS delta OFFSET 0) AS _input " ++
  "CROSS JOIN LATERAL (SELECT seconds + old_off AS base_local) AS _wall " ++
  "CROSS JOIN LATERAL (SELECT CASE WHEN family IN (10, 11) THEN base_local ELSE " ++
    "(((DATE 'epoch' + FLOOR(base_local / 86400.0)::INT + MAKE_INTERVAL(months => months))::DATE " ++
    "- DATE 'epoch')::BIGINT + days) * 86400 + " ++
    "CASE WHEN family = 9 THEN (TRUNC(delta / 86400000000000) * 86400)::BIGINT " ++
    "ELSE base_local - FLOOR(base_local / 86400.0)::BIGINT * 86400 END END AS calendar_local) AS _cal " ++
  "CROSS JOIN LATERAL (SELECT CASE WHEN family = 13 AND zone <> '' THEN " ++
    "EXTRACT(EPOCH FROM ((TIMESTAMP 'epoch' + calendar_local * INTERVAL '1 second') AT TIME ZONE zone))::BIGINT " ++
    "ELSE calendar_local - old_off END AS calendar_utc) AS _base " ++
  "CROSS JOIN LATERAL (SELECT calendar_utc + CASE WHEN family = 9 THEN 0 " ++
    "ELSE FLOOR((fraction + delta) / 1000000000)::BIGINT END AS utc_seconds, " ++
    "CASE WHEN family = 9 THEN 0 ELSE fraction + delta - FLOOR((fraction + delta) / 1000000000) * 1000000000 END AS ns) AS _instant " ++
  "CROSS JOIN LATERAL (SELECT CASE WHEN family = 13 AND zone <> '' THEN EXTRACT(EPOCH FROM " ++
    "((TO_TIMESTAMP(utc_seconds) AT TIME ZONE zone) - (TO_TIMESTAMP(utc_seconds) AT TIME ZONE 'UTC')))::INT " ++
    "ELSE old_off END AS off) AS _offset " ++
  "CROSS JOIN LATERAL (SELECT CASE WHEN family IN (10, 11) THEN MOD(MOD(utc_seconds + off, 86400) + 86400, 86400) " ++
    "ELSE utc_seconds + off END AS local_s) AS _local)"

def exactArithmetic (op : ArithOp) (left right fallback : String) : String :=
  let a := exactRank "_a"
  let b := exactRank "_b"
  let operation := match op with
    | .add | .sub =>
      let sign := if op = ArithOp.add then "1" else "-1"
      let combine := fun i => s!"({number "_a" i} + {sign} * {number "_b" i})"
      s!"WHEN {a} = 8 AND {b} = 8 THEN {parts (combine 1) (combine 2)
        s!"({totalDurationNanos "_a"} + {sign} * {totalDurationNanos "_b"})"} " ++
      s!"WHEN {a} BETWEEN 9 AND 13 AND {b} = 8 THEN {dateAndDuration "_a" "_b" sign} " ++
      (if op = ArithOp.add then s!"WHEN {a} = 8 AND {b} BETWEEN 9 AND 13 THEN {dateAndDuration "_b" "_a" sign} " else "")
    | .mul | .div =>
      let n := fun s => "(" ++ s ++ " #>> '{}')::NUMERIC"
      let factor := if op = ArithOp.mul then n "_b" else s!"1::NUMERIC / ({n "_b"})"
      s!"WHEN {a} = 8 AND jsonb_typeof(_b) = 'number' THEN {durationScale "_a" factor} " ++
      (if op = ArithOp.mul then s!"WHEN {b} = 8 AND jsonb_typeof(_a) = 'number' THEN {durationScale "_b" (n "_a")} " else "")
    | _ => ""
  s!"(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL {operation}ELSE {fallback} END " ++
    s!"FROM (SELECT {left} AS _a, {right} AS _b OFFSET 0) AS _arith)"

end CypherLean.Sql
