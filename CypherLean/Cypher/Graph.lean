import CypherLean.Cypher.Value

/-!
# Property graphs

A property graph as openCypher defines it: nodes with any number of labels,
relationships with exactly one type, both with property maps. Node and
relationship ids are their identity.
-/

namespace CypherLean.Cypher

structure NodeRec where
  id : Nat
  labels : List String
  props : List (String × Value)
  deriving Repr, Inhabited

structure RelRec where
  id : Nat
  type : String
  src : Nat
  dst : Nat
  props : List (String × Value)
  deriving Repr, Inhabited

structure Graph where
  nodes : List NodeRec
  rels : List RelRec
  /-- Relationship types remain readable through bindings after DELETE in the same query. -/
  deletedRelTypes : List (Nat × String) := []
  deriving Repr, Inhabited

namespace Graph

def node? (G : Graph) (id : Nat) : Option NodeRec := G.nodes.find? (·.id == id)
def rel? (G : Graph) (id : Nat) : Option RelRec := G.rels.find? (·.id == id)

end Graph

/-- A map value with keys sorted and duplicate keys resolved to the last
occurrence, so that equal maps have equal representations. -/
def mkMap (entries : List (String × Value)) : Value :=
  let dedup := entries.foldl (fun acc (k, v) => (acc.filter (·.1 != k)) ++ [(k, v)]) []
  .map (dedup.mergeSort (fun a b => decide (a.1 ≤ b.1)))

/-- A property read: missing properties are `null`. -/
def lookupProp (props : List (String × Value)) (k : String) : Value :=
  (props.lookup k).getD .null

/-- Temporal property accessors (`.year`, `.month`, `.day`, `.hour`, ...). -/
def dateProp (d : CypherDate) : String → Value
  | "year" => .int d.year
  | "quarter" => .int (Temporal.quarter d)
  | "month" => .int d.month
  | "day" => .int d.day
  | "ordinalDay" => .int (Temporal.ordinalDay d)
  | "dayOfQuarter" => .int (Temporal.dayOfQuarter d)
  | "dayOfWeek" | "weekDay" => .int (Temporal.dayOfWeek d)
  | "week" => .int (Temporal.week d)
  | "weekYear" => .int (Temporal.weekYear d)
  | "epochDays" => .int (Temporal.dateToEpochDays d)
  | _ => .null

def localTimeProp (t : CypherLocalTime) : String → Value
  | "hour" => .int t.hour
  | "minute" => .int t.minute
  | "second" => .int t.second
  | "millisecond" => .int (t.nanosecond / 1000000)
  | "microsecond" => .int (t.nanosecond / 1000)
  | "nanosecond" => .int t.nanosecond
  | _ => .null

def durationProp (d : CypherDuration) : String → Value
  | "years" => .int (Int.tdiv d.months 12)
  | "quarters" => .int (Int.tdiv d.months 3)
  | "months" => .int d.months
  | "weeks" => .int (Int.tdiv d.days 7)
  | "days" => .int d.days
  | "hours" => .int (Int.tdiv d.seconds 3600)
  | "minutes" => .int (Int.tdiv d.seconds 60)
  | "seconds" => .int d.seconds
  | "milliseconds" => .int (d.seconds * 1000 + Int.tdiv d.nanoseconds 1000000)
  | "microseconds" => .int (d.seconds * 1000000 + Int.tdiv d.nanoseconds 1000)
  | "nanoseconds" => .int (d.seconds * 1000000000 + d.nanoseconds)
  | "monthsOfYear" => .int (Int.tmod d.months 12)
  | "quartersOfYear" => .int (Int.tmod (Int.tdiv d.months 3) 4)
  | "monthsOfQuarter" => .int (Int.tmod d.months 3)
  | "daysOfWeek" => .int (Int.tmod d.days 7)
  | "hoursOfDay" => .int (Int.tmod (Int.tdiv d.seconds 3600) 24)
  | "minutesOfHour" => .int (Int.tmod (Int.tdiv d.seconds 60) 60)
  | "secondsOfMinute" => .int (Int.tmod d.seconds 60)
  | "millisecondsOfSecond" => .int (Int.tdiv d.nanoseconds 1000000)
  | "microsecondsOfSecond" => .int (Int.tdiv d.nanoseconds 1000)
  | "nanosecondsOfSecond" => .int d.nanoseconds
  | _ => .null

/-- `v.k` on a node, relationship, map, or temporal value. -/
def propOf (G : Graph) : Value → String → Result Value
  | .null, _ => .ok .null
  | .node id, k => match G.node? id with
    | some n => .ok (lookupProp n.props k)
    | none => .error "DeletedEntityAccess"
  | .rel id, k => match G.rel? id with
    | some r => .ok (lookupProp r.props k)
    | none => .error "DeletedEntityAccess"
  | .map es, k => .ok (lookupProp es k)
  | .date d, k => .ok (dateProp d k)
  | .localTime t, k => .ok (localTimeProp t k)
  | .time t, k => .ok (match k with
      | "offset" | "timezone" => .string (Temporal.formatOffset t.offsetSeconds)
      | "offsetMinutes" => .int (Int.tdiv t.offsetSeconds 60)
      | "offsetSeconds" => .int t.offsetSeconds
      | _ => localTimeProp t.localTime k)
  | .localDateTime dt, k => .ok (match dateProp dt.date k with
      | .null => localTimeProp dt.time k
      | v => v)
  | .dateTime dt, k => .ok (match k with
      | "offset" => .string (Temporal.formatOffset dt.offsetSeconds)
      | "offsetMinutes" => .int (Int.tdiv dt.offsetSeconds 60)
      | "offsetSeconds" => .int dt.offsetSeconds
      | "timezone" => .string (dt.zone.getD (Temporal.formatOffset dt.offsetSeconds))
      | "epochSeconds" => .int (Int.ediv (Temporal.dateTimeToEpochNanos dt) 1000000000)
      | "epochMillis" => .int (Int.ediv (Temporal.dateTimeToEpochNanos dt) 1000000)
      | _ => match dateProp dt.date k with
        | .null => localTimeProp dt.time k
        | v => v)
  | .duration d, k => .ok (durationProp d k)
  | v, k => .error s!"cannot read property {k} of {v.typeName}"

end CypherLean.Cypher
