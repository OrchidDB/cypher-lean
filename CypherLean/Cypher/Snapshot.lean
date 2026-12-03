import CypherLean.Cypher.Run
import CypherLean.Cypher.Parser
import Std.Data.HashSet

/-! The durable graph snapshot carries element identity and value types across queries. -/

namespace CypherLean.Cypher

open Wire

private partial def storedValue (graph : Graph) : Value → WireValue
  | .list values => WireValue.tag "list" [("values", toWire (values.map (storedValue graph)))]
  | .map entries => WireValue.tag "map" [("entries", toWire (entries.map fun (k, v) => (k, storedValue graph v)))]
  | .node id => WireValue.tag "node" [("id", toWire id)]
  | .rel id => WireValue.tag "relationship" [("id", toWire id)]
  | .path start steps => WireValue.tag "path" [("start", toWire start), ("steps", toWire steps)]
  | scalar => render graph scalar

private partial def restoreValue (wire : WireValue) : Except String Value := do
  let temporal {α : Type} (key : String) (parse : String → Option α) (wrap : α → Value) := do
    let text ← str wire key
    let some parsed := parse text | throw s!"invalid snapshot value for {key}"
    pure (wrap parsed)
  match wire with
  | .obj [(tag, body)] =>
    match tag with
    | "list" => pure (.list (← (← arr body "values").toList.mapM restoreValue))
    | "map" => pure (.map (← (← arr body "entries").toList.mapM fun entry => do
        let (key, value) ← pair entry
        pure (← key.getStr?, ← restoreValue value)))
    | "node" => pure (.node (← (← field body "id").getNat?))
    | "relationship" => pure (.rel (← (← field body "id").getNat?))
    | "path" =>
      let steps ← (← arr body "steps").toList.mapM fun step => do
        let (id, next) ← pair step
        pure (← id.getNat?, ← next.getNat?)
      pure (.path (← (← field body "start").getNat?) steps)
    | "$date" => temporal tag Temporal.parseDateStr .date
    | "$localtime" => temporal tag Temporal.parseLocalTimeStr .localTime
    | "$time" => temporal tag Temporal.parseTimeStr .time
    | "$localdatetime" => temporal tag Temporal.parseLocalDateTimeStr .localDateTime
    | "$datetime" => temporal tag Temporal.parseDateTimeStr .dateTime
    | "$duration" => temporal tag Temporal.parseDurationStr .duration
    | _ => value wire
  | _ => value wire

private def encode (snapshot : Snapshot) : WireValue :=
  let properties (props : List (String × Value)) :=
    toWire (props.map fun (k, v) => (k, storedValue snapshot.graph v))
  let nodes := snapshot.graph.nodes.map fun n => WireValue.mkObj [
    ("id", toWire n.id), ("labels", toWire n.labels), ("properties", properties n.props)]
  let rels := snapshot.graph.rels.map fun r => WireValue.mkObj [
    ("id", toWire r.id), ("type", toWire r.type), ("src", toWire r.src), ("dst", toWire r.dst),
    ("properties", properties r.props)]
  WireValue.mkObj [("format", toWire (1 : Nat)), ("next_id", toWire snapshot.nextId),
    ("nodes", toWire nodes), ("relationships", toWire rels)]

private def decode (wire : WireValue) : Except String Snapshot := do
  if wire == .null then return ⟨⟨[], [], []⟩, 1⟩
  let readNat (record : WireValue) (key : String) := field record key >>= WireValue.getNat?
  unless (← readNat wire "format") == 1 do throw "unsupported graph snapshot format"
  let properties (record : WireValue) := (arr record "properties") >>= fun props =>
    props.toList.mapM fun entry => do
      let (key, value) ← pair entry
      pure (← key.getStr?, ← restoreValue value)
  let nodes : List NodeRec ← (← arr wire "nodes").toList.mapM fun node => do
    pure ⟨← readNat node "id", ← strs node "labels", ← properties node⟩
  let rels : List RelRec ← (← arr wire "relationships").toList.mapM fun rel => do
    pure ⟨← readNat rel "id", ← str rel "type", ← readNat rel "src", ← readNat rel "dst", ← properties rel⟩
  let nextId ← readNat wire "next_id"
  let nodeIds : Std.HashSet Nat := Std.HashSet.ofList (nodes.map (·.id))
  let ids := nodes.map (·.id) ++ rels.map (·.id)
  unless ids.length == (Std.HashSet.ofList ids).size && ids.all (· < nextId) &&
      rels.all (fun rel => nodeIds.contains rel.src && nodeIds.contains rel.dst) do
    throw "invalid graph identities in stored snapshot"
  return ⟨⟨nodes, rels, []⟩, nextId⟩

/-- Execute a query against a durable snapshot. Only successful changes produce a replacement. -/
def executeSnapshotRequest (request : WireValue) : Except String WireValue := do
  let source ← str request "query"
  let query ← match parseWireDiagnostic source with
    | .error error => return WireValue.mkObj [
        ("parse_error", toWire error.message), ("parse_error_code", toWire error.code)]
    | .ok ast => query ast
  let parameters ← match (opt request "params").getD .null with
    | .obj fields => fields.mapM fun (key, value) => do pure (key, ← restoreValue value)
    | .null => pure []
    | _ => throw "parameters must be an object"
  let procedures ← match opt request "procedures" with
    | none => pure []
    | some values => do (← values.getArr?).toList.mapM (tableProcWith restoreValue)
  let signatures : ProcSigs := fun name =>
    (procedures.find? (·.name.toLower == name)).map fun p => (p.inputs, p.inputTypes, p.outputs)
  let columns ← match checkWithParams signatures (parameters.map (·.1)) query with
    | .error code => return WireValue.mkObj [("compile_error", toWire code)]
    | .ok columns => pure columns
  let state ← decode ((opt request "state").getD .null)
  let seed ← (field request "seed" >>= WireValue.getNat?)
  match execSnapshot parameters (tableProcs parameters procedures) state seed query with
  | .error error =>
    pure (runtimeFailure error)
  | .ok (next, rows) =>
    let encoded := encode next
    let change := if encode state == encoded then [] else [("state", encoded)]
    pure (WireValue.mkObj (scenarioRows next.graph columns rows ++ change))

end CypherLean.Cypher
