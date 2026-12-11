import CypherLean.GraphSemantics
import CypherLean.Cypher.Semantics

/-!
# Concrete Cypher scalar domain and graph embedding

Connects the independent openCypher specification (`Cypher.Graph`,
`Cypher.Value`) to the Graph IR semantics (`PGraph α`, `GVal α`, `Scalar α`).

1. `CypherScalar` is the concrete scalar domain (booleans, 64-bit ints, exact
   IEEE-754 float bit patterns, strings, temporal types, and scalar lists)
   implementing `Scalar CypherScalar` with `DecidableEq`.
2. `embedGraph : PGraph CypherScalar → Cypher.Graph` maps a table-backed
   property graph into an openCypher `Graph` with canonical node/relationship
   IDs (`0, 1, …`).
3. `ValRel G : Cypher.Value → GVal CypherScalar → Prop` relates specification
   values to Graph IR values, with commutation theorems for equality,
   comparison, ordering, equivalence, arithmetic, and property reads.
-/

namespace CypherLean.Elaborate

open CypherLean Cypher

/-! ## Concrete scalar domain for openCypher values -/

inductive CypherScalar where
  | bool (b : Bool)
  | int (i : Int)
  | floatBits (bits : UInt64)
  | string (s : String)
  | date (d : CypherDate)
  | localTime (t : CypherLocalTime)
  | time (t : CypherTime)
  | localDateTime (dt : CypherLocalDateTime)
  | dateTime (dt : CypherDateTime)
  | duration (d : CypherDuration)
  | arr (xs : List (Option CypherScalar))
  deriving Repr, Inhabited

mutual
def CypherScalar.decEq : (a b : CypherScalar) → Decidable (a = b)
  | .bool a, .bool b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.bool.inj e)
  | .int a, .int b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.int.inj e)
  | .floatBits a, .floatBits b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.floatBits.inj e)
  | .string a, .string b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.string.inj e)
  | .date a, .date b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.date.inj e)
  | .localTime a, .localTime b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.localTime.inj e)
  | .time a, .time b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.time.inj e)
  | .localDateTime a, .localDateTime b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.localDateTime.inj e)
  | .dateTime a, .dateTime b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.dateTime.inj e)
  | .duration a, .duration b => match _root_.decEq a b with | .isTrue h => .isTrue (h ▸ rfl) | .isFalse h => .isFalse fun e => h (CypherScalar.duration.inj e)
  | .arr xs, .arr ys => match CypherScalar.decEqOptList xs ys with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (CypherScalar.arr.inj e)
  | .bool _, .int _ | .bool _, .floatBits _ | .bool _, .string _ | .bool _, .date _ | .bool _, .localTime _ | .bool _, .time _ | .bool _, .localDateTime _ | .bool _, .dateTime _ | .bool _, .duration _ | .bool _, .arr _
  | .int _, .bool _ | .int _, .floatBits _ | .int _, .string _ | .int _, .date _ | .int _, .localTime _ | .int _, .time _ | .int _, .localDateTime _ | .int _, .dateTime _ | .int _, .duration _ | .int _, .arr _
  | .floatBits _, .bool _ | .floatBits _, .int _ | .floatBits _, .string _ | .floatBits _, .date _ | .floatBits _, .localTime _ | .floatBits _, .time _ | .floatBits _, .localDateTime _ | .floatBits _, .dateTime _ | .floatBits _, .duration _ | .floatBits _, .arr _
  | .string _, .bool _ | .string _, .int _ | .string _, .floatBits _ | .string _, .date _ | .string _, .localTime _ | .string _, .time _ | .string _, .localDateTime _ | .string _, .dateTime _ | .string _, .duration _ | .string _, .arr _
  | .date _, .bool _ | .date _, .int _ | .date _, .floatBits _ | .date _, .string _ | .date _, .localTime _ | .date _, .time _ | .date _, .localDateTime _ | .date _, .dateTime _ | .date _, .duration _ | .date _, .arr _
  | .localTime _, .bool _ | .localTime _, .int _ | .localTime _, .floatBits _ | .localTime _, .string _ | .localTime _, .date _ | .localTime _, .time _ | .localTime _, .localDateTime _ | .localTime _, .dateTime _ | .localTime _, .duration _ | .localTime _, .arr _
  | .time _, .bool _ | .time _, .int _ | .time _, .floatBits _ | .time _, .string _ | .time _, .date _ | .time _, .localTime _ | .time _, .localDateTime _ | .time _, .dateTime _ | .time _, .duration _ | .time _, .arr _
  | .localDateTime _, .bool _ | .localDateTime _, .int _ | .localDateTime _, .floatBits _ | .localDateTime _, .string _ | .localDateTime _, .date _ | .localDateTime _, .localTime _ | .localDateTime _, .time _ | .localDateTime _, .dateTime _ | .localDateTime _, .duration _ | .localDateTime _, .arr _
  | .dateTime _, .bool _ | .dateTime _, .int _ | .dateTime _, .floatBits _ | .dateTime _, .string _ | .dateTime _, .date _ | .dateTime _, .localTime _ | .dateTime _, .time _ | .dateTime _, .localDateTime _ | .dateTime _, .duration _ | .dateTime _, .arr _
  | .duration _, .bool _ | .duration _, .int _ | .duration _, .floatBits _ | .duration _, .string _ | .duration _, .date _ | .duration _, .localTime _ | .duration _, .time _ | .duration _, .localDateTime _ | .duration _, .dateTime _ | .duration _, .arr _
  | .arr _, .bool _ | .arr _, .int _ | .arr _, .floatBits _ | .arr _, .string _ | .arr _, .date _ | .arr _, .localTime _ | .arr _, .time _ | .arr _, .localDateTime _ | .arr _, .dateTime _ | .arr _, .duration _ =>
    .isFalse (by intro h; cases h)

def CypherScalar.decEqOpt : (a b : Option CypherScalar) → Decidable (a = b)
  | none, none => .isTrue rfl
  | none, some _ => .isFalse (by intro h; cases h)
  | some _, none => .isFalse (by intro h; cases h)
  | some a, some b => match CypherScalar.decEq a b with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (Option.some.inj e)

def CypherScalar.decEqOptList : (xs ys : List (Option CypherScalar)) → Decidable (xs = ys)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro h; cases h)
  | _ :: _, [] => .isFalse (by intro h; cases h)
  | x :: xs, y :: ys => match CypherScalar.decEqOpt x y, CypherScalar.decEqOptList xs ys with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (List.cons.inj e).1
    | _, .isFalse h => .isFalse fun e => h (List.cons.inj e).2
end

instance : DecidableEq CypherScalar := CypherScalar.decEq

mutual
def ofCypherScalar : CypherScalar → Value
  | .bool b => .bool b
  | .int i => .int i
  | .floatBits b => .float (Float.ofBits b)
  | .string s => .string s
  | .date d => .date d
  | .localTime t => .localTime t
  | .time t => .time t
  | .localDateTime dt => .localDateTime dt
  | .dateTime dt => .dateTime dt
  | .duration d => .duration d
  | .arr xs => .list (ofCypherScalarOptList xs)

def ofCypherScalarOpt : Option CypherScalar → Value
  | some s => ofCypherScalar s
  | none => .null

def ofCypherScalarOptList : List (Option CypherScalar) → List Value
  | [] => []
  | x :: xs => ofCypherScalarOpt x :: ofCypherScalarOptList xs
end

mutual
def toCypherScalar? : Value → Option CypherScalar
  | .bool b => some (.bool b)
  | .int i => some (.int i)
  | .float f => some (.floatBits f.toBits)
  | .string s => some (.string s)
  | .date d => some (.date d)
  | .localTime t => some (.localTime t)
  | .time t => some (.time t)
  | .localDateTime dt => some (.localDateTime dt)
  | .dateTime dt => some (.dateTime dt)
  | .duration d => some (.duration d)
  | .list xs => (toCypherScalarOptList? xs).map .arr
  | _ => none

def toCypherScalarOpt? : Value → Option (Option CypherScalar)
  | .null => some none
  | v => (toCypherScalar? v).map some

def toCypherScalarOptList? : List Value → Option (List (Option CypherScalar))
  | [] => some []
  | x :: xs => do
    let y ← toCypherScalarOpt? x
    let ys ← toCypherScalarOptList? xs
    pure (y :: ys)
end

def arithOpToCypher : CypherLean.ArithOp → Cypher.ArithOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .pow => .pow

def emptyGraph : Cypher.Graph := ⟨[], [], []⟩

instance : Scalar CypherScalar where
  ofLit
    | .null => none
    | .bool b => some (.bool b)
    | .int i => some (.int i)
    | .float bits => some (.floatBits bits.toUInt64)
    | .string s => some (.string s)
  ofBool b := .bool b
  truth
    | .bool b => some b
    | _ => none
  ofNat n := .int n
  compare x y := Value.cmp3 (ofCypherScalar x) (ofCypherScalar y)
  order x y := Value.order (ofCypherScalar x) (ofCypherScalar y)
  arith op x y :=
    match Value.arith (arithOpToCypher op) (ofCypherScalar x) (ofCypherScalar y) with
    | .ok v => toCypherScalar? v
    | .error _ => none
  sum xs :=
    match sumValues (xs.map ofCypherScalar) with
    | .ok v => (toCypherScalar? v).getD (.int 0)
    | .error _ => .int 0
  avg xs :=
    match avgValues (xs.map ofCypherScalar) with
    | .ok v => toCypherScalar? v
    | .error _ => none
  min xs := toCypherScalar? (extremum (· == .lt) (xs.map ofCypherScalar))
  max xs := toCypherScalar? (extremum (· == .gt) (xs.map ofCypherScalar))
  mkList xs := .arr (xs.map some)
  nullableList xs := .arr xs
  elements
    | .arr xs => xs
    | _ => []
  size
    | .arr xs => some (.int xs.length)
    | .string s => some (.int s.length)
    | _ => none
  abs x :=
    match callFn emptyGraph "abs" [ofCypherScalar x] with
    | .ok v => toCypherScalar? v
    | .error _ => none
  cypherEq x y := Value.eq3 (ofCypherScalar x) (ofCypherScalar y)
  equiv x y := Value.equiv (ofCypherScalar x) (ofCypherScalar y)
  neg x :=
    match Value.neg (ofCypherScalar x) with
    | .ok v => toCypherScalar? v
    | .error _ => none
  strPred op x y :=
    match x, y with
    | .string s, .string t =>
      match op with
      | "startsWith" => some (t.isPrefixOf s)
      | "endsWith" => some (String.mk t.toList.reverse |>.isPrefixOf (String.mk s.toList.reverse))
      | "contains" => some (strContains s t)
      | _ => none
    | _, _ => none
  evalFn name args :=
    let vals := args.map ofCypherScalarOpt
    let result := match name with
      | "cypher_in" =>
        match vals with
        | [needle, haystack] => inListValue needle haystack
        | _ => callFn emptyGraph name vals
      | "property" =>
        match vals with
        | [value, .string key] => propOf emptyGraph value key
        | _ => callFn emptyGraph name vals
      | _ => callFn emptyGraph name vals
    match result with
    | .ok v => toCypherScalar? v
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
  nullableList_inj _ _ h := by cases h; rfl
  compare_ofNat_zero n := by
    cases n with
    | zero => rfl
    | succ k =>
      change Cypher.Value.cmp3 (.int ((k + 1 : Nat) : Int)) (.int 0) = some .gt
      simp [Cypher.Value.cmp3, Cypher.Value.cmpNum, compare, compareOfLessAndEq]
      split
      · omega
      · split
        · omega
        · rfl

/-! ## Graph Embedding: `PGraph CypherScalar → Cypher.Graph` -/

def findNodeIdx (nodes : List (GNode CypherScalar)) (label : String) (key : List (Option CypherScalar)) : Nat :=
  (nodes.findIdx? fun n => n.label == label && keyEq n.key key).getD nodes.length

def embedProps (ps : List (String × Option CypherScalar)) : List (String × Value) :=
  ps.map fun (k, v) => (k, ofCypherScalarOpt v)

def embedNode (i : Nat) (n : GNode CypherScalar) : NodeRec :=
  ⟨i, n.label :: n.extraLabels, embedProps n.props⟩

def embedEdge (nodes : List (GNode CypherScalar)) (j : Nat) (e : GEdge CypherScalar) : RelRec :=
  ⟨j, e.type, findNodeIdx nodes e.srcLabel e.src, findNodeIdx nodes e.dstLabel e.dst, embedProps e.props⟩

/-- Indexed map `[(0, x₀), (1, x₁), …]`. -/
def mapIdxFrom {β γ : Type} (f : Nat → β → γ) : Nat → List β → List γ
  | _, [] => []
  | i, x :: xs => f i x :: mapIdxFrom f (i + 1) xs

/-- The frontend's `cypher_in` call denotes the same three-valued result as
Cypher membership for related scalar cells. -/
theorem evalFn_cypher_in (needle haystack : Option CypherScalar) :
    ofCypherScalarOpt (Scalar.evalFn "cypher_in" [needle, haystack]) =
      (inListValue (m := Result) (ofCypherScalarOpt needle) (ofCypherScalarOpt haystack)).toOption.getD .null := by
  cases haystack with
  | none => simp [Scalar.evalFn, instScalarCypherScalar, inListValue, ofCypherScalarOpt,
      toCypherScalar?, pure, Except.pure, Except.toOption]
  | some haystack =>
    cases haystack with
    | arr xs =>
      change ofCypherScalarOpt (toCypherScalar? (Value.ofTruth
          (Value.listMembership (ofCypherScalarOpt needle) (ofCypherScalarOptList xs)))) =
        Value.ofTruth (Value.listMembership (ofCypherScalarOpt needle) (ofCypherScalarOptList xs))
      rcases Value.listMembership (ofCypherScalarOpt needle) (ofCypherScalarOptList xs) with _ | b
      · simp [Value.ofTruth, toCypherScalar?, ofCypherScalarOpt]
      · cases b <;> simp [Value.ofTruth, toCypherScalar?, ofCypherScalarOpt, ofCypherScalar]
    | _ => rfl

private theorem callKind_cypher_in : callKind "cypher_in" 2 = some (.fn "cypher_in") := by
  have h : "cypher_in".toLower = "cypher_in" := by
    unfold String.toLower String.map
    iterate 10 (rw [String.mapAux]; split <;> first | rfl | dsimp only)
    rename_i h
    exact False.elim (h (by rfl))
  simp [callKind, h, cmpOfCall]

/-- The Graph IR emitted for scalar IN uses Cypher's three-valued membership. -/
theorem denote_cypher_in {a b : GraphIR.Expr} {fa fb : Den CypherScalar}
    (ha : denote a = some fa) (hb : denote b = some fb) :
    ∃ f : Den CypherScalar, denote (.call "cypher_in" [a, b]) = some f ∧
      ∀ r, ofCypherScalarOpt (cellOf (f r)) =
        (inListValue (m := Result) (ofCypherScalarOpt (cellOf (fa r)))
          (ofCypherScalarOpt (cellOf (fb r)))).toOption.getD .null := by
  let f : Den CypherScalar := fun r =>
    ofCell (Scalar.evalFn "cypher_in" [cellOf (fa r), cellOf (fb r)])
  refine ⟨f, ?_, ?_⟩
  · simp [denote, denoteAll, ha, hb, callKind_cypher_in, f, bind, Option.bind, pure, Option.pure_def]
  · intro r
    rw [show cellOf (f r) = Scalar.evalFn "cypher_in" [cellOf (fa r), cellOf (fb r)] by
      unfold f
      cases (Scalar.evalFn "cypher_in" [cellOf (fa r), cellOf (fb r)] : Option CypherScalar) <;> rfl]
    exact evalFn_cypher_in _ _

/-- Canonical embedding of a mapped `PGraph` into openCypher's `Graph`. -/
def embedGraph (G : PGraph CypherScalar) : Cypher.Graph :=
  ⟨mapIdxFrom embedNode 0 G.nodes, mapIdxFrom (embedEdge G.nodes) 0 G.edges, []⟩

theorem find?_mapIdxFrom_id {β : Type} (f : Nat → β → γ) (getId : γ → Nat)
    (hid : ∀ i x, getId (f i x) = i) :
    ∀ (k : Nat) (xs : List β) (i : Nat),
      (mapIdxFrom f k xs).find? (fun y => getId y == i) =
        if k ≤ i then (xs[i - k]?).map (f i) else none
  | k, [], i => by
    simp [mapIdxFrom]
  | k, x :: xs, i => by
    simp only [mapIdxFrom, List.find?_cons, hid]
    by_cases hki : k = i
    · subst hki
      simp
    · have hbeq : (k == i) = false := beq_false_of_ne hki
      rw [hbeq]
      simp only [find?_mapIdxFrom_id f getId hid (k + 1) xs i]
      by_cases hle : k ≤ i
      · have hlt : k + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle hki)
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp [hle, hlt, hsub]
      · have hnot : ¬(k + 1 ≤ i) := by omega
        simp [hle, hnot]

theorem embedGraph_node? (G : PGraph CypherScalar) (i : Nat) :
    (embedGraph G).node? i = (G.nodes[i]?).map (embedNode i) := by
  unfold Graph.node? embedGraph
  simpa using find?_mapIdxFrom_id embedNode (·.id) (fun _ _ => rfl) 0 G.nodes i

theorem embedGraph_rel? (G : PGraph CypherScalar) (j : Nat) :
    (embedGraph G).rel? j = (G.edges[j]?).map (embedEdge G.nodes j) := by
  unfold Graph.rel? embedGraph
  simpa using find?_mapIdxFrom_id (embedEdge G.nodes) (·.id) (fun _ _ => rfl) 0 G.edges j

/-! ## Value correspondence between `Cypher.Value` and `GVal CypherScalar` -/

mutual
/-- `ValRel G v gv`: openCypher value `v` on `embedGraph G` corresponds to
Graph IR value `gv` on `G`. -/
inductive ValRel (G : PGraph CypherScalar) : Value → GVal CypherScalar → Prop where
  | null : ValRel G .null .null
  | scalar {s : CypherScalar} : ValRel G (ofCypherScalar s) (.scalar s)
  | float {f : Float} {b : UInt64} : f.toBits = b → ValRel G (.float f) (.scalar (.floatBits b))
  | node {i : Nat} {n : GNode CypherScalar} :
      G.nodes[i]? = some n → ValRel G (.node i) (.node n)
  | rel {j : Nat} {e : GEdge CypherScalar} :
      G.edges[j]? = some e → ValRel G (.rel j) (.edge e)
  | gpath {s : Nat} {sn : GNode CypherScalar} {steps : List (Nat × Nat)}
      {gsteps : List (GEdge CypherScalar × GNode CypherScalar)} :
      G.nodes[s]? = some sn →
      Forall2 (fun p q => G.edges[p.1]? = some q.1 ∧ G.nodes[p.2]? = some q.2) steps gsteps →
      ValRel G (.path s steps) (.gpath sn gsteps)
  | list {xs : List Value} {ys : List (GVal CypherScalar)} :
      ValRelList G xs ys → ValRel G (.list xs) (.list ys)
  | map {xs : List (String × Value)} {ys : List (String × GVal CypherScalar)} :
      ValRelEntries G xs ys → ValRel G (.map xs) (.map ys)

inductive ValRelList (G : PGraph CypherScalar) : List Value → List (GVal CypherScalar) → Prop where
  | nil : ValRelList G [] []
  | cons {x y xs ys} : ValRel G x y → ValRelList G xs ys → ValRelList G (x :: xs) (y :: ys)

inductive ValRelEntries (G : PGraph CypherScalar) : List (String × Value) → List (String × GVal CypherScalar) → Prop where
  | nil : ValRelEntries G [] []
  | cons {k v gv xs ys} : ValRel G v gv → ValRelEntries G xs ys →
      ValRelEntries G ((k, v) :: xs) ((k, gv) :: ys)
end

theorem ValRel.ofCell_opt (G : PGraph CypherScalar) (c : Option CypherScalar) :
    ValRel G (ofCypherScalarOpt c) (ofCell c) := by
  cases c with
  | none => exact .null
  | some s => exact .scalar

theorem ValRel.isNull {G : PGraph CypherScalar} {v : Value} {gv : GVal CypherScalar}
    (h : ValRel G v gv) : v.isNull = gv.isNull := by
  cases h with
  | null => rfl
  | scalar => rename_i s; cases s <;> rfl
  | float => rfl
  | node => rfl
  | rel => rfl
  | gpath => rfl
  | list => rfl
  | map => rfl

theorem lookupProp_embedProps (ps : List (String × Option CypherScalar)) (k : String) :
    Cypher.lookupProp (embedProps ps) k = ofCypherScalarOpt (CypherLean.lookupProp ps k) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [embedProps, List.map_cons, Cypher.lookupProp, List.lookup, CypherLean.lookupProp, List.find?_cons]
    by_cases h : p.1 = k
    · subst h; simp
    · have h1 : (p.1 == k) = false := beq_false_of_ne h
      have h2 : (k == p.1) = false := beq_false_of_ne (Ne.symm h)
      simp only [h1, h2]
      exact ih

theorem ValRel.readProp {G : PGraph CypherScalar} {v : Value} {gv : GVal CypherScalar}
    (h : ValRel G v gv) (k : String) :
    match v with
    | .null | .node _ | .rel _ =>
      ∃ v', propOf (embedGraph G) v k = .ok v' ∧ ValRel G v' (CypherLean.readProp gv k)
    | _ => True := by
  cases h with
  | null => exact ⟨.null, rfl, .null⟩
  | @node _ n hn =>
    refine ⟨Cypher.lookupProp (embedProps n.props) k, ?_, ?_⟩
    · simp [propOf, embedGraph_node?, hn, embedNode]
    · rw [lookupProp_embedProps]
      exact ValRel.ofCell_opt G _
  | @rel _ e he =>
    refine ⟨Cypher.lookupProp (embedProps e.props) k, ?_, ?_⟩
    · simp [propOf, embedGraph_rel?, he, embedEdge]
    · rw [lookupProp_embedProps]
      exact ValRel.ofCell_opt G _
  | scalar => rename_i s; cases s <;> trivial
  | float => trivial
  | gpath => trivial
  | list => trivial
  | map => trivial

end CypherLean.Elaborate
