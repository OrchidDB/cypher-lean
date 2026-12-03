namespace CypherLean

/-- A base-10 coefficient and scale, with no floating-point rounding on the wire. -/
structure WireNumber where
  mantissa : Int
  exponent : Nat
  deriving BEq, Repr, Inhabited

def WireNumber.fromInt (n : Int) : WireNumber := ⟨n, 0⟩

def WireNumber.toFloat (n : WireNumber) : Float :=
  (if n.mantissa < 0 then -1.0 else 1.0) *
    OfScientific.ofScientific n.mantissa.natAbs true n.exponent

inductive WireValue where
  | null
  | bool (value : Bool)
  | num (value : WireNumber)
  | str (value : String)
  | arr (values : Array WireValue)
  | obj (fields : List (String × WireValue))
  deriving Inhabited, Repr

class ToWire (α : Type) where
  toWire : α → WireValue

class FromWire (α : Type) where
  fromWire? : WireValue → Except String α

export ToWire (toWire)
export FromWire (fromWire?)

namespace WireValue

def mkObj (fields : List (String × WireValue)) : WireValue :=
  .obj (fields.mergeSort (fun a b => a.1 ≤ b.1))

def tag (name : String) (fields : List (String × WireValue)) : WireValue :=
  mkObj [(name, mkObj fields)]

def getObjVal? (v : WireValue) (name : String) : Except String WireValue :=
  match v with
  | .obj fields => match fields.lookup name with
    | some value => .ok value
    | none => .error s!"missing field {name}"
  | _ => .error s!"expected a map containing {name}"

def setObjVal! (v : WireValue) (name : String) (value : WireValue) : WireValue :=
  match v with
  | .obj fields => mkObj ((name, value) :: fields.filter (·.1 != name))
  | _ => panic! "cannot set a field on a non-map value"

def getArr? : WireValue → Except String (Array WireValue)
  | .arr xs => pure xs
  | _ => throw "expected a list"

def getStr? : WireValue → Except String String
  | .str value => pure value
  | _ => throw "expected a string"

def getBool? : WireValue → Except String Bool
  | .bool b => pure b
  | _ => throw "expected a boolean"

def getInt? : WireValue → Except String Int
  | .num ⟨i, 0⟩ => pure i
  | _ => throw "expected an integer"

def getNat? (value : WireValue) : Except String Nat := do
  let i ← value.getInt?
  if i < 0 then throw "expected a nonnegative integer"
  pure i.toNat

def getObjValAs? (value : WireValue) (α : Type) [FromWire α] (name : String) : Except String α :=
  value.getObjVal? name >>= fromWire?

def tagged? : WireValue → Except String (String × WireValue)
  | .str name => pure (name, .null)
  | .obj [entry] => pure entry
  | _ => throw "expected a constructor tag"

def foldFields (fields : List (String × WireValue)) (f : α → String → WireValue → α) (acc : α) : α :=
  fields.foldl (fun acc (name, value) => f acc name value) acc

private partial def equal : WireValue → WireValue → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b => a.size == b.size &&
      (a.toList.zip b.toList).all (fun (x,y) => equal x y)
  | .obj a, .obj b => a.length == b.length &&
      (a.zip b).all (fun ((ka, va), (kb, vb)) => ka == kb && equal va vb)
  | _, _ => false

instance : BEq WireValue := ⟨equal⟩
instance : Coe String WireValue := ⟨.str⟩
instance : Coe Bool WireValue := ⟨.bool⟩
instance : Coe Nat WireValue := ⟨fun n => .num ⟨Int.ofNat n, 0⟩⟩

def encodeList (encode : α → WireValue) (values : List α) : WireValue :=
  .arr (values.map encode).toArray

def decodeList (decode : WireValue → Except String α) (value : WireValue) : Except String (List α) := do
  (← value.getArr?).toList.mapM decode

def encodeOpt (encode : α → WireValue) : Option α → WireValue
  | none => .null
  | some a => encode a

def decodeOpt (decode : WireValue → Except String α) : WireValue → Except String (Option α)
  | .null => pure none
  | a => some <$> decode a

def encodePair (a : α → WireValue) (b : β → WireValue) (p : α × β) : WireValue :=
  .arr #[a p.1, b p.2]

def decodePair (a : WireValue → Except String α) (b : WireValue → Except String β)
    (value : WireValue) : Except String (α × β) := do
  let #[x, y] ← value.getArr? | throw "expected a pair"
  pure (← a x, ← b y)

end WireValue

instance : ToWire WireValue := ⟨id⟩
instance : FromWire WireValue := ⟨pure⟩
instance : ToWire String := ⟨.str⟩
instance : FromWire String := ⟨WireValue.getStr?⟩
instance : ToWire Bool := ⟨.bool⟩
instance : FromWire Bool := ⟨WireValue.getBool?⟩
instance : ToWire Nat := ⟨fun n => .num ⟨Int.ofNat n, 0⟩⟩
instance : FromWire Nat := ⟨WireValue.getNat?⟩
instance : ToWire Int := ⟨fun n => .num ⟨n, 0⟩⟩
instance : FromWire Int := ⟨WireValue.getInt?⟩
instance [ToWire α] : ToWire (List α) := ⟨WireValue.encodeList toWire⟩
instance [FromWire α] : FromWire (List α) := ⟨WireValue.decodeList fromWire?⟩
instance [ToWire α] : ToWire (Option α) := ⟨WireValue.encodeOpt toWire⟩
instance [FromWire α] : FromWire (Option α) := ⟨WireValue.decodeOpt fromWire?⟩
instance [ToWire α] [ToWire β] : ToWire (α × β) := ⟨WireValue.encodePair toWire toWire⟩
instance [FromWire α] [FromWire β] : FromWire (α × β) := ⟨WireValue.decodePair fromWire? fromWire?⟩

def WireValue.enumToWire [BEq α] (entries : List (String × α)) (v : α) : WireValue :=
  match entries.find? (fun p => p.2 == v) with
  | some (tag, _) => .str tag
  | none => .null

def WireValue.enumFromWire (typeName : String) (entries : List (String × α))
    (value : WireValue) : Except String α := do
  let tag ← value.getStr?
  match entries.lookup tag with
  | some v => pure v
  | none => throw s!"unknown {typeName} constructor {tag}"

/-- Generate `ToWire` and `FromWire` instances for a nullary enum whose wire tags
match its constructor names. -/
syntax "wire_enum " ident " [" ident,* "]" : command
macro_rules
  | `(wire_enum $ty [$cs,*]) => do
    let tyStr := Lean.Syntax.mkStrLit ty.getId.toString
    let pairs ← cs.getElems.mapM fun (c : Lean.Ident) => do
      let cStr := Lean.Syntax.mkStrLit c.getId.toString
      `(($cStr, .$c))
    `(
      instance : ToWire $ty := ⟨WireValue.enumToWire [$pairs,*]⟩
      instance : FromWire $ty := ⟨WireValue.enumFromWire $tyStr [$pairs,*]⟩
    )

/-- Generate `ToWire` and `FromWire` instances for a record whose wire field names
match its structure fields in declaration order. -/
syntax "wire_struct " ident " [" ident,* "]" : command
macro_rules
  | `(wire_struct $ty [$fs,*]) => do
    let encPairs ← fs.getElems.mapM fun (f : Lean.Ident) => do
      let fStr := Lean.Syntax.mkStrLit f.getId.toString
      `(($fStr, toWire v.$f))
    let decVals ← fs.getElems.mapM fun (f : Lean.Ident) => do
      let fStr := Lean.Syntax.mkStrLit f.getId.toString
      `(← value.getObjValAs? _ $fStr)
    `(
      instance : ToWire $ty where
        toWire v := WireValue.mkObj [$encPairs,*]
      instance : FromWire $ty where
        fromWire? value := do pure ⟨$decVals,*⟩
    )

end CypherLean
