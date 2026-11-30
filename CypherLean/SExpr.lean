import CypherLean.WireValue

/-!
The CLI wire format uses `(map (key value) ...)` and `(list value ...)`.
The data tree is shared with the compiler's existing typed codecs.
-/

namespace CypherLean.SExpr

open Lean

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

private def hexChar (n : Nat) : Char := Char.ofNat ((if n < 10 then '0'.toNat else 'a'.toNat - 10) + n)

private def bareKey (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_' || c == '-' || c == '$')

private def quote (s : String) : String :=
  let escaped := s.toList.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      if c.toNat < 32 then acc ++ "\\u00" |>.push (hexChar (c.toNat / 16)) |>.push (hexChar (c.toNat % 16))
      else acc.push c) "\""
  escaped.push '"'

private def key (s : String) : String := if bareKey s then s else quote s

private partial def encodeInto (j : WireValue) (out : String) : String :=
  match j with
  | .null => out ++ "null"
  | .bool b => out ++ toString b
  | .num n =>
    if n.exponent == 0 then out ++ toString n.mantissa
    else out ++ s!"{n.mantissa}e-{n.exponent}"
  | .str s => out ++ quote s
  | .arr xs => (xs.foldl (fun acc x => encodeInto x (acc.push ' ')) (out ++ "(list")).push ')'
  | .obj fs =>
    ((WireValue.foldFields fs) (fun acc k v => (encodeInto v (acc ++ " (" ++ key k ++ " ")).push ')')
      (out ++ "(map")).push ')'

def encode (j : WireValue) : String := encodeInto j ""

private abbrev Parser := ReaderT (Array Char) (StateT Nat (Except String))

private def peek : Parser (Option Char) := do
  pure (← read)[← get]?

private def fail (message : String) : Parser α := do
  throw s!"{message} at character {(← get) + 1}"

private def advance : Parser Unit := modify (· + 1)

private def eat (c : Char) : Parser Bool := do
  if (← peek) == some c then
    advance
    pure true
  else pure false

private def expect (c : Char) : Parser Unit := do
  unless ← eat c do fail s!"expected '{c}'"

private partial def whitespace : Parser Unit := do
  match ← peek with
  | some c =>
    if c.isWhitespace then
      advance
      whitespace
  | none => pure ()

private def unicode : Parser Char := do
  let mut n := 0
  for _ in [:4] do
    let some d := (← peek).bind hexDigit | fail "invalid Unicode escape"
    advance
    n := n * 16 + d
  if 0xd800 ≤ n && n ≤ 0xdfff then fail "Unicode surrogate must be written as a Unicode scalar"
  pure (Char.ofNat n)

private partial def stringBody (acc : String := "") : Parser String := do
  let some c ← peek | fail "unterminated string"
  advance
  match c with
  | '"' => pure acc
  | '\\' =>
    let some escaped ← peek | fail "unterminated escape"
    advance
    let decoded ← match escaped with
      | '"' | '\\' => pure escaped
      | 'n' => pure '\n'
      | 'r' => pure '\r'
      | 't' => pure '\t'
      | 'b' => pure (Char.ofNat 8)
      | 'f' => pure (Char.ofNat 12)
      | 'u' => unicode
      | _ => fail "unknown string escape"
    stringBody (acc.push decoded)
  | _ =>
    if c.toNat < 32 then fail "unescaped control character in string"
    stringBody (acc.push c)

private partial def atom (acc : String := "") : Parser String := do
  match ← peek with
  | some c =>
    if !c.isWhitespace && c != '(' && c != ')' && c != '"' then
      advance
      atom (acc.push c)
    else pure acc
  | none => pure acc

private def digits (s : String) : Option Nat :=
  if s.isEmpty || !s.toList.all Char.isDigit then none else s.toNat?

/-- Decimal and scientific atoms, converted without rounding. -/
def number (text : String) : Option WireNumber := do
  let negative := text.startsWith "-"
  let unsigned := if negative then String.mk (text.toList.drop 1) else text
  let (decimal, exponent) ← match unsigned.toLower.splitOn "e" with
    | [s] => some (s, (0 : Int))
    | [s, exp] => do
      let polarity := if exp.startsWith "-" then (-1 : Int) else 1
      let exp := if exp.startsWith "-" || exp.startsWith "+" then String.mk (exp.toList.drop 1) else exp
      let shift ← digits exp
      some (s, polarity * Int.ofNat shift)
    | _ => none
  let (n, places) ← match decimal.splitOn "." with
    | [whole] => do some (← digits whole, 0)
    | [whole, fraction] => do
      guard (!whole.isEmpty || !fraction.isEmpty)
      some (← digits (whole ++ fraction), fraction.length)
    | _ => none
  let value := if negative then -Int.ofNat n else Int.ofNat n
  let places := Int.ofNat places - exponent
  if places ≥ 0 then some ⟨value, places.toNat⟩
  else some ⟨value * Int.ofNat (10 ^ (-places).toNat), 0⟩

mutual
private partial def value : Parser WireValue := do
  whitespace
  if ← eat '"' then return .str (← stringBody)
  if ← eat '(' then
    whitespace
    match ← atom with
    | "map" => return WireValue.mkObj (← entries [])
    | "list" => return .arr (← elements #[])
    | _ => fail "expected 'map' or 'list'"
  match ← atom with
  | "true" => pure (.bool true)
  | "false" => pure (.bool false)
  | "null" => pure .null
  | text =>
    let some n := number text | fail "expected a value"
    pure (.num n)

private partial def entries (acc : List (String × WireValue)) : Parser (List (String × WireValue)) := do
  whitespace
  if ← eat ')' then return acc.reverse
  expect '('
  whitespace
  let name ← if ← eat '"' then stringBody else do
    let s ← atom
    unless bareKey s do fail "expected a map key"
    pure s
  if acc.any (·.1 == name) then fail s!"duplicate map key {name}"
  let v ← value
  whitespace
  expect ')'
  entries ((name, v) :: acc)

private partial def elements (acc : Array WireValue) : Parser (Array WireValue) := do
  whitespace
  if ← eat ')' then return acc
  let v ← value
  elements (acc.push v)
end

def decode (text : String) : Except String WireValue := do
  let readValue : Parser WireValue := do
    let j ← value
    whitespace
    unless (← peek).isNone do fail "unexpected trailing input"
    pure j
  return (← readValue text.toList.toArray 0).1

end CypherLean.SExpr
