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

mutual
private def encodeInto (j : WireValue) (out : String) : String :=
  match j with
  | .null => out ++ "null"
  | .bool b => out ++ toString b
  | .num n =>
    if n.exponent == 0 then out ++ toString n.mantissa
    else out ++ s!"{n.mantissa}e-{n.exponent}"
  | .str s => out ++ quote s
  | .arr ⟨xs⟩ => (encodeElements xs (out ++ "(list")).push ')'
  | .obj fs => (encodeEntries fs (out ++ "(map")).push ')'

private def encodeElements : List WireValue → String → String
  | [], out => out
  | v :: vs, out => encodeElements vs (encodeInto v (out.push ' '))

private def encodeEntries : List (String × WireValue) → String → String
  | [], out => out
  | (name, v) :: rest, out =>
    encodeEntries rest ((encodeInto v (out ++ " (" ++ key name ++ " ")).push ')')
end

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

private def whitespace : Nat → Parser Unit
  | 0 => pure ()
  | fuel + 1 => do
    match ← peek with
    | some c =>
      if c.isWhitespace then
        advance
        whitespace fuel
    | none => pure ()

private def unicode : Parser Char := do
  let mut n := 0
  for _ in [:4] do
    let some d := (← peek).bind hexDigit | fail "invalid Unicode escape"
    advance
    n := n * 16 + d
  if 0xd800 ≤ n && n ≤ 0xdfff then fail "Unicode surrogate must be written as a Unicode scalar"
  pure (Char.ofNat n)

private def stringBody : Nat → String → Parser String
  | 0, _ => fail "unterminated string"
  | fuel + 1, acc => do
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
      stringBody fuel (acc.push decoded)
    | _ =>
      if c.toNat < 32 then fail "unescaped control character in string"
      stringBody fuel (acc.push c)

private def atom : Nat → String → Parser String
  | 0, acc => pure acc
  | fuel + 1, acc => do
    match ← peek with
    | some c =>
      if !c.isWhitespace && c != '(' && c != ')' && c != '"' then
        advance
        atom fuel (acc.push c)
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

private def remaining : Parser Nat := do
  pure ((← read).size - (← get))

mutual
private def value : Nat → Parser WireValue
  | 0 => fail "expected a value"
  | fuel + 1 => do
    whitespace (← remaining)
    if ← eat '"' then return .str (← stringBody (← remaining) "")
    if ← eat '(' then
      whitespace (← remaining)
      match ← atom (← remaining) "" with
      | "map" => return WireValue.mkObj (← entries fuel [])
      | "list" => return .arr (← elements fuel #[])
      | _ => fail "expected 'map' or 'list'"
    match ← atom (← remaining) "" with
    | "true" => pure (.bool true)
    | "false" => pure (.bool false)
    | "null" => pure .null
    | text =>
      let some n := number text | fail "expected a value"
      pure (.num n)

private def entries : Nat → List (String × WireValue) → Parser (List (String × WireValue))
  | 0, _ => fail "expected a map entry"
  | fuel + 1, acc => do
    whitespace (← remaining)
    if ← eat ')' then return acc.reverse
    expect '('
    whitespace (← remaining)
    let name ← if ← eat '"' then stringBody (← remaining) "" else do
      let s ← atom (← remaining) ""
      unless bareKey s do fail "expected a map key"
      pure s
    if acc.any (·.1 == name) then fail s!"duplicate map key {name}"
    let v ← value fuel
    whitespace (← remaining)
    expect ')'
    entries fuel ((name, v) :: acc)

private def elements : Nat → Array WireValue → Parser (Array WireValue)
  | 0, _ => fail "expected a list element"
  | fuel + 1, acc => do
    whitespace (← remaining)
    if ← eat ')' then return acc
    let v ← value fuel
    elements fuel (acc.push v)
end

def decode (text : String) : Except String WireValue := do
  let chars := text.toList.toArray
  let readValue : Parser WireValue := do
    let j ← value (chars.size + 1)
    whitespace (← remaining)
    unless (← peek).isNone do fail "unexpected trailing input"
    pure j
  return (← readValue chars 0).1

private theorem except_ok_bind_run (v : α) (f : α → Except String β) :
    (Except.ok v >>= f) = f v := rfl

private theorem parser_bind_run (p : Parser α) (f : α → Parser β) (s : Array Char) (i : Nat) :
    (p >>= f) s i = (p s i >>= fun (x, j) => f x s j) := rfl

private theorem parser_pure_run (v : α) (s : Array Char) (i : Nat) :
    (pure v : Parser α) s i = .ok (v, i) := rfl

private theorem parser_peek_run (s : Array Char) (i : Nat) :
    peek s i = .ok (s[i]?, i) := rfl

private theorem parser_advance_run (s : Array Char) (i : Nat) :
    advance s i = .ok ((), i + 1) := rfl

/-- Characters emitted verbatim inside a quoted wire string. -/
def UnescapedChar (c : Char) : Prop :=
  c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '\t' ∧ ¬ c.toNat < 32

private theorem stringBody_plain {input : Array Char} :
    ∀ (xs : List Char) (i : Nat) (acc : String),
      (∀ c ∈ xs, UnescapedChar c) →
      input.toList.drop i = xs ++ ['"'] →
      stringBody (xs.length + 1) acc input i =
        .ok (acc ++ String.mk xs, i + xs.length + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro i acc _ h
    have hi : input[i]? = some '"' := by
      have hh := congrArg (fun l : List Char => l[0]?) h
      change (input.toList.drop i)[0]? = _ at hh
      rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList] at hh
      exact hh
    simp only [stringBody, List.length_nil, parser_bind_run, parser_peek_run, hi, except_ok_bind_run,
      parser_advance_run, parser_pure_run, Nat.add_zero]
    simp
  | cons c xs ih =>
    intro i acc hplain h
    have hi : input[i]? = some c := by
      have hh := congrArg (fun l : List Char => l[0]?) h
      change (input.toList.drop i)[0]? = _ at hh
      rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList] at hh
      exact hh
    have hnext : input.toList.drop (i + 1) = xs ++ ['"'] := by
      simp only [← List.drop_drop, h, List.cons_append, List.drop_succ_cons, List.drop_zero]
    obtain ⟨hq, hb, hn, hr, ht, hc⟩ := hplain c (List.mem_cons_self ..)
    have hrest := ih (i + 1) (acc.push c) (fun a ha => hplain a (List.mem_cons_of_mem _ ha)) hnext
    rw [List.length_cons, stringBody]
    simp only [parser_bind_run, parser_peek_run, hi, except_ok_bind_run,
      parser_advance_run, parser_pure_run, if_neg hc, hrest]
    congr 2
    · apply String.ext
      simp [String.push, String.append, List.append_assoc]
    · omega


private theorem quote_plain {s : String} (h : ∀ c ∈ s.toList, UnescapedChar c) :
    quote s = String.mk ('"' :: s.toList ++ ['"']) := by
  have fold : ∀ (xs : List Char) (acc : String), (∀ c ∈ xs, UnescapedChar c) →
      xs.foldl (fun acc c =>
        match c with
        | '"' => acc ++ "\\\""
        | '\\' => acc ++ "\\\\"
        | '\n' => acc ++ "\\n"
        | '\r' => acc ++ "\\r"
        | '\t' => acc ++ "\\t"
        | _ =>
          if c.toNat < 32 then acc ++ "\\u00" |>.push (hexChar (c.toNat / 16)) |>.push (hexChar (c.toNat % 16))
          else acc.push c) acc = acc ++ String.mk xs := by
    intro xs
    induction xs with
    | nil => intro acc _; simp
    | cons c xs ih =>
      intro acc h
      obtain ⟨hq, hb, hn, hr, ht, hc⟩ := h c (List.mem_cons_self ..)
      rw [List.foldl_cons]
      split
      · contradiction
      · contradiction
      · contradiction
      · contradiction
      · contradiction
      · rw [if_neg hc, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
        apply String.ext
        simp [String.push, String.append, List.append_assoc]
  unfold quote
  rw [fold _ _ h]
  rfl

/-- Plain strings of arbitrary length round-trip through the text codec. -/
theorem decode_encode_plain_string (s : String) (h : ∀ c ∈ s.toList, UnescapedChar c) :
    decode (encode (.str s)) = .ok (.str s) := by
  rw [show encode (.str s) = String.mk ('"' :: s.toList ++ ['"']) by
    simp [encode, encodeInto, quote_plain h]]
  let input := ('"' :: s.toList ++ ['"']).toArray
  have hi : input[0]? = some '"' := by simp [input]
  have hn : input.size = s.length + 2 := by simp [input, String.length] <;> omega
  have hs : input.toList.drop 1 = s.toList ++ ['"'] := rfl
  have hbody := stringBody_plain s.toList 1 "" h hs
  have hm (i : Nat) : remaining input i = .ok (input.size - i, i) := rfl
  have hw (n : Nat) : whitespace n input 0 = .ok ((), 0) := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [whitespace, parser_bind_run, parser_peek_run, hi, except_ok_bind_run,
        show Char.isWhitespace '"' = false from rfl, Bool.false_eq_true, if_false, parser_pure_run]
  have he : eat '"' input 0 = .ok (true, 1) := by
    simp only [eat, parser_bind_run, parser_peek_run, hi, except_ok_bind_run, beq_self_eq_true,
      if_true, parser_advance_run, parser_pure_run]
  have hn' : input.size - 1 = s.toList.length + 1 := by rw [hn]; simp [String.length]
  have hv : value (input.size + 1) input 0 = .ok (.str s, input.size) := by
    rw [value]
    simp only [parser_bind_run, parser_pure_run, except_ok_bind_run, hm, Nat.sub_zero, hw, he,
      if_true, hn', hbody]
    simp [input, String.length] <;> omega
  have hp : peek input input.size = .ok (none, input.size) := by
    simp [parser_peek_run, Array.getElem?_eq_none_iff]
  have hmEnd : remaining input input.size = .ok (0, input.size) := by rw [hm, Nat.sub_self]
  change ((do
    let j ← value (input.size + 1)
    whitespace (← remaining)
    unless (← peek).isNone do fail "unexpected trailing input"
    pure j : Parser WireValue) input 0).map Prod.fst = _
  simp only [parser_bind_run, parser_pure_run, except_ok_bind_run, hv, hmEnd, whitespace, hp,
    Option.isNone_none, if_true, Except.map]

@[simp] theorem decode_encode_null : decode (encode .null) = .ok .null := rfl

@[simp] theorem decode_encode_bool (b : Bool) : decode (encode (.bool b)) = .ok (.bool b) := by
  cases b <;> rfl

end CypherLean.SExpr
