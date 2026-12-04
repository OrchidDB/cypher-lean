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

private def escapeChar (c : Char) : List Char :=
  match c with
  | '"' => ['\\', '"']
  | '\\' => ['\\', '\\']
  | '\n' => ['\\', 'n']
  | '\r' => ['\\', 'r']
  | '\t' => ['\\', 't']
  | _ =>
    if c.toNat < 32 then ['\\', 'u', '0', '0', hexChar (c.toNat / 16), hexChar (c.toNat % 16)]
    else [c]

private def quote (s : String) : String :=
  String.mk ('"' :: s.toList.flatMap escapeChar ++ ['"'])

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

private def hexValue : Nat → Nat → Parser Nat
  | 0, n => pure n
  | k + 1, n => do
    let some d := (← peek).bind hexDigit | fail "invalid Unicode escape"
    advance
    hexValue k (n * 16 + d)

private def unicode : Parser Char := do
  let n ← hexValue 4 0
  if 0xd800 ≤ n && n ≤ 0xdfff then fail "Unicode surrogate must be written as a Unicode scalar"
  pure (Char.ofNat n)

private def escapedChar (c : Char) : Parser Char :=
  match c with
  | '"' | '\\' => pure c
  | 'n' => pure '\n'
  | 'r' => pure '\r'
  | 't' => pure '\t'
  | 'b' => pure (Char.ofNat 8)
  | 'f' => pure (Char.ofNat 12)
  | 'u' => unicode
  | _ => fail "unknown string escape"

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
      let decoded ← escapedChar escaped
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

private theorem peek_of_drop {input : Array Char} {i : Nat} {c : Char} {cs : List Char}
    (h : input.toList.drop i = c :: cs) : input[i]? = some c := by
  have hh := congrArg (fun l : List Char => l[0]?) h
  change (input.toList.drop i)[0]? = _ at hh
  rwa [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList] at hh

private theorem drop_next {xs : List Char} {i : Nat} {c : Char} {cs : List Char}
    (h : xs.drop i = c :: cs) : xs.drop (i + 1) = cs := by
  simp only [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]

private theorem hexValue_drop {input : Array Char} :
    ∀ (ds : List (Char × Nat)) (i n : Nat) (tail : List Char),
      (∀ x ∈ ds, hexDigit x.1 = some x.2) →
      input.toList.drop i = ds.map Prod.fst ++ tail →
      hexValue ds.length n input i =
        .ok (ds.foldl (fun a x => a * 16 + x.2) n, i + ds.length) := by
  intro ds
  induction ds with
  | nil => intros; simp [hexValue, parser_pure_run]
  | cons d ds ih =>
    intro i n tail hd h
    have hi : input[i]? = some d.1 := peek_of_drop h
    have hnext : input.toList.drop (i + 1) = ds.map Prod.fst ++ tail := drop_next h
    have hrest := ih (i + 1) (n * 16 + d.2) tail
      (fun x hx => hd x (List.mem_cons_of_mem _ hx)) hnext
    simp only [List.length_cons, hexValue, parser_bind_run, parser_peek_run, hi,
      except_ok_bind_run, Option.some_bind, hd d (List.mem_cons_self ..),
      parser_advance_run, hrest, List.foldl_cons]
    congr 2
    omega

private theorem hexDigit_hexChar (n : Nat) (h : n < 16) :
    hexDigit (hexChar n) = some n := by
  exact (show ∀ x : Fin 16, hexDigit (hexChar x.val) = some x.val from by decide) ⟨n, h⟩

private theorem unicode_control {input : Array Char} {i : Nat} (c : Char) (hc : c.toNat < 32)
    {tail : List Char}
    (h : input.toList.drop i = ['0', '0', hexChar (c.toNat / 16), hexChar (c.toNat % 16)] ++ tail) :
    unicode input i = .ok (c, i + 4) := by
  let ds := [('0', 0), ('0', 0), (hexChar (c.toNat / 16), c.toNat / 16),
    (hexChar (c.toNat % 16), c.toNat % 16)]
  have hd : ∀ x ∈ ds, hexDigit x.1 = some x.2 := by
    intro x hx
    simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · apply hexDigit_hexChar; omega
    · apply hexDigit_hexChar; omega
  have hr := hexValue_drop ds i 0 tail hd h
  change hexValue 4 0 input i = .ok
    (ds.foldl (fun a x => a * 16 + x.2) 0, i + 4) at hr
  have hn : ds.foldl (fun a x => a * 16 + x.2) 0 = c.toNat := by
    simp only [ds, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
    omega
  have hs : ¬ 0xd800 ≤ c.toNat := by omega
  simp [unicode, parser_bind_run, hr, hn, except_ok_bind_run, hs, parser_pure_run]

private theorem stringBody_escaped {input : Array Char} :
    ∀ (xs : List Char) (i extra : Nat) (acc : String),
      input.toList.drop i = xs.flatMap escapeChar ++ ['"'] →
      stringBody ((xs.flatMap escapeChar).length + 1 + extra) acc input i =
        .ok (acc ++ String.mk xs, i + (xs.flatMap escapeChar).length + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro i extra acc h
    have hi := peek_of_drop h
    rw [show (([] : List Char).flatMap escapeChar).length + 1 + extra = extra + 1 by simp; omega]
    simp [stringBody, parser_bind_run, parser_peek_run, hi, except_ok_bind_run,
      parser_advance_run, parser_pure_run]
  | cons c xs ih =>
    intro i extra acc h
    let tail := xs.flatMap escapeChar ++ ['"']
    let n := (xs.flatMap escapeChar).length
    have hrem : input.toList.drop i = escapeChar c ++ tail := by
      simpa [tail, List.append_assoc] using h
    have hend : acc.push c ++ String.mk xs = acc ++ String.mk (c :: xs) := by
      apply String.ext
      simp [String.push, String.append, List.append_assoc]
    let fuel := (escapeChar c).length + n + extra
    have hf : (List.flatMap escapeChar (c :: xs)).length + 1 + extra = fuel + 1 := by
      simp only [List.flatMap_cons, List.length_append, fuel, n]
      omega
    rw [hf, stringBody]
    have hrest (len : Nat) (hlen : (escapeChar c).length = len) (hpos : 1 ≤ len)
        (hs : input.toList.drop (i + len) = tail) :
        stringBody fuel (acc.push c) input (i + len) =
          .ok (acc ++ String.mk (c :: xs), i + (List.flatMap escapeChar (c :: xs)).length + 1) := by
      have hfu : fuel = n + 1 + (len - 1 + extra) := by
        dsimp [fuel]
        omega
      rw [hfu, ih (i + len) (len - 1 + extra) _ hs, hend]
      simp only [List.flatMap_cons, List.length_append, hlen, n]
      congr 2
      omega
    have simple (escape : Char) (hc : escapeChar c = ['\\', escape])
        (hd : escapedChar escape = pure c) :
        ((do
          let some escaped ← peek | fail "unterminated escape"
          advance
          let decoded ← escapedChar escaped
          stringBody fuel (acc.push decoded) : Parser String) input (i + 1)) =
          .ok (acc ++ String.mk (c :: xs), i + (List.flatMap escapeChar (c :: xs)).length + 1) := by
      rw [hc] at hrem
      have h1 := drop_next hrem
      have h2 : input.toList.drop (i + 2) = tail := drop_next h1
      simp only [parser_bind_run, parser_peek_run, except_ok_bind_run, parser_advance_run,
        peek_of_drop h1, hd, parser_pure_run]
      exact hrest 2 (by rw [hc]; rfl) (by decide) h2
    unfold escapeChar at hrem
    split at hrem
    · simp only [parser_bind_run, parser_peek_run, peek_of_drop hrem, except_ok_bind_run, parser_advance_run]
      exact simple '"' rfl rfl
    · simp only [parser_bind_run, parser_peek_run, peek_of_drop hrem, except_ok_bind_run, parser_advance_run]
      exact simple '\\' rfl rfl
    · simp only [parser_bind_run, parser_peek_run, peek_of_drop hrem, except_ok_bind_run, parser_advance_run]
      exact simple 'n' rfl rfl
    · simp only [parser_bind_run, parser_peek_run, peek_of_drop hrem, except_ok_bind_run, parser_advance_run]
      exact simple 'r' rfl rfl
    · simp only [parser_bind_run, parser_peek_run, peek_of_drop hrem, except_ok_bind_run, parser_advance_run]
      exact simple 't' rfl rfl
    next hq hb hn hr ht =>
      split at hrem
      next hc =>
        have h0 := peek_of_drop hrem
        have h1 := drop_next hrem
        have h2 := drop_next h1
        have h6 : input.toList.drop (i + 6) = tail := drop_next (drop_next (drop_next (drop_next h2)))
        simp only [parser_bind_run, parser_peek_run, h0, except_ok_bind_run, parser_advance_run,
          peek_of_drop h1, show escapedChar 'u' = unicode from rfl, unicode_control c hc h2]
        exact hrest 6 (by simp [escapeChar, hq, hb, hn, hr, ht, hc]) (by decide) h6
      next hc =>
        have h0 := peek_of_drop hrem
        have h1 := drop_next hrem
        simp only [parser_bind_run, parser_peek_run, h0, except_ok_bind_run, parser_advance_run,
          if_neg hc]
        exact hrest 1 (by simp [escapeChar, hq, hb, hn, hr, ht, hc]) (by decide) h1

/-- Every Unicode string round-trips through the wire text codec. -/
@[simp] theorem decode_encode_string (s : String) :
    decode (encode (.str s)) = .ok (.str s) := by
  let xs := s.toList.flatMap escapeChar
  rw [show encode (.str s) = String.mk ('"' :: xs ++ ['"']) by simp [encode, encodeInto, quote, xs]]
  let input := ('"' :: xs ++ ['"']).toArray
  have hi : input[0]? = some '"' := by simp [input]
  have hn : input.size = xs.length + 2 := by simp [input] <;> omega
  have hs : input.toList.drop 1 = xs ++ ['"'] := rfl
  have hbody := stringBody_escaped s.toList 1 0 "" hs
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
  have hn' : input.size - 1 = xs.length + 1 := by omega
  have hv : value (input.size + 1) input 0 = .ok (.str s, input.size) := by
    rw [value]
    simp only [parser_bind_run, parser_pure_run, except_ok_bind_run, hm, Nat.sub_zero, hw, he,
      if_true, hn', hbody]
    simp only [xs, Nat.add_zero] at hbody ⊢
    rw [hbody]
    simp only [except_ok_bind_run, parser_pure_run, String.empty_append, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨by cases s; rfl, by change 1 + xs.length + 1 = input.size; omega⟩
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

def UnescapedChar (c : Char) : Prop :=
  c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '\t' ∧ ¬ c.toNat < 32

theorem decode_encode_plain_string (s : String) (_ : ∀ c ∈ s.toList, UnescapedChar c) :
    decode (encode (.str s)) = .ok (.str s) := decode_encode_string s

@[simp] theorem decode_encode_null : decode (encode .null) = .ok .null := rfl

@[simp] theorem decode_encode_bool (b : Bool) : decode (encode (.bool b)) = .ok (.bool b) := by
  cases b <;> rfl

end CypherLean.SExpr
