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

/-- Split at every `c`, keeping empty pieces, like `String.splitOn` with a
one-character separator. -/
private def splitChar (c : Char) : List Char → List Char → List (List Char)
  | cur, [] => [cur.reverse]
  | cur, x :: xs => if x == c then cur.reverse :: splitChar c [] xs else splitChar c (x :: cur) xs

private def digitsOf (s : List Char) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none
  else some (s.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)

/-- Decimal and scientific atoms, converted without rounding. -/
def numberChars (text : List Char) : Option WireNumber := do
  let negative := text.head? == some '-'
  let unsigned := if negative then text.drop 1 else text
  let (decimal, exponent) ← match splitChar 'e' [] (unsigned.map Char.toLower) with
    | [s] => some (s, (0 : Int))
    | [s, exp] => do
      let polarity := if exp.head? == some '-' then (-1 : Int) else 1
      let exp := if exp.head? == some '-' || exp.head? == some '+' then exp.drop 1 else exp
      let shift ← digitsOf exp
      some (s, polarity * Int.ofNat shift)
    | _ => none
  let (n, places) ← match splitChar '.' [] decimal with
    | [whole] => do some (← digitsOf whole, 0)
    | [whole, fraction] => do
      guard (!whole.isEmpty || !fraction.isEmpty)
      some (← digitsOf (whole ++ fraction), fraction.length)
    | _ => none
  let value := if negative then -Int.ofNat n else Int.ofNat n
  let places := Int.ofNat places - exponent
  if places ≥ 0 then some ⟨value, places.toNat⟩
  else some ⟨value * Int.ofNat (10 ^ (-places).toNat), 0⟩

/-- Decimal and scientific atoms, converted without rounding. -/
def number (text : String) : Option WireNumber := numberChars text.toList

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
    ∀ (xs : List Char) (i extra : Nat) (acc : String) (rest : List Char),
      input.toList.drop i = xs.flatMap escapeChar ++ '"' :: rest →
      stringBody ((xs.flatMap escapeChar).length + 1 + extra) acc input i =
        .ok (acc ++ String.mk xs, i + (xs.flatMap escapeChar).length + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro i extra acc rest h
    have hi := peek_of_drop h
    rw [show (([] : List Char).flatMap escapeChar).length + 1 + extra = extra + 1 by simp; omega]
    simp [stringBody, parser_bind_run, parser_peek_run, hi, except_ok_bind_run,
      parser_advance_run, parser_pure_run]
  | cons c xs ih =>
    intro i extra acc rest h
    let tail := xs.flatMap escapeChar ++ '"' :: rest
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
      rw [hfu, ih (i + len) (len - 1 + extra) _ rest hs, hend]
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
  have hbody := stringBody_escaped s.toList 1 0 "" [] hs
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

/-! ## Every canonical value round-trips

`decode` builds objects with `mkObj`, which sorts fields by key and rejects
duplicate keys. So a value is reproduced exactly when its object keys are
strictly ascending; every value `decode` returns has that form. -/

mutual
/-- Object keys strictly ascending, at every depth. -/
def Canonical : WireValue → Prop
  | .arr ⟨xs⟩ => CanonicalList xs
  | .obj fs => fs.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.1 ≠ b.1) ∧ CanonicalEntries fs
  | _ => True

def CanonicalList : List WireValue → Prop
  | [] => True
  | v :: vs => Canonical v ∧ CanonicalList vs

def CanonicalEntries : List (String × WireValue) → Prop
  | [] => True
  | (_, v) :: rest => Canonical v ∧ CanonicalEntries rest
end

/-! ### The encoder as characters -/

private def entryData (e : String × WireValue) : List Char :=
  ' ' :: '(' :: ((key e.1).data ++ ' ' :: (encode e.2).data ++ [')'])

mutual
private theorem data_encodeInto : ∀ (v : WireValue) (out : String),
    (encodeInto v out).data = out.data ++ (encode v).data
  | .null, _ | .bool _, _ | .str _, _ => by simp [encode, encodeInto]
  | .num n, out => by simp only [encode, encodeInto]; split <;> simp
  | .arr ⟨xs⟩, out => by
    simp only [encode, encodeInto, String.data_push, data_encodeElements xs, String.data_append]
    simp
  | .obj fs, out => by
    simp only [encode, encodeInto, String.data_push, data_encodeEntries fs, String.data_append]
    simp

private theorem data_encodeElements : ∀ (xs : List WireValue) (out : String),
    (encodeElements xs out).data = out.data ++ xs.flatMap (fun x => ' ' :: (encode x).data)
  | [], _ => by simp [encodeElements]
  | v :: vs, out => by
    simp only [encodeElements, data_encodeElements vs, data_encodeInto v, String.data_push]
    simp

private theorem data_encodeEntries : ∀ (fs : List (String × WireValue)) (out : String),
    (encodeEntries fs out).data = out.data ++ fs.flatMap entryData
  | [], _ => by simp [encodeEntries]
  | (name, v) :: rest, out => by
    simp only [encodeEntries, data_encodeEntries rest, data_encodeInto v, String.data_push,
      String.data_append, entryData]
    simp [entryData]
end

private theorem data_encode_arr (xs : List WireValue) :
    (encode (.arr ⟨xs⟩)).data = ['(', 'l', 'i', 's', 't'] ++ xs.flatMap (fun x => ' ' :: (encode x).data) ++ [')'] := by
  simp only [encode, encodeInto, String.data_push, data_encodeElements]; rfl

private theorem data_encode_obj (fs : List (String × WireValue)) :
    (encode (.obj fs)).data = ['(', 'm', 'a', 'p'] ++ fs.flatMap entryData ++ [')'] := by
  simp only [encode, encodeInto, String.data_push, data_encodeEntries]; rfl

/-! ### Numbers -/

private def digitStep (n : Nat) (c : Char) : Nat := n * 10 + (c.toNat - '0'.toNat)

private def AtomChar (c : Char) : Bool := !c.isWhitespace && c != '(' && c != ')' && c != '"'

private def DigitChar (c : Char) : Prop :=
  c.isDigit = true ∧ AtomChar c = true ∧ c ≠ 'e' ∧ c ≠ '.' ∧ c ≠ '-' ∧ c.toLower = c

private theorem digitChar_spec : ∀ k : Fin 10,
    DigitChar (Nat.digitChar k.val) ∧ (Nat.digitChar k.val).toNat - '0'.toNat = k.val := by
  unfold DigitChar AtomChar; decide

private theorem toDigitsCore_spec : ∀ (fuel n : Nat) (ds : List Char), n < fuel →
    ∃ pre, Nat.toDigitsCore 10 fuel n ds = pre ++ ds ∧ pre ≠ [] ∧
      (∀ c ∈ pre, DigitChar c) ∧ pre.foldl digitStep 0 = n
  | 0, _, _, h => by omega
  | fuel + 1, n, ds, h => by
    have hd := digitChar_spec ⟨n % 10, Nat.mod_lt _ (by decide)⟩
    simp only [Nat.toDigitsCore]
    split
    · rename_i h0
      refine ⟨[Nat.digitChar (n % 10)], rfl, by simp, by simpa using hd.1, ?_⟩
      simp only [List.foldl_cons, List.foldl_nil, digitStep, hd.2]
      omega
    · rename_i h0
      obtain ⟨pre, hp, hne, hc, hf⟩ := toDigitsCore_spec fuel (n / 10) (Nat.digitChar (n % 10) :: ds)
        (by omega)
      refine ⟨pre ++ [Nat.digitChar (n % 10)], by simp [hp], by simp, ?_, ?_⟩
      · intro c hc'
        rcases List.mem_append.mp hc' with h1 | h1
        · exact hc c h1
        · simp at h1; subst h1; exact hd.1
      · simp only [List.foldl_append, hf, List.foldl_cons, List.foldl_nil, digitStep, hd.2]
        omega

private theorem toDigits_spec (n : Nat) :
    Nat.toDigits 10 n ≠ [] ∧ (∀ c ∈ Nat.toDigits 10 n, DigitChar c) ∧
      (Nat.toDigits 10 n).foldl digitStep 0 = n := by
  obtain ⟨pre, hp, hne, hc, hf⟩ := toDigitsCore_spec (n + 1) n [] (by omega)
  simp only [List.append_nil] at hp
  simp only [Nat.toDigits, hp]
  exact ⟨hne, hc, hf⟩

private theorem digitsOf_toDigits (n : Nat) : digitsOf (Nat.toDigits 10 n) = some n := by
  obtain ⟨hne, hc, hf⟩ := toDigits_spec n
  have hall : (Nat.toDigits 10 n).all Char.isDigit = true := List.all_eq_true.mpr fun c h => (hc c h).1
  have hemp : (Nat.toDigits 10 n).isEmpty = false := by
    cases h : Nat.toDigits 10 n with
    | nil => exact absurd h hne
    | cons => rfl
  simp only [digitsOf, hemp, hall, Bool.not_true, Bool.or_false, Bool.false_eq_true, if_false]
  exact congrArg some hf

private theorem splitChar_none (c : Char) : ∀ (cur xs : List Char), (∀ x ∈ xs, x ≠ c) →
    splitChar c cur xs = [cur.reverse ++ xs]
  | cur, [], _ => by simp [splitChar]
  | cur, x :: xs, h => by
    have hx : (x == c) = false := by simpa using h x (List.mem_cons_self ..)
    simp only [splitChar, hx, Bool.false_eq_true, if_false]
    rw [splitChar_none c (x :: cur) xs fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

private theorem intData (m : Int) :
    (toString m).data = (if m < 0 then ['-'] else []) ++ Nat.toDigits 10 m.natAbs := by
  cases m with
  | ofNat k => rfl
  | negSucc k => simp only [Int.negSucc_lt_zero, if_true]; rfl

private theorem numData (n : WireNumber) :
    (encode (.num n)).data = (toString n.mantissa).data ++
      (if n.exponent = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 n.exponent) := by
  simp only [encode, encodeInto]
  split
  · rename_i h; simp at h; simp [h]
  · rename_i h; simp at h
    simp [h, show ∀ s : String, toString s = s from fun _ => rfl,
      show (toString n.exponent).data = Nat.toDigits 10 n.exponent from rfl]

private theorem numberChars_encode (n : WireNumber) :
    numberChars (encode (.num n)).data = some n := by
  obtain ⟨m, e⟩ := n
  rw [numData, intData]
  obtain ⟨hne, hc, _⟩ := toDigits_spec m.natAbs
  have hc' := hc
  obtain ⟨d, ds, hds⟩ : ∃ d ds, Nat.toDigits 10 m.natAbs = d :: ds := by
    cases h : Nat.toDigits 10 m.natAbs with
    | nil => exact absurd h hne
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hdm : d ≠ '-' := (hc d (by rw [hds]; exact List.mem_cons_self ..)).2.2.2.2.1
  have hlow : ∀ l : List Char, (∀ c ∈ l, DigitChar c) → l.map Char.toLower = l := by
    intro l hl
    conv => rhs; rw [← List.map_id l]
    exact List.map_congr_left fun c hcl => (hl c hcl).2.2.2.2.2
  have hnoE : ∀ c ∈ Nat.toDigits 10 m.natAbs, c ≠ 'e' := fun c h => (hc c h).2.2.1
  have hnoDot : ∀ c ∈ Nat.toDigits 10 m.natAbs, c ≠ '.' := fun c h => (hc c h).2.2.2.1
  have hsplitDot : splitChar '.' [] (Nat.toDigits 10 m.natAbs) = [Nat.toDigits 10 m.natAbs] := by
    rw [splitChar_none _ _ _ hnoDot]; simp
  have hunsigned : (if (((if m < 0 then ['-'] else []) ++ Nat.toDigits 10 m.natAbs ++
      (if e = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 e)).head? == some '-') then
        (((if m < 0 then ['-'] else []) ++ Nat.toDigits 10 m.natAbs ++
          (if e = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 e)).drop 1)
      else ((if m < 0 then ['-'] else []) ++ Nat.toDigits 10 m.natAbs ++
          (if e = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 e))) =
      Nat.toDigits 10 m.natAbs ++ (if e = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 e) := by
    by_cases hm : m < 0
    · simp [hm]
    · simp [hm, hds, hdm]
  have hneg : ((((if m < 0 then ['-'] else []) ++ Nat.toDigits 10 m.natAbs ++
      (if e = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 e)).head? == some '-')) = decide (m < 0) := by
    by_cases hm : m < 0
    · simp [hm]
    · simp [hm, hds, hdm]
  have hvalue : (if decide (m < 0) = true then -Int.ofNat m.natAbs else Int.ofNat m.natAbs) = m := by
    by_cases hm : m < 0
    · simp [hm]; omega
    · simp [hm]; omega
  have hexpLow : (if e = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 e).map Char.toLower =
      (if e = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 e) := by
    split
    · rfl
    · simp only [List.map_cons, hlow _ (toDigits_spec e).2.1]; rfl
  simp only [numberChars, List.append_assoc] at hunsigned hneg ⊢
  rw [hunsigned, hneg, List.map_append, hlow _ hc, hexpLow]
  by_cases he : e = 0
  · subst he
    simp only [if_true, List.append_nil]
    rw [splitChar_none _ _ _ hnoE]
    simp only [List.reverse_nil, List.nil_append, Option.bind_eq_bind, Option.some_bind, hsplitDot,
      digitsOf_toDigits, Option.bind_some]
    simp only [hvalue, Int.ofNat_zero, Int.sub_zero, ge_iff_le, Int.le_refl, if_true]
    rfl
  · simp only [he, if_false]
    have hsplit : splitChar 'e' [] (Nat.toDigits 10 m.natAbs ++ 'e' :: '-' :: Nat.toDigits 10 e) =
        [Nat.toDigits 10 m.natAbs, '-' :: Nat.toDigits 10 e] := by
      have hE : ∀ x ∈ Nat.toDigits 10 e, x ≠ 'e' := fun c h => ((toDigits_spec e).2.1 c h).2.2.1
      have : ∀ (cur pre : List Char), (∀ x ∈ pre, x ≠ 'e') →
          splitChar 'e' cur (pre ++ 'e' :: '-' :: Nat.toDigits 10 e) =
            [cur.reverse ++ pre, '-' :: Nat.toDigits 10 e] := by
        intro cur pre hpre
        induction pre generalizing cur with
        | nil =>
          simp only [List.nil_append, splitChar, beq_self_eq_true, if_true, List.append_nil]
          simp only [splitChar_none 'e' ['-'] _ hE, splitChar_none 'e' [] _ hE]
          simp
        | cons x xs ih =>
          have hx : (x == 'e') = false := by simpa using hpre x (List.mem_cons_self ..)
          simp only [List.cons_append, splitChar, hx, Bool.false_eq_true, if_false]
          rw [ih (x :: cur) fun y hy => hpre y (List.mem_cons_of_mem _ hy)]
          simp
      simpa using this [] _ hnoE
    rw [hsplit]
    simp only [List.head?_cons, beq_self_eq_true, if_true, Bool.true_or, List.drop_one,
      List.tail_cons, Option.bind_eq_bind, digitsOf_toDigits, Option.some_bind, hsplitDot,
      Option.bind_some]
    simp only [hvalue]
    have : Int.ofNat 0 - -1 * Int.ofNat e ≥ 0 := by simp only [Int.ofNat_eq_coe]; omega
    have h2 : (Int.ofNat 0 - -1 * Int.ofNat e).toNat = e := by simp only [Int.ofNat_eq_coe]; omega
    simp only [this, if_true, h2]

/-! ### Parser steps -/

private theorem peek_none_of_drop {input : Array Char} {i : Nat} (h : input.toList.drop i = []) :
    input[i]? = none := by
  rw [List.drop_eq_nil_iff, Array.length_toList] at h
  exact Array.getElem?_eq_none h

/-- Text that cannot start or continue a token. -/
private def NoWs (rest : List Char) : Prop := ∀ c r, rest = c :: r → c.isWhitespace = false

private theorem whitespace_none {input : Array Char} {i : Nat} (h : NoWs (input.toList.drop i)) :
    ∀ n, whitespace n input i = .ok ((), i)
  | 0 => rfl
  | n + 1 => by
    cases hd : input.toList.drop i with
    | nil =>
      simp [whitespace, parser_bind_run, parser_peek_run, peek_none_of_drop hd, except_ok_bind_run,
        parser_pure_run]
    | cons c r =>
      have hc := h c r hd
      simp [whitespace, parser_bind_run, parser_peek_run, peek_of_drop hd, except_ok_bind_run, hc,
        parser_pure_run]

private theorem whitespace_one {input : Array Char} {i : Nat} {rest : List Char}
    (h : input.toList.drop i = ' ' :: rest) (hr : NoWs rest) :
    ∀ n, 0 < n → whitespace n input i = .ok ((), i + 1)
  | n + 1, _ => by
    have hn := whitespace_none (input := input) (i := i + 1) (by rw [drop_next h]; exact hr) n
    simp [whitespace, parser_bind_run, parser_peek_run, peek_of_drop h, except_ok_bind_run,
      parser_advance_run, hn]

private theorem eat_hit {input : Array Char} {i : Nat} {c : Char} {r : List Char}
    (h : input.toList.drop i = c :: r) : eat c input i = .ok (true, i + 1) := by
  simp [eat, parser_bind_run, parser_peek_run, peek_of_drop h, except_ok_bind_run,
    parser_advance_run, parser_pure_run]
  rfl

private theorem eat_miss {input : Array Char} {i : Nat} {c d : Char} {r : List Char}
    (h : input.toList.drop i = d :: r) (hd : d ≠ c) : eat c input i = .ok (false, i) := by
  simp [eat, parser_bind_run, parser_peek_run, peek_of_drop h, except_ok_bind_run, hd,
    parser_pure_run]

private theorem expect_hit {input : Array Char} {i : Nat} {c : Char} {r : List Char}
    (h : input.toList.drop i = c :: r) : expect c input i = .ok ((), i + 1) := by
  simp only [expect, parser_bind_run, eat_hit h, except_ok_bind_run]
  rfl

private theorem remaining_run (input : Array Char) (i : Nat) :
    remaining input i = .ok ((input.toList.drop i).length, i) := by
  simp only [List.length_drop, Array.length_toList]; rfl

private theorem push_mk (acc : String) (c : Char) (cs : List Char) :
    acc.push c ++ String.mk cs = acc ++ String.mk (c :: cs) := by
  apply String.ext
  simp [String.push, String.append, List.append_assoc]

private theorem atom_run {input : Array Char} {rest : List Char}
    (hr : ∀ c r, rest = c :: r → AtomChar c = false) :
    ∀ (cs : List Char) (fuel i : Nat) (acc : String), input.toList.drop i = cs ++ rest →
      (∀ c ∈ cs, AtomChar c = true) → cs.length ≤ fuel →
      atom fuel acc input i = .ok (acc ++ String.mk cs, i + cs.length)
  | [], fuel, i, acc, h, _, _ => by
    have hacc : acc ++ String.mk [] = acc := String.ext (by simp)
    cases fuel with
    | zero => simp [atom, parser_pure_run, hacc]
    | succ fuel =>
      cases hd : rest with
      | nil =>
        rw [hd] at h
        simp [atom, parser_bind_run, parser_peek_run, peek_none_of_drop (by simpa using h),
          except_ok_bind_run, parser_pure_run, hacc]
      | cons c r =>
        rw [hd] at h
        have hc : ¬ (((c.isWhitespace = false ∧ ¬c = '(') ∧ ¬c = ')') ∧ ¬c = '"') := by
          simpa [AtomChar] using hr c r hd
        simp [atom, parser_bind_run, parser_peek_run, peek_of_drop (by simpa using h),
          except_ok_bind_run, parser_pure_run, hacc, hc]
  | c :: cs, fuel + 1, i, acc, h, hcs, hlen => by
    have hc := hcs c (List.mem_cons_self ..)
    simp only [AtomChar] at hc
    have hrest := atom_run hr cs fuel (i + 1) (acc.push c) (drop_next h)
      (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) (by simp at hlen; omega)
    simp only [atom, parser_bind_run, parser_peek_run, peek_of_drop h, except_ok_bind_run, hc,
      if_true, parser_advance_run, hrest, push_mk]
    simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
  | _ :: _, 0, _, _, _, _, hlen => by simp at hlen

/-! ### Values -/

private theorem atom_space : AtomChar ' ' = false := by decide
private theorem atom_close : AtomChar ')' = false := by decide

private theorem data_encode_str (str : String) :
    (encode (.str str)).data = '"' :: (str.data.flatMap escapeChar ++ ['"']) := by
  simp [encode, encodeInto, quote]

private theorem num_chars (n : WireNumber) :
    (∀ c ∈ (encode (.num n)).data, AtomChar c = true) ∧
      ∃ c r, (encode (.num n)).data = c :: r ∧ (c = '-' ∨ c.isDigit = true) := by
  rw [numData, intData]
  have hd := (toDigits_spec n.mantissa.natAbs)
  have he := (toDigits_spec n.exponent)
  refine ⟨fun c hc => ?_, ?_⟩
  · simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · split at hc
      · simp at hc; subst hc; decide
      · simp at hc
    · exact (hd.2.1 c hc).2.1
    · split at hc
      · simp at hc
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · decide
        · decide
        · exact (he.2.1 c hc).2.1
  · split
    · exact ⟨'-', _, rfl, .inl rfl⟩
    · obtain ⟨d, ds, hds⟩ : ∃ d ds, Nat.toDigits 10 n.mantissa.natAbs = d :: ds := by
        cases h : Nat.toDigits 10 n.mantissa.natAbs with
        | nil => exact absurd h hd.1
        | cons d ds => exact ⟨d, ds, rfl⟩
      refine ⟨d, _, by rw [hds]; rfl, .inr (hd.2.1 d (by rw [hds]; exact List.mem_cons_self ..)).1⟩

private theorem encode_head (v : WireValue) :
    ∃ c r, (encode v).data = c :: r ∧ c.isWhitespace = false ∧ c ≠ ')' := by
  cases v with
  | null => exact ⟨_, _, rfl, by decide, by decide⟩
  | bool b => cases b
              · exact ⟨_, _, rfl, by decide, by decide⟩
              · exact ⟨_, _, rfl, by decide, by decide⟩
  | num n =>
    obtain ⟨hall, c, r, hcr, hc⟩ := num_chars n
    have ha := hall c (by rw [hcr]; exact List.mem_cons_self ..)
    simp only [AtomChar, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at ha
    exact ⟨c, r, hcr, ha.1.1.1, ha.1.2⟩
  | str s => exact ⟨'"', _, data_encode_str s, by decide, by decide⟩
  | arr xs => cases xs; exact ⟨'(', _, by rw [data_encode_arr]; rfl, by decide, by decide⟩
  | obj fs => exact ⟨'(', _, by rw [data_encode_obj]; rfl, by decide, by decide⟩

private theorem noWs_of {l : List Char} {c : Char} {r : List Char} (h : l = c :: r)
    (hc : c.isWhitespace = false) : NoWs l := by
  intro c' r' h'; rw [h] at h'; cases h'; exact hc

private theorem bareKey_chars {k : String} (h : bareKey k = true) :
    k.data ≠ [] ∧ ∀ c ∈ k.data, AtomChar c = true ∧ c ≠ '"' := by
  simp only [bareKey, Bool.and_eq_true, Bool.not_eq_true', String.isEmpty, List.all_eq_true] at h
  refine ⟨fun he => by simp [String.endPos, String.utf8ByteSize, he] at h; exact h rfl, fun c hc => ?_⟩
  have := h.2 c hc
  have hcases : c.isAlphanum = true ∨ c = '_' ∨ c = '-' ∨ c = '$' := by
    simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using this
  have hws : c.isWhitespace = false := by
    rcases hcases with h1 | rfl | rfl | rfl
    · cases hw : c.isWhitespace
      · rfl
      · have : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by
          simpa [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hw
        rcases this with rfl | rfl | rfl | rfl <;> simp at h1 <;> exact absurd h1 (by decide)
    all_goals decide
  have hne : c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '"' := by
    rcases hcases with h1 | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h1 (by decide))
    all_goals decide
  simp [AtomChar, hws, hne.1, hne.2.1, hne.2.2]

private theorem value_ws {input : Array Char} {i : Nat} {v : WireValue} {rest : List Char}
    (h : input.toList.drop i = (encode v).data ++ rest) : ∀ n, whitespace n input i = .ok ((), i) := by
  obtain ⟨c0, r0, h0, hws0, _⟩ := encode_head v
  exact whitespace_none (noWs_of (by rw [h, h0]; rfl) hws0)

private theorem value_fuel {v : WireValue} {c : Char} {r : List Char} {fuel : Nat}
    (h0 : (encode v).data = c :: r) (hf : (encode v).data.length ≤ fuel) : ∃ f, fuel = f + 1 :=
  ⟨fuel - 1, by rw [h0] at hf; simp at hf; omega⟩

private theorem value_skip_space {input : Array Char} {i : Nat} {c : Char} {r : List Char}
    (h : input.toList.drop i = ' ' :: c :: r) (hc : c.isWhitespace = false) (f : Nat) :
    value (f + 1) input i = value (f + 1) input (i + 1) := by
  have h1 := whitespace_one h (noWs_of rfl hc)
  have h2 := whitespace_none (input := input) (i := i + 1) (noWs_of (drop_next h) hc)
  simp only [value, parser_bind_run, remaining_run, except_ok_bind_run,
    h1 ((input.toList.drop i).length) (by rw [h]; simp), h2]

private theorem key_head (k : String) :
    ∃ c r, (key k).data = c :: r ∧ c.isWhitespace = false := by
  unfold key
  split
  · rename_i hb
    obtain ⟨hne, hc⟩ := bareKey_chars hb
    obtain ⟨c, r, hcr⟩ : ∃ c r, k.data = c :: r := by
      cases h : k.data with
      | nil => exact absurd h hne
      | cons c r => exact ⟨c, r, rfl⟩
    have := (hc c (by rw [hcr]; exact List.mem_cons_self ..)).1
    simp only [AtomChar, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨c, r, hcr, this.1.1.1⟩
  · exact ⟨'"', _, rfl, by decide⟩

mutual
private theorem value_encode : ∀ (v : WireValue), Canonical v → ∀ (input : Array Char) (i fuel : Nat)
    (rest : List Char), input.toList.drop i = (encode v).data ++ rest →
    (∀ c r, rest = c :: r → AtomChar c = false) → (encode v).data.length ≤ fuel →
    value fuel input i = .ok (v, i + (encode v).data.length)
  | .null, _, input, i, fuel, rest, h, hs, hf => by
    have h0 : (encode .null).data = ['n','u','l','l'] := rfl
    have hw : ∀ n, whitespace n input i = .ok ((), i) := value_ws h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := value_fuel h0 hf
    rw [h0] at h
    have ha := atom_run hs ['n','u','l','l'] ((input.toList.drop i).length) i "" h (by decide)
      (by rw [h]; simp)
    rw [value]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw,
      eat_miss h (by decide : 'n' ≠ '"'), eat_miss h (by decide : 'n' ≠ '('), ha,
      Bool.false_eq_true, ↓reduceIte, parser_pure_run, String.empty_append]
    rfl
  | .bool true, _, input, i, fuel, rest, h, hs, hf => by
    have h0 : (encode (.bool true)).data = ['t','r','u','e'] := rfl
    have hw : ∀ n, whitespace n input i = .ok ((), i) := value_ws h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := value_fuel h0 hf
    rw [h0] at h
    have ha := atom_run hs ['t','r','u','e'] ((input.toList.drop i).length) i "" h (by decide)
      (by rw [h]; simp)
    rw [value]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw,
      eat_miss h (by decide : 't' ≠ '"'), eat_miss h (by decide : 't' ≠ '('), ha,
      Bool.false_eq_true, ↓reduceIte, parser_pure_run, String.empty_append]
    rfl
  | .bool false, _, input, i, fuel, rest, h, hs, hf => by
    have h0 : (encode (.bool false)).data = ['f','a','l','s','e'] := rfl
    have hw : ∀ n, whitespace n input i = .ok ((), i) := value_ws h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := value_fuel h0 hf
    rw [h0] at h
    have ha := atom_run hs ['f','a','l','s','e'] ((input.toList.drop i).length) i "" h (by decide)
      (by rw [h]; simp)
    rw [value]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw,
      eat_miss h (by decide : 'f' ≠ '"'), eat_miss h (by decide : 'f' ≠ '('), ha,
      Bool.false_eq_true, ↓reduceIte, parser_pure_run, String.empty_append]
    rfl
  | .num n, _, input, i, fuel, rest, h, hs, hf => by
    obtain ⟨hall, c, r, hcr, hc⟩ := num_chars n
    have h0 := hcr
    have hw : ∀ n, whitespace n input i = .ok ((), i) := value_ws h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := value_fuel h0 hf
    have hcq : c ≠ '"' := by
      rcases hc with rfl | hc
      · decide
      · rintro rfl; exact absurd hc (by decide)
    have hcp : c ≠ '(' := by
      rcases hc with rfl | hc
      · decide
      · rintro rfl; exact absurd hc (by decide)
    have h' : input.toList.drop i = c :: (r ++ rest) := by rw [h, hcr]; rfl
    have ha := atom_run hs (encode (.num n)).data ((input.toList.drop i).length) i "" h hall
      (by rw [h]; simp)
    rw [value]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw, eat_miss h' hcq,
      eat_miss h' hcp, ha, Bool.false_eq_true, ↓reduceIte, parser_pure_run, String.empty_append]
    have hnum : number (String.mk (encode (.num n)).data) = some n := numberChars_encode n
    have hnot : ∀ w : String, w.data.head? = some 't' ∨ w.data.head? = some 'f' ∨
        w.data.head? = some 'n' → String.mk (encode (.num n)).data ≠ w := by
      intro w hw' heq
      have := congrArg (fun s : String => s.data.head?) heq
      simp only [hcr, List.head?_cons] at this
      rw [← this] at hw'
      rcases hc with rfl | hc <;> rcases hw' with hw' | hw' | hw' <;> simp at hw' <;>
        subst hw' <;> exact absurd hc (by decide)
    have h1 := hnot "true" (by decide)
    have h2 := hnot "false" (by decide)
    have h3 := hnot "null" (by decide)
    generalize String.mk (encode (.num n)).data = T at hnum h1 h2 h3 ⊢
    split
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · simp only [hnum, parser_pure_run]
  | .str str, _, input, i, fuel, rest, h, hs, hf => by
    have hd := data_encode_str str
    have h0 := hd
    have hw : ∀ n, whitespace n input i = .ok ((), i) := value_ws h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := value_fuel h0 hf
    have h1 : input.toList.drop i = '"' :: (str.data.flatMap escapeChar ++ '"' :: rest) := by
      rw [h, hd]; simp
    have hbody := stringBody_escaped str.data (i + 1) rest.length "" rest (drop_next h1)
    have hrem : (input.toList.drop (i + 1)).length = (str.data.flatMap escapeChar).length + 1 + rest.length := by
      rw [drop_next h1]; simp; omega
    rw [value]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw, eat_hit h1, ↓reduceIte,
      hrem, hbody, parser_pure_run, String.empty_append]
    simp [hd]
    omega
  | .arr ⟨xs⟩, hv, input, i, fuel, rest, h, hs, hf => by
    have hd := data_encode_arr xs
    have h0 : (encode (.arr ⟨xs⟩)).data = '(' :: _ := hd
    have hw : ∀ n, whitespace n input i = .ok ((), i) := value_ws h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := value_fuel h0 hf
    let flat := xs.flatMap (fun x => ' ' :: (encode x).data)
    have h1 : input.toList.drop i = '(' :: (['l', 'i', 's', 't'] ++ (flat ++ ')' :: rest)) := by
      rw [h, hd]; simp [flat]
    have h2 := drop_next h1
    have hstop : ∀ c r, flat ++ ')' :: rest = c :: r → AtomChar c = false := by
      intro c r hcr
      cases xs with
      | nil => simp [flat] at hcr; rw [← hcr.1]; exact atom_close
      | cons x xs => simp [flat] at hcr; rw [← hcr.1]; exact atom_space
    have ha := atom_run hstop ['l','i','s','t'] ((input.toList.drop (i + 1)).length) (i + 1) "" h2
      (by decide) (by rw [h2]; simp)
    have hw1 : ∀ n, whitespace n input (i + 1) = .ok ((), i + 1) :=
      whitespace_none (noWs_of h2 (by decide))
    have he := elements_encode xs hv input (i + 1 + ['l','i','s','t'].length) fuel rest #[] (by
      rw [← List.drop_drop, h2]; simp [flat])
      (by rw [hd] at hf; simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega)
    rw [value]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw,
      eat_miss h1 (by decide : '(' ≠ '"'), eat_hit h1, hw1, ha, Bool.false_eq_true, ↓reduceIte,
      parser_pure_run, String.empty_append, he]
    rw [hd]
    simp [flat, except_ok_bind_run]
    omega
  | .obj fs, hv, input, i, fuel, rest, h, hs, hf => by
    have hd := data_encode_obj fs
    have h0 : (encode (.obj fs)).data = '(' :: _ := hd
    have hw : ∀ n, whitespace n input i = .ok ((), i) := value_ws h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := value_fuel h0 hf
    let flat := fs.flatMap entryData
    have h1 : input.toList.drop i = '(' :: (['m', 'a', 'p'] ++ (flat ++ ')' :: rest)) := by
      rw [h, hd]; simp [flat]
    have h2 := drop_next h1
    have hstop : ∀ c r, flat ++ ')' :: rest = c :: r → AtomChar c = false := by
      intro c r hcr
      cases fs with
      | nil => simp [flat] at hcr; rw [← hcr.1]; exact atom_close
      | cons e fs => simp [flat, entryData] at hcr; rw [← hcr.1]; exact atom_space
    have ha := atom_run hstop ['m','a','p'] ((input.toList.drop (i + 1)).length) (i + 1) "" h2
      (by decide) (by rw [h2]; simp)
    have hw1 : ∀ n, whitespace n input (i + 1) = .ok ((), i + 1) :=
      whitespace_none (noWs_of h2 (by decide))
    have hne : fs.Pairwise (fun a b => a.1 ≠ b.1) := hv.1.imp fun h => h.2
    have he := entries_encode fs hv.2 hne input (i + 1 + ['m','a','p'].length) fuel rest [] (by simp) (by
      rw [← List.drop_drop, h2]; simp [flat])
      (by rw [hd] at hf; simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega)
    have hsorted : fs.mergeSort (fun a b => decide (a.1 ≤ b.1)) = fs :=
      List.mergeSort_of_sorted (hv.1.imp fun h => by simpa using h.1)
    rw [value]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw,
      eat_miss h1 (by decide : '(' ≠ '"'), eat_hit h1, hw1, ha, Bool.false_eq_true, ↓reduceIte,
      parser_pure_run, String.empty_append, he]
    rw [hd]
    simp [flat, WireValue.mkObj, hsorted, except_ok_bind_run]
    omega

private theorem elements_encode : ∀ (xs : List WireValue), CanonicalList xs →
    ∀ (input : Array Char) (i fuel : Nat) (rest : List Char) (acc : Array WireValue),
    input.toList.drop i = xs.flatMap (fun x => ' ' :: (encode x).data) ++ ')' :: rest →
    (xs.flatMap (fun x => ' ' :: (encode x).data)).length + 1 ≤ fuel →
    elements fuel acc input i =
      .ok (⟨acc.toList ++ xs⟩, i + (xs.flatMap (fun x => ' ' :: (encode x).data)).length + 1)
  | [], _, input, i, fuel, rest, acc, h, hf => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.flatMap_nil, List.nil_append] at h
    rw [elements]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run,
      whitespace_none (noWs_of h (by decide)), eat_hit h, ↓reduceIte, parser_pure_run]
    simp
  | x :: xs, hv, input, i, fuel, rest, acc, h, hf => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨c0, r0, h0, hws0, hc0⟩ := encode_head x
    let flat := xs.flatMap (fun x => ' ' :: (encode x).data)
    have h1 : input.toList.drop i = ' ' :: ((encode x).data ++ (flat ++ ')' :: rest)) := by
      rw [h]; simp [flat]
    have h2 := drop_next h1
    have h2' : input.toList.drop (i + 1) = c0 :: (r0 ++ (flat ++ ')' :: rest)) := by rw [h2, h0]; rfl
    have hw := whitespace_one h1 (noWs_of (by rw [h0]; rfl) hws0)
    have hstop : ∀ c r, flat ++ ')' :: rest = c :: r → AtomChar c = false := by
      intro c r hcr
      cases xs with
      | nil => simp [flat] at hcr; rw [← hcr.1]; exact atom_close
      | cons y ys => simp [flat] at hcr; rw [← hcr.1]; exact atom_space
    have hv1 := value_encode x hv.1 input (i + 1) fuel (flat ++ ')' :: rest) h2 hstop
      (by simp [flat] at hf; omega)
    have hrest := elements_encode xs hv.2 input (i + 1 + (encode x).data.length) fuel rest (acc.push x)
      (by rw [← List.drop_drop, h2]; simp [flat]) (by simp [flat] at hf ⊢; omega)
    rw [elements]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run, hw ((input.toList.drop i).length) (by rw [h1]; simp),
      eat_miss h2' hc0, Bool.false_eq_true, ↓reduceIte, parser_pure_run, hv1, hrest]
    simp [flat]
    omega

private theorem entries_encode : ∀ (fs : List (String × WireValue)), CanonicalEntries fs →
    fs.Pairwise (fun a b => a.1 ≠ b.1) →
    ∀ (input : Array Char) (i fuel : Nat) (rest : List Char) (acc : List (String × WireValue)),
    (∀ a ∈ acc, ∀ b ∈ fs, a.1 ≠ b.1) →
    input.toList.drop i = fs.flatMap entryData ++ ')' :: rest →
    (fs.flatMap entryData).length + 1 ≤ fuel →
    entries fuel acc input i = .ok (acc.reverse ++ fs, i + (fs.flatMap entryData).length + 1)
  | [], _, _, input, i, fuel, rest, acc, _, h, hf => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.flatMap_nil, List.nil_append] at h
    rw [entries]
    simp only [parser_bind_run, remaining_run, except_ok_bind_run,
      whitespace_none (noWs_of h (by decide)), eat_hit h, ↓reduceIte, parser_pure_run]
    simp
  | (k, v) :: fs, hv, hne, input, i, fuel, rest, acc, hacc, h, hf => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    let flat := fs.flatMap entryData
    have h1 : input.toList.drop i =
        ' ' :: '(' :: ((key k).data ++ ' ' :: ((encode v).data ++ ')' :: (flat ++ ')' :: rest))) := by
      rw [h]; simp [flat, entryData]
    have h2 := drop_next h1
    have h3 := drop_next h2
    have hw := whitespace_one h1 (noWs_of rfl (by decide))
    obtain ⟨cv, rv, hcv, hwsv, _⟩ := encode_head v
    obtain ⟨ck, rk, hck, hwsk⟩ := key_head k
    have hfuel : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
      simp only [List.flatMap_cons, List.length_append, entryData, List.length_cons, hcv] at hf; omega⟩
    obtain ⟨f, rfl⟩ := hfuel
    -- After the key: one space, the value, `)`, then the remaining entries.
    let p := i + 2 + (key k).data.length
    have hp : input.toList.drop p = ' ' :: cv :: (rv ++ ')' :: (flat ++ ')' :: rest)) := by
      rw [← List.drop_drop, h3]; simp [hcv]
    have hp' : input.toList.drop (p + 1) = (encode v).data ++ ')' :: (flat ++ ')' :: rest) := by
      rw [drop_next hp, hcv]; rfl
    have hv1 := value_encode v hv.1 input (p + 1) (f + 1) (')' :: (flat ++ ')' :: rest))
      hp' (fun c r h => by cases h; exact atom_close)
      (by simp only [List.flatMap_cons, List.length_append, entryData, List.length_cons] at hf; omega)
    have hv0 : value (f + 1) input p = .ok (v, p + 1 + (encode v).data.length) := by
      rw [value_skip_space hp hwsv]; exact hv1
    let q := p + 1 + (encode v).data.length
    have hq : input.toList.drop q = ')' :: (flat ++ ')' :: rest) := by
      rw [← List.drop_drop, hp']; simp
    have hrest := entries_encode fs hv.2 (List.pairwise_cons.mp hne).2 input (q + 1) (f + 1) rest
      ((k, v) :: acc)
      (by
        intro a ha b hb
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (List.pairwise_cons.mp hne).1 b hb
        · exact hacc a ha b (List.mem_cons_of_mem _ hb))
      (drop_next hq)
      (by simp only [List.flatMap_cons, List.length_append, entryData, List.length_cons] at hf; omega)
    have hnot : (acc.any fun x => x.1 == k) = false := by
      rw [List.any_eq_false]
      intro a ha heq
      exact hacc a ha (k, v) (List.mem_cons_self ..) (by simpa using heq)
    have hw3 : ∀ n, whitespace n input (i + 1 + 1) = .ok ((), i + 1 + 1) :=
      whitespace_none (noWs_of (by rw [h3, hck]; rfl) hwsk)
    have hwq : ∀ n, whitespace n input q = .ok ((), q) := whitespace_none (noWs_of hq (by decide))
    have hfinal : (acc.reverse ++ (k, v) :: fs, q + 1 + (List.flatMap entryData fs).length + 1) =
        (acc.reverse ++ (k, v) :: fs, i + (List.flatMap entryData ((k, v) :: fs)).length + 1) := by
      simp only [q, p, List.flatMap_cons, List.length_append, entryData, List.length_cons]
      congr 1; simp; omega
    rw [entries]
    by_cases hb : bareKey k = true
    · have hkd : (key k).data = k.data := by simp [key, hb]
      obtain ⟨hne', hcs⟩ := bareKey_chars hb
      have hdk : input.toList.drop (i + 1 + 1) =
          k.data ++ (' ' :: ((encode v).data ++ ')' :: (flat ++ ')' :: rest))) := by
        rw [h3, hkd]
      have hck' : ck ≠ '"' := by
        rw [hkd] at hck
        exact (hcs ck (by rw [hck]; exact List.mem_cons_self ..)).2
      have ha := atom_run (fun c r h => by cases h; exact atom_space) k.data
        ((input.toList.drop (i + 1 + 1)).length) (i + 1 + 1) "" hdk (fun c hc => (hcs c hc).1)
        (by rw [hdk]; simp)
      have hk : "" ++ String.mk k.data = k := by simp
      have hpk : i + 1 + 1 + k.data.length = p := by simp only [p, hkd]
      simp only [parser_bind_run, remaining_run, except_ok_bind_run, parser_pure_run,
        hw ((input.toList.drop i).length) (by rw [h1]; simp), eat_miss h2 (by decide : '(' ≠ ')'),
        Bool.false_eq_true, ↓reduceIte, expect_hit h2, hw3,
        eat_miss (by rw [h3, hck]; rfl : input.toList.drop (i + 1 + 1) = ck :: _) hck', ha, hk, hb,
        hnot, hpk, hv0, hwq, expect_hit hq, hrest]
      simp only [q] at hwq hq hrest hfinal
      simp only [parser_bind_run, remaining_run, except_ok_bind_run, hwq, expect_hit hq, hrest]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hfinal ⊢
      rw [hfinal]
    · have hkd : (key k).data = '"' :: (k.data.flatMap escapeChar ++ ['"']) := by
        simp [key, hb, quote]
      have hdk : input.toList.drop (i + 1 + 1) = '"' :: (k.data.flatMap escapeChar ++
          '"' :: (' ' :: ((encode v).data ++ ')' :: (flat ++ ')' :: rest)))) := by
        rw [h3, hkd]; simp
      have hbody := stringBody_escaped k.data (i + 1 + 1 + 1) ((input.toList.drop (i + 1 + 1 + 1)).length -
        ((k.data.flatMap escapeChar).length + 1)) "" _ (drop_next hdk)
      have hlen : (k.data.flatMap escapeChar).length + 1 +
          ((input.toList.drop (i + 1 + 1 + 1)).length - ((k.data.flatMap escapeChar).length + 1)) =
          (input.toList.drop (i + 1 + 1 + 1)).length := by
        rw [drop_next hdk]; simp
      rw [hlen] at hbody
      have hk : "" ++ String.mk k.data = k := by simp
      have hpk : i + 1 + 1 + 1 + (k.data.flatMap escapeChar).length + 1 = p := by
        simp only [p, hkd]; simp; omega
      simp only [parser_bind_run, remaining_run, except_ok_bind_run, parser_pure_run,
        hw ((input.toList.drop i).length) (by rw [h1]; simp), eat_miss h2 (by decide : '(' ≠ ')'),
        Bool.false_eq_true, ↓reduceIte, expect_hit h2, hw3, eat_hit hdk, hbody, hk,
        hnot, hpk, hv0, hwq, expect_hit hq, hrest]
      simp only [q] at hwq hq hrest hfinal
      simp only [parser_bind_run, remaining_run, except_ok_bind_run, hwq, expect_hit hq, hrest]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hfinal ⊢
      rw [hfinal]
end

/-- **`decode_encode`**: every canonical value round-trips through the wire text
codec: numbers, strings with any characters, lists and maps at any depth.
`decode` sorts map entries, so a map round-trips exactly when its keys are
strictly ascending (`Canonical`). -/
theorem decode_encode (v : WireValue) (hv : Canonical v) : decode (encode v) = .ok v := by
  let input := (encode v).toList.toArray
  have h0 : input.toList.drop 0 = (encode v).data ++ [] := by simp [input, String.toList]
  have hsize : input.size = (encode v).data.length := by simp [input, String.toList]
  have hv' := value_encode v hv input 0 (input.size + 1) [] h0 (fun _ _ h => by cases h)
    (by omega)
  have hend : input.toList.drop (encode v).data.length = [] := by simp [input, String.toList]
  have hw := whitespace_none (input := input) (i := (encode v).data.length)
    (fun c r h => by rw [hend] at h; cases h)
  have hp : peek input (encode v).data.length = .ok (none, (encode v).data.length) := by
    rw [parser_peek_run, peek_none_of_drop hend]
  change ((do
    let j ← value (input.size + 1)
    whitespace (← remaining)
    unless (← peek).isNone do fail "unexpected trailing input"
    pure j : Parser WireValue) input 0).map Prod.fst = _
  simp only [parser_bind_run, parser_pure_run, except_ok_bind_run, hv', remaining_run, hw, hp,
    Nat.zero_add, Option.isNone_none, Bool.not_true, if_true, Except.map]

end CypherLean.SExpr
