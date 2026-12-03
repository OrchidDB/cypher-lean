/-!
# A backtracking matcher for XPath/XSD regular expressions

Covers the syntax used by `REGEX` and `REPLACE` (XPath Functions 3.1, section
5.6): branches, groups (capturing and `(?:`), quantifiers `* + ? {n} {n,}
{n,m}` with lazy variants, `^`/`$`, `.`, character classes with ranges,
negation and subtraction, multi-character escapes (`\d \w \s \i \c` and their
complements), a subset of `\p{..}` categories, and back-references. Flags:
`i` (case-insensitive), `s` (dot-all), `m` (multi-line), `x` (strip
whitespace), `q` (literal pattern).
-/

namespace CypherLean.Sparql.Regex

inductive Item where
  | single (c : Char)
  | range (a b : Char)
  | esc (c : Char)           -- d w s i c and upper-case complements
  | prop (name : String) (neg : Bool)
  | any                      -- '.'
  deriving Inhabited, Repr

structure Cls where
  neg : Bool
  items : List Item
  sub : Option Cls
  deriving Inhabited, Repr

inductive Rx where
  | empty
  | char (c : Char)
  | cls (c : Cls)
  | bol
  | eol
  | group (n : Option Nat) (r : Rx)
  | seq (a b : Rx)
  | alt (a b : Rx)
  | rep (r : Rx) (min : Nat) (max : Option Nat) (greedy : Bool)
  | backref (n : Nat)
  deriving Inhabited, Repr

structure Flags where
  i : Bool := false
  s : Bool := false
  m : Bool := false
  x : Bool := false
  q : Bool := false

def parseFlags (s : String) : Option Flags :=
  s.toList.foldlM (fun f c => match c with
    | 'i' => some { f with i := true } | 's' => some { f with s := true }
    | 'm' => some { f with m := true } | 'x' => some { f with x := true }
    | 'q' => some { f with q := true } | _ => none) {}

/-! ## Parsing -/

structure PS where
  cs : Array Char
  pos : Nat := 0
  groups : Nat := 0

abbrev RP := StateT PS (Except String)

def peek : RP (Option Char) := do let s ← get; pure s.cs[s.pos]?
def peek2 : RP (Option Char) := do let s ← get; pure s.cs[s.pos+1]?
def adv : RP Unit := modify fun s => { s with pos := s.pos + 1 }
def next : RP Char := do
  let some c ← peek | throw "unexpected end of pattern"
  adv; pure c

def singleEscapes : List Char := "nrt\\|.?*+(){}-[]^$".toList

def escChar (c : Char) : Char :=
  match c with | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | _ => c

def parseProp : RP String := do
  unless (← next) == '{' do throw "expected '{' after \\p"
  let mut name := ""
  repeat
    let c ← next
    if c == '}' then break
    name := name.push c
  pure name

/-- An escape after '\\' (already consumed), as a class item. -/
def parseEscape : RP Item := do
  let c ← next
  if singleEscapes.contains c then return .single (escChar c)
  if "dwsicDWSIC".toList.contains c then return .esc c
  if c == 'p' then return .prop (← parseProp) false
  if c == 'P' then return .prop (← parseProp) true
  throw s!"invalid escape \\{c}"

mutual
partial def parseClassBody : RP Cls := do
  let neg ← if (← peek) == some '^' then adv; pure true else pure false
  let mut items : List Item := []
  let mut first := true
  repeat
    let some c ← peek | throw "unterminated character class"
    if c == ']' && !first then adv; return { neg, items, sub := none }
    if c == '-' && (← peek2) == some '[' then
      adv; adv
      let sub ← parseClassBody
      unless (← next) == ']' do throw "expected ']' after class subtraction"
      return { neg, items, sub := some sub }
    first := false
    let lo ← if c == '\\' then adv; parseEscape
      else if c == '[' then throw "unescaped '[' in character class"
      else adv; pure (Item.single c)
    match lo with
    | .single a =>
      if (← peek) == some '-' && (← peek2) != some ']' && (← peek2) != some '[' then
        adv
        let hc ← next
        let hi ← if hc == '\\' then do
            match ← parseEscape with
            | .single b => pure b
            | _ => throw "invalid range end"
          else pure hc
        if hi < a then throw "invalid character range"
        items := items ++ [.range a hi]
      else items := items ++ [lo]
    | _ => items := items ++ [lo]
  return { neg, items, sub := none }

partial def parseAtom : RP (Option Rx) := do
  let some c ← peek | return none
  match c with
  | '|' | ')' => return none
  | '(' =>
    adv
    let capture ← if (← peek) == some '?' && (← peek2) == some ':' then adv; adv; pure false else pure true
    let n ← if capture then do
        let s ← get
        set { s with groups := s.groups + 1 }
        pure (some (s.groups + 1))
      else pure none
    let r ← parseAlt
    unless (← next) == ')' do throw "expected ')'"
    return some (.group n r)
  | '[' => adv; return some (.cls (← parseClassBody))
  | '.' => adv; return some (.cls { neg := false, items := [.any], sub := none })
  | '^' => adv; return some .bol
  | '$' => adv; return some .eol
  | '\\' =>
    adv
    let some d ← peek | throw "trailing backslash"
    if d.isDigit && d != '0' then
      adv
      return some (.backref (d.toNat - '0'.toNat))
    match ← parseEscape with
    | .single ch => return some (.char ch)
    | it => return some (.cls { neg := false, items := [it], sub := none })
  | '*' | '+' | '?' | '{' => throw s!"quantifier '{c}' without an atom"
  | ']' | '}' => throw s!"unescaped '{c}'"
  | _ => adv; return some (.char c)

partial def parseNat : RP (Option Nat) := do
  let mut n : Option Nat := none
  repeat
    match ← peek with
    | some d => if d.isDigit then adv; n := some ((n.getD 0) * 10 + (d.toNat - '0'.toNat)) else break
    | none => break
  return n

partial def parseQuant (r : Rx) : RP Rx := do
  let some c ← peek | return r
  let q ← match c with
    | '*' => adv; pure (some (0, none))
    | '+' => adv; pure (some (1, none))
    | '?' => adv; pure (some (0, some 1))
    | '{' =>
      adv
      let some lo ← parseNat | throw "invalid quantifier"
      let hi ← if (← peek) == some ',' then adv; parseNat else pure (some lo)
      unless (← next) == '}' do throw "invalid quantifier"
      if let some h := hi then if h < lo then throw "invalid quantifier range"
      pure (some (lo, hi))
    | _ => pure none
  match q with
  | none => return r
  | some (lo, hi) =>
    let lazy ← if (← peek) == some '?' then adv; pure true else pure false
    return .rep r lo hi (!lazy)

partial def parseBranch : RP Rx := do
  let mut acc : Rx := .empty
  repeat
    match ← parseAtom with
    | none => break
    | some a =>
      let a ← parseQuant a
      acc := match acc with | .empty => a | _ => .seq acc a
  return acc

partial def parseAlt : RP Rx := do
  let mut r ← parseBranch
  while (← peek) == some '|' do
    adv
    r := .alt r (← parseBranch)
  return r
end

def stripX (s : String) : String := Id.run do
  let mut out := ""
  let mut inClass := false
  let mut esc := false
  for c in s.toList do
    if esc then out := out.push c; esc := false; continue
    if c == '\\' then out := out.push c; esc := true; continue
    if c == '[' then inClass := true
    if c == ']' then inClass := false
    if !inClass && (c == ' ' || c == '\t' || c == '\n' || c == '\r') then continue
    out := out.push c
  return out

def compile (pattern : String) (flags : Flags) : Except String (Rx × Nat) := do
  if flags.q then
    return (pattern.toList.foldl (fun acc c => match acc with | .empty => .char c | _ => .seq acc (.char c)) .empty, 0)
  let pattern := if flags.x then stripX pattern else pattern
  let (r, st) ← (do
      let r ← parseAlt
      if (← peek).isSome then throw "unbalanced ')'"
      pure r).run { cs := pattern.toList.toArray }
  return (r, st.groups)

/-! ## Matching -/

def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c.toNat > 0x7f && !(c.toNat == 0xA0 || (0x2000 ≤ c.toNat && c.toNat ≤ 0x206F))
def isNameStart (c : Char) : Bool := c.isAlpha || c == '_' || c == ':' || c.toNat ≥ 0xC0
def isNameCharX (c : Char) : Bool := isNameStart c || c.isDigit || c == '-' || c == '.' || c.toNat == 0xB7

def propMatch (name : String) (c : Char) : Bool :=
  let n := c.toNat
  match name with
  | "L" => c.isAlpha || (n ≥ 0xC0 && n != 0xD7 && n != 0xF7)
  | "Lu" => c.isUpper || (0xC0 ≤ n && n ≤ 0xDE && n != 0xD7)
  | "Ll" => c.isLower || (0xDF ≤ n && n ≤ 0xFF && n != 0xF7)
  | "N" | "Nd" => c.isDigit
  | "P" => "!\"#%&'()*,-./:;?@[\\]_{}".toList.contains c
  | "S" => "$+<=>^`|~".toList.contains c
  | "Z" | "Zs" => c == ' ' || n == 0xA0
  | "IsBasicLatin" => n < 0x80
  | "IsLatin-1Supplement" => 0x80 ≤ n && n < 0x100
  | _ => false

def itemMatch (it : Item) (dotAll : Bool) (c : Char) : Bool :=
  match it with
  | .single a => a == c
  | .range a b => a ≤ c && c ≤ b
  | .any => dotAll || (c != '\n' && c != '\r')
  | .prop name neg => propMatch name c != neg
  | .esc e =>
    match e with
    | 'd' => c.isDigit | 'D' => !c.isDigit
    | 'w' => isWordChar c | 'W' => !isWordChar c
    | 's' => c == ' ' || c == '\t' || c == '\n' || c == '\r'
    | 'S' => !(c == ' ' || c == '\t' || c == '\n' || c == '\r')
    | 'i' => isNameStart c | 'I' => !isNameStart c
    | 'c' => isNameCharX c | 'C' => !isNameCharX c
    | _ => false

partial def clsMatch (k : Cls) (dotAll : Bool) (c : Char) : Bool :=
  let inItems := k.items.any (itemMatch · dotAll c)
  let base := if k.neg then !inItems else inItems
  base && !(match k.sub with | some s => clsMatch s dotAll c | none => false)

def lowerC (c : Char) : Char := if c.isUpper then c.toLower else
  if 0xC0 ≤ c.toNat && c.toNat ≤ 0xDE && c.toNat != 0xD7 then Char.ofNat (c.toNat + 32) else c
def upperC (c : Char) : Char := if c.isLower then c.toUpper else
  if 0xE0 ≤ c.toNat && c.toNat ≤ 0xFE && c.toNat != 0xF7 then Char.ofNat (c.toNat - 32) else c

abbrev Caps := Array (Option (Nat × Nat))

structure Ctx where
  input : Array Char
  flags : Flags

partial def mt (ctx : Ctx) (r : Rx) (i : Nat) (caps : Caps) (k : Nat → Caps → Option (Nat × Caps)) :
    Option (Nat × Caps) :=
  let inp := ctx.input
  match r with
  | .empty => k i caps
  | .char c =>
    match inp[i]? with
    | some d => if d == c || (ctx.flags.i && lowerC d == lowerC c) then k (i+1) caps else none
    | none => none
  | .cls cl =>
    match inp[i]? with
    | some d =>
      let ok := clsMatch cl ctx.flags.s d ||
        (ctx.flags.i && (clsMatch cl ctx.flags.s (lowerC d) || clsMatch cl ctx.flags.s (upperC d)))
      if ok then k (i+1) caps else none
    | none => none
  | .bol =>
    if i == 0 || (ctx.flags.m && inp[i-1]? == some '\n') then k i caps else none
  | .eol =>
    if i == inp.size || (ctx.flags.m && inp[i]? == some '\n') then k i caps else none
  | .group n r' =>
    mt ctx r' i caps fun j caps' =>
      match n with
      | some g => k j (caps'.set! g (some (i, j)))
      | none => k j caps'
  | .seq a b => mt ctx a i caps fun j caps' => mt ctx b j caps' k
  | .alt a b =>
    match mt ctx a i caps k with
    | some res => some res
    | none => mt ctx b i caps k
  | .backref n =>
    match caps[n]? with
    | some (some (s, e)) =>
      let len := e - s
      if i + len ≤ inp.size && (List.range len).all (fun j => inp[s+j]! == inp[i+j]!) then k (i + len) caps
      else none
    | _ => k i caps
  | .rep r' lo hi greedy =>
    if lo > 0 then
      mt ctx r' i caps fun j caps' => mt ctx (.rep r' (lo - 1) (hi.map (· - 1)) greedy) j caps' k
    else if hi == some 0 then k i caps
    else
      let more := fun (_ : Unit) => mt ctx r' i caps fun j caps' =>
        if j == i then none  -- no progress: stop iterating
        else mt ctx (.rep r' 0 (hi.map (· - 1)) greedy) j caps' k
      if greedy then
        match more () with
        | some res => some res
        | none => k i caps
      else
        match k i caps with
        | some res => some res
        | none => more ()

/-- First match at or after `start`: (start, end, captures). -/
def search (r : Rx) (groups : Nat) (flags : Flags) (input : Array Char) (start : Nat) :
    Option (Nat × Nat × Caps) := Id.run do
  let ctx : Ctx := { input, flags }
  let caps : Caps := Array.replicate (groups + 1) none
  for s in [start:input.size + 1] do
    if let some (e, cs) := mt ctx r s caps (fun j c => some (j, c)) then
      return some (s, e, cs)
  return none

def isMatch (pattern flagsText text : String) : Except String Bool := do
  let some flags := parseFlags flagsText | throw "invalid regex flags"
  let (r, g) ← compile pattern flags
  return (search r g flags text.toList.toArray 0).isSome

def replace (text pattern repl flagsText : String) : Except String String := do
  let some flags := parseFlags flagsText | throw "invalid regex flags"
  let (r, g) ← compile pattern flags
  let input := text.toList.toArray
  let ctx : Ctx := { input, flags }
  if (mt ctx r 0 (Array.replicate (g + 1) none) (fun j c => if j == 0 then some (j, c) else none)).isSome then
    throw "pattern matches the empty string"
  let rs := repl.toList.toArray
  -- validate the replacement string
  let mut i := 0
  while i < rs.size && !flags.q do
    if rs[i]! == '\\' then
      unless rs[i+1]? == some '\\' || rs[i+1]? == some '$' do throw "invalid replacement string"
      i := i + 2
    else if rs[i]! == '$' then
      unless (rs[i+1]?.map Char.isDigit).getD false do throw "invalid replacement string"
      i := i + 2
    else i := i + 1
  let mut out := ""
  let mut pos := 0
  repeat
    match search r g flags input pos with
    | none => break
    | some (s, e, caps) =>
      let caps := caps.set! 0 (some (s, e))
      out := out ++ String.mk (input.extract pos s).toList
      let mut j := 0
      while j < rs.size do
        let c := rs[j]!
        if c == '\\' && !flags.q then
          out := out.push rs[j+1]!
          j := j + 2
        else if c == '$' && !flags.q then
          -- longest group number that exists
          let mut n := rs[j+1]!.toNat - '0'.toNat
          j := j + 2
          while (rs[j]?.map Char.isDigit).getD false && n * 10 + (rs[j]!.toNat - '0'.toNat) ≤ g do
            n := n * 10 + (rs[j]!.toNat - '0'.toNat)
            j := j + 1
          match caps[n]? with
          | some (some (a, b)) => out := out ++ String.mk (input.extract a b).toList
          | _ => pure ()
        else
          out := out.push c
          j := j + 1
      pos := e
      if e == s then
        if s < input.size then out := out.push input[s]!
        pos := s + 1
      if pos > input.size then break
  out := out ++ String.mk (input.extract pos input.size).toList
  return out

end CypherLean.Sparql.Regex
