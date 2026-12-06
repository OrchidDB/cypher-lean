import CypherLean.Sparql.Syntax
import CypherLean.Sparql.Iri

/-!
# SPARQL 1.1 query parser

A scannerless recursive-descent parser for the SPARQL 1.1 query grammar
(section 19 of the recommendation). Codepoint escapes (`\u`, `\U`) are
replaced in a single pass before parsing, as section 19.2 requires.
-/

namespace CypherLean.Sparql.Parser

open CypherLean.Sparql

structure St where
  input : Array Char
  pos : Nat := 0
  base : String := ""
  prefixes : List (String × String) := []
  fresh : Nat := 0
  /-- In a CONSTRUCT template blank nodes are terms, elsewhere hidden variables. -/
  template : Bool := false
  /-- Blank node labels used in earlier basic graph patterns. -/
  closedLabels : List String := []
  /-- Blank node labels used in the current basic graph pattern. -/
  openLabels : List String := []
  deriving Inhabited

abbrev P := StateT St (Except String)

def fail (msg : String) : P α := do
  let s ← get
  let ctx := String.mk (s.input.extract s.pos (s.pos + 30)).toList
  throw s!"{msg} at offset {s.pos} near '{ctx}'"

def peek : P (Option Char) := do let s ← get; pure s.input[s.pos]?
def peekAt (n : Nat) : P (Option Char) := do let s ← get; pure s.input[s.pos + n]?
def adv (n : Nat := 1) : P Unit := modify fun s => { s with pos := s.pos + n }

partial def ws : P Unit := do
  match ← peek with
  | some c =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then adv; ws
    else if c == '#' then
      let rec skipLine : P Unit := do
        match ← peek with
        | some '\n' | none => pure ()
        | some _ => adv; skipLine
      skipLine; ws
  | none => pure ()

def startsWithAt (s : St) (lit : String) : Bool :=
  let cs := lit.toList
  (List.range cs.length).all fun i => s.input[s.pos + i]? == cs[i]?

/-- Consume a punctuation symbol. -/
def sym (lit : String) : P Bool := do
  ws
  let s ← get
  if startsWithAt s lit then adv lit.length; pure true else pure false

def peekSym (lit : String) : P Bool := do
  ws
  pure (startsWithAt (← get) lit)

def expect (lit : String) : P Unit := do
  unless ← sym lit do fail s!"expected '{lit}'"

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Case-insensitive keyword, not followed by a name character or ':'. -/
def peekKw (k : String) : P Bool := do
  ws
  let s ← get
  let cs := k.toList
  let ok := (List.range cs.length).all fun i =>
    (s.input[s.pos + i]?.map Char.toLower) == (cs[i]?.map Char.toLower)
  if !ok then return false
  match s.input[s.pos + cs.length]? with
  | some c => pure (!(isNameChar c) && c != ':' && c != '-')
  | none => pure true

def kw (k : String) : P Bool := do
  if ← peekKw k then adv k.length; pure true else pure false

def expectKw (k : String) : P Unit := do
  unless ← kw k do fail s!"expected {k}"

/-! ## Characters -/

def pnCharsBase (c : Char) : Bool :=
  let n := c.toNat
  c.isAlpha || (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'
def pnChars (c : Char) : Bool :=
  let n := c.toNat
  pnCharsU c || c == '-' || c.isDigit || n == 0xB7 || (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)
def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-! ## Codepoint escapes -/

def unescapeCodepoints (s : String) : Except String String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\\' && (cs[i+1]? == some 'u' || cs[i+1]? == some 'U') then
      let n := if cs[i+1]! == 'u' then 4 else 8
      let digits := (cs.extract (i+2) (i+2+n)).toList
      if digits.length == n && digits.all isHex then
        let v := digits.foldl (fun acc d => acc * 16 + hexVal d) 0
        if (0xD800 ≤ v && v ≤ 0xDFFF) || v > 0x10FFFF then
          return .error "invalid codepoint escape (surrogate or out of range)"
        out := out.push (Char.ofNat v)
        i := i + 2 + n
      else
        return .error "malformed codepoint escape"
    else if c == '\\' && cs[i+1]? == some '\\' then
      out := out ++ "\\\\"
      i := i + 2
    else
      out := out.push c
      i := i + 1
  return .ok out

/-! ## Tokens -/

def iriRef? : P (Option String) := do
  ws
  let s ← get
  unless s.input[s.pos]? == some '<' do return none
  let mut i := s.pos + 1
  let mut acc := ""
  repeat
    match s.input[i]? with
    | some '>' => break
    | some c =>
      if c.toNat ≤ 0x20 || c == '<' || c == '"' || c == '{' || c == '}' || c == '|' || c == '^' || c == '`' || c == '\\' then
        return none
      acc := acc.push c
      i := i + 1
    | none => return none
  set { s with pos := i + 1 }
  return some (Iri.resolve s.base acc)

/-- Scan a name made of `first` then `rest` characters, where the last character may not be '.'. -/
def scanName (start : Nat) (first rest : Char → Bool) (allowDot : Bool) : P Nat := do
  let s ← get
  match s.input[start]? with
  | some c => if !first c then return start
  | none => return start
  let mut i := start + 1
  while (s.input[i]?.map (fun c => rest c || (allowDot && c == '.'))).getD false do
    i := i + 1
  -- trailing dots are not part of the name
  while i > start + 1 && s.input[i-1]? == some '.' do
    i := i - 1
  return i

/-- PN_LOCAL with escapes and percent encodings, decoded. -/
def scanLocal : P String := do
  let s ← get
  let mut i := s.pos
  let mut acc := ""
  let mut lastGood := s.pos
  let mut lastAcc := ""
  let mut first := true
  repeat
    match s.input[i]? with
    | some c =>
      if c == '%' then
        match s.input[i+1]?, s.input[i+2]? with
        | some a, some b =>
          if isHex a && isHex b then
            acc := (acc.push '%').push a |>.push b
            i := i + 3
            lastGood := i; lastAcc := acc
          else fail "invalid percent escape in prefixed name"
        | _, _ => fail "invalid percent escape in prefixed name"
      else if c == '\\' then
        match s.input[i+1]? with
        | some e =>
          if "_~.-!$&'()*+,;=/?#@%".toList.contains e then
            acc := acc.push e
            i := i + 2
            lastGood := i; lastAcc := acc
          else fail "invalid escape in prefixed name"
        | none => fail "invalid escape in prefixed name"
      else if (first && (pnCharsU c || c == ':' || c.isDigit)) || (!first && (pnChars c || c == ':')) then
        acc := acc.push c
        i := i + 1
        lastGood := i; lastAcc := acc
      else if !first && c == '.' then
        acc := acc.push c
        i := i + 1
      else break
    | none => break
    first := false
  set { s with pos := lastGood }
  return lastAcc

/-- Prefixed name (PNAME_NS or PNAME_LN), resolved to an IRI. -/
def pname? : P (Option String) := do
  ws
  let s ← get
  let stop ← scanName s.pos pnCharsBase pnChars true
  unless s.input[stop]? == some ':' do return none
  let pfx := String.mk (s.input.extract s.pos stop).toList
  set { s with pos := stop + 1 }
  let localName ← scanLocal
  match (← get).prefixes.lookup pfx with
  | some ns => return some (ns ++ localName)
  | none => fail s!"undeclared prefix '{pfx}'"

def iri? : P (Option String) := do
  if let some i ← iriRef? then return some i
  pname?

def iri : P String := do
  match ← iri? with
  | some i => pure i
  | none => fail "expected an IRI"

def var? : P (Option String) := do
  ws
  let s ← get
  match s.input[s.pos]? with
  | some '?' | some '$' =>
    let isVarChar := fun c => pnCharsU c || c.isDigit || c.toNat == 0xB7 ||
      (0x300 ≤ c.toNat && c.toNat ≤ 0x36F) || (0x203F ≤ c.toNat && c.toNat ≤ 0x2040)
    let stop ← scanName (s.pos + 1) (fun c => pnCharsU c || c.isDigit) isVarChar false
    if stop == s.pos + 1 then return none
    set { s with pos := stop }
    return some (String.mk (s.input.extract (s.pos + 1) stop).toList)
  | _ => return none

def var : P String := do
  match ← var? with
  | some v => pure v
  | none => fail "expected a variable"

def blankLabel? : P (Option String) := do
  ws
  let s ← get
  unless s.input[s.pos]? == some '_' && s.input[s.pos+1]? == some ':' do return none
  let stop ← scanName (s.pos + 2) (fun c => pnCharsU c || c.isDigit) pnChars true
  if stop == s.pos + 2 then fail "empty blank node label"
  set { s with pos := stop }
  return some (String.mk (s.input.extract (s.pos + 2) stop).toList)

def stringLit? : P (Option String) := do
  ws
  let s ← get
  let some q := s.input[s.pos]? | return none
  unless q == '"' || q == '\'' do return none
  let long := s.input[s.pos+1]? == some q && s.input[s.pos+2]? == some q
  let mut i := if long then s.pos + 3 else s.pos + 1
  let mut acc := ""
  repeat
    match s.input[i]? with
    | none => fail "unterminated string"
    | some c =>
      if c == q then
        if !long then i := i + 1; break
        else if s.input[i+1]? == some q && s.input[i+2]? == some q then
          -- allow up to two extra quotes before the closing delimiter
          if s.input[i+3]? == some q then acc := acc.push q; i := i + 1; continue
          i := i + 3; break
        else acc := acc.push c; i := i + 1
      else if c == '\\' then
        let decoded ← match s.input[i+1]? with
          | some 't' => pure '\t' | some 'b' => pure (Char.ofNat 8) | some 'n' => pure '\n'
          | some 'r' => pure '\r' | some 'f' => pure (Char.ofNat 12) | some '"' => pure '"'
          | some '\'' => pure '\'' | some '\\' => pure '\\'
          | _ => fail "invalid string escape"
        acc := acc.push decoded
        i := i + 2
      else if !long && (c == '\n' || c == '\r') then fail "newline in short string"
      else acc := acc.push c; i := i + 1
  set { (← get) with pos := i }
  return some acc

def langTag? : P (Option String) := do
  let s ← get
  unless s.input[s.pos]? == some '@' do return none
  let mut i := s.pos + 1
  while (s.input[i]?.map Char.isAlpha).getD false do i := i + 1
  if i == s.pos + 1 then fail "empty language tag"
  while s.input[i]? == some '-' && ((s.input[i+1]?.map Char.isAlphanum).getD false) do
    i := i + 2
    while (s.input[i]?.map Char.isAlphanum).getD false do i := i + 1
  set { s with pos := i }
  return some (String.mk (s.input.extract (s.pos + 1) i).toList)

/-- RDFLiteral: string with optional language tag or datatype. -/
def rdfLiteral? : P (Option Term) := do
  let some lex ← stringLit? | return none
  if let some l ← langTag? then return some (.lit lex rdfLangString l)
  if startsWithAt (← get) "^^" then
    adv 2
    let dt ← iri
    return some (.lit lex dt "")
  return some (.str lex)

/-- Numeric literal (unsigned unless `signed`), keeping its lexical form. -/
def numeric? (signed : Bool := false) : P (Option Term) := do
  ws
  let s ← get
  let mut i := s.pos
  if signed && (s.input[i]? == some '+' || s.input[i]? == some '-') then i := i + 1
  let intStart := i
  while (s.input[i]?.map Char.isDigit).getD false do i := i + 1
  let intDigits := i - intStart
  let mut kind := xsdInteger
  if s.input[i]? == some '.' && ((s.input[i+1]?.map Char.isDigit).getD false) then
    i := i + 1
    while (s.input[i]?.map Char.isDigit).getD false do i := i + 1
    kind := xsdDecimal
  else if s.input[i]? == some '.' && intDigits > 0 &&
      (s.input[i+1]? == some 'e' || s.input[i+1]? == some 'E') then
    i := i + 1
    kind := xsdDecimal
  if intDigits == 0 && kind == xsdInteger then return none
  if s.input[i]? == some 'e' || s.input[i]? == some 'E' then
    let mut j := i + 1
    if s.input[j]? == some '+' || s.input[j]? == some '-' then j := j + 1
    if (s.input[j]?.map Char.isDigit).getD false then
      while (s.input[j]?.map Char.isDigit).getD false do j := j + 1
      i := j
      kind := xsdDouble
  if kind == xsdDecimal && s.input[i-1]? == some '.' then
    -- "1." followed by e without digits: not a double; back off to the integer
    i := i - 1
    kind := xsdInteger
  set { s with pos := i }
  return some (.lit (String.mk (s.input.extract s.pos i).toList) kind "")

def booleanLit? : P (Option Term) := do
  if ← kw "true" then return some (Term.bool true)
  if ← kw "false" then return some (Term.bool false)
  return none

/-! ## Fresh names and blank nodes -/

def freshVar : P String := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  return s!"_:anon{s.fresh}"

/-- A fresh blank node: a term in templates, a hidden variable in patterns. -/
def freshNode : P PTerm := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  if s.template then return .term (.bnode s!"anon{s.fresh}")
  return .var s!"_:anon{s.fresh}"

def labelNode (l : String) : P PTerm := do
  let s ← get
  if s.template then return .term (.bnode l)
  if s.closedLabels.contains l then fail s!"blank node label _:{l} used in more than one basic graph pattern"
  unless s.openLabels.contains l do set { s with openLabels := l :: s.openLabels }
  return .var s!"_:{l}"

/-- End the current basic graph pattern for blank-node-label scoping. -/
def closeBgp : P Unit := modify fun s =>
  { s with closedLabels := s.openLabels ++ s.closedLabels, openLabels := [] }

def rdfFirst := rdfNs ++ "first"
def rdfRest := rdfNs ++ "rest"
def rdfNil := rdfNs ++ "nil"
def rdfType := rdfNs ++ "type"

/-! ## Expressions -/

def builtins : List String := [
  "STR", "LANG", "LANGMATCHES", "DATATYPE", "BOUND", "IRI", "URI", "BNODE", "RAND", "ABS", "CEIL",
  "FLOOR", "ROUND", "CONCAT", "STRLEN", "UCASE", "LCASE", "ENCODE_FOR_URI", "CONTAINS", "STRSTARTS",
  "STRENDS", "STRBEFORE", "STRAFTER", "YEAR", "MONTH", "DAY", "HOURS", "MINUTES", "SECONDS",
  "TIMEZONE", "TZ", "NOW", "UUID", "STRUUID", "MD5", "SHA1", "SHA256", "SHA384", "SHA512",
  "COALESCE", "IF", "STRLANG", "STRDT", "SAMETERM", "ISIRI", "ISURI", "ISBLANK", "ISLITERAL",
  "ISNUMERIC", "REGEX", "SUBSTR", "REPLACE"]

def aggregates : List String := ["COUNT", "SUM", "MIN", "MAX", "AVG", "SAMPLE", "GROUP_CONCAT"]

/-- Arity bounds of built-in functions. -/
def arity (name : String) : Nat × Nat :=
  match name with
  | "RAND" | "NOW" | "UUID" | "STRUUID" => (0, 0)
  | "BNODE" => (0, 1)
  | "LANGMATCHES" | "CONTAINS" | "STRSTARTS" | "STRENDS" | "STRBEFORE" | "STRAFTER"
  | "STRLANG" | "STRDT" | "SAMETERM" => (2, 2)
  | "IF" => (3, 3)
  | "REGEX" | "SUBSTR" => (2, 3)
  | "REPLACE" => (3, 4)
  | "CONCAT" | "COALESCE" => (0, 1000000)
  | _ => (1, 1)

/-- Peek an identifier word (letters, digits, '_') at the current position. -/
def peekWord : P String := do
  ws
  let s ← get
  let mut i := s.pos
  while (s.input[i]?.map isNameChar).getD false do i := i + 1
  if s.input[i]? == some ':' then return ""
  return String.mk (s.input.extract s.pos i).toList

mutual
partial def expression : P Expr := do
  let mut e ← andExpr
  while ← sym "||" do
    e := .or e (← andExpr)
  return e

partial def andExpr : P Expr := do
  let mut e ← relational
  while ← sym "&&" do
    e := .and e (← relational)
  return e

partial def relational : P Expr := do
  let a ← additive
  if ← sym "=" then return .cmp .eq a (← additive)
  if ← sym "!=" then return .cmp .ne a (← additive)
  if ← sym "<=" then return .cmp .le a (← additive)
  if ← sym ">=" then return .cmp .ge a (← additive)
  if ← peekSym "<" then
    if (← iriRef?).isSome then fail "IRI where an operator was expected"
  if ← sym "<" then return .cmp .lt a (← additive)
  if ← sym ">" then return .cmp .gt a (← additive)
  if ← kw "IN" then return .inList a (← exprList) false
  if ← peekKw "NOT" then
    let save ← get
    adv 3
    if ← kw "IN" then return .inList a (← exprList) true
    set save
  return a

partial def exprList : P (List Expr) := do
  expect "("
  if ← sym ")" then return []
  let mut xs := [← expression]
  while ← sym "," do xs := xs ++ [← expression]
  expect ")"
  return xs

partial def additive : P Expr := do
  let mut e ← multiplicative
  repeat
    if ← sym "+" then e := .arith .add e (← multiplicative)
    else if ← sym "-" then e := .arith .sub e (← multiplicative)
    else break
  return e

partial def multiplicative : P Expr := do
  let mut e ← unary
  repeat
    if ← sym "*" then e := .arith .mul e (← unary)
    else if ← sym "/" then e := .arith .div e (← unary)
    else break
  return e

partial def unary : P Expr := do
  if ← peekSym "!=" then fail "unexpected '!='"
  if ← sym "!" then return .not (← primary)
  if ← sym "+" then return .plus (← primary)
  if ← sym "-" then return .neg (← primary)
  primary

partial def argList : P (List Expr) := do
  expect "("
  if ← sym ")" then return []
  let mut xs := [← expression]
  while ← sym "," do xs := xs ++ [← expression]
  expect ")"
  return xs

partial def primary : P Expr := do
  if ← sym "(" then
    let e ← expression
    expect ")"
    return e
  if let some v ← var? then return .var v
  if let some t ← rdfLiteral? then return .term t
  if let some t ← numeric? then return .term t
  if let some t ← booleanLit? then return .term t
  if let some i ← iriRef? then return ← functionTail i
  let word := (← peekWord).toUpper
  if word == "NOT" then
    adv 3
    expectKw "EXISTS"
    return .exists (← groupGraphPattern) true
  if word == "EXISTS" then
    adv 6
    return .exists (← groupGraphPattern) false
  if aggregates.contains word then
    adv word.length
    expect "("
    let distinct ← kw "DISTINCT"
    if word == "COUNT" && (← sym "*") then
      expect ")"
      return .agg word distinct none none
    let arg ← expression
    let mut sep := none
    if word == "GROUP_CONCAT" && (← sym ";") then
      expectKw "SEPARATOR"
      expect "="
      let some s ← stringLit? | fail "expected separator string"
      sep := some s
    expect ")"
    return .agg word distinct (some arg) sep
  if builtins.contains word then
    adv word.length
    if word == "BOUND" then
      expect "("
      let v ← var
      expect ")"
      return .call "BOUND" [.var v]
    let args ← argList
    let (lo, hi) := arity word
    unless lo ≤ args.length && args.length ≤ hi do fail s!"wrong number of arguments to {word}"
    let name := if word == "URI" then "IRI" else if word == "ISURI" then "ISIRI" else word
    return .call name args
  if let some i ← pname? then return ← functionTail i
  fail "expected an expression"

partial def functionTail (i : String) : P Expr := do
  if ← peekSym "(" then
    expect "("
    if ← sym ")" then return .fn i []
    let _ ← kw "DISTINCT"
    let mut xs := [← expression]
    while ← sym "," do xs := xs ++ [← expression]
    expect ")"
    return .fn i xs
  return .term (.iri i)

-- ## Triple patterns

/-- VarOrTerm / GraphTerm. -/
partial def varOrTerm? : P (Option PTerm) := do
  if let some v ← var? then return some (.var v)
  if let some i ← iri? then return some (.term (.iri i))
  if let some t ← rdfLiteral? then return some (.term t)
  if let some t ← numeric? true then return some (.term t)
  if let some t ← booleanLit? then return some (.term t)
  if let some l ← blankLabel? then return some (← labelNode l)
  if ← peekSym "[" then
    let s ← get
    adv 1
    if ← sym "]" then return some (← freshNode)
    set s
    return none
  if ← peekSym "(" then
    let s ← get
    adv 1
    if ← sym ")" then return some (.term (.iri rdfNil))
    set s
    return none
  return none

/-- A graph node: a term, or a blank node property list / collection with its triples. -/
partial def graphNode (paths : Bool) : P (PTerm × List TriplePath) := do
  if let some t ← varOrTerm? then return (t, [])
  if ← sym "[" then
    let n ← freshNode
    let ts ← propertyListNotEmpty n paths
    expect "]"
    return (n, ts)
  if ← sym "(" then
    let mut items : List (PTerm × List TriplePath) := []
    while !(← sym ")") do
      items := items ++ [← graphNode paths]
    let mut tail : PTerm := .term (.iri rdfNil)
    let mut ts : List TriplePath := []
    for (item, its) in items.reverse do
      let n ← freshNode
      ts := [⟨n, .path (.iri rdfFirst), item⟩, ⟨n, .path (.iri rdfRest), tail⟩] ++ its ++ ts
      tail := n
    return (tail, ts)
  fail "expected a graph node"

partial def verb (paths : Bool) : P (Option Predicate) := do
  if let some v ← var? then return some (.var v)
  if paths then
    let s ← get
    if ← kw "a" then
      set s
    if let some p ← path? then return some (.path p)
    return none
  if ← kw "a" then return some (.path (.iri rdfType))
  if let some i ← iri? then return some (.path (.iri i))
  return none

partial def propertyListNotEmpty (subj : PTerm) (paths : Bool) : P (List TriplePath) := do
  let some v ← verb paths | fail "expected a predicate"
  let mut ts ← objectList subj v paths
  while ← sym ";" do
    match ← verb paths with
    | some v => ts := ts ++ (← objectList subj v paths)
    | none => pure ()
  return ts

partial def objectList (subj : PTerm) (v : Predicate) (paths : Bool) : P (List TriplePath) := do
  let (o, ots) ← graphNode paths
  let mut ts := ⟨subj, v, o⟩ :: ots
  while ← sym "," do
    let (o, ots) ← graphNode paths
    ts := ts ++ ⟨subj, v, o⟩ :: ots
  return ts

/-- TriplesSameSubject(Path); `none` if no triple pattern starts here. -/
partial def triplesSameSubject? (paths : Bool) : P (Option (List TriplePath)) := do
  if let some t ← varOrTerm? then
    return some (← propertyListNotEmpty t paths)
  if ← peekSym "[" then
    adv 1
    let n ← freshNode
    let ts ← propertyListNotEmpty n paths
    expect "]"
    -- PropertyListPath (optional)
    if let some v ← verb paths then
      let mut more ← objectList n v paths
      while ← sym ";" do
        match ← verb paths with
        | some v => more := more ++ (← objectList n v paths)
        | none => pure ()
      return some (ts ++ more)
    return some ts
  if ← peekSym "(" then
    let (n, ts) ← graphNode paths
    if let some v ← verb paths then
      let mut more ← objectList n v paths
      while ← sym ";" do
        match ← verb paths with
        | some v => more := more ++ (← objectList n v paths)
        | none => pure ()
      return some (ts ++ more)
    return some ts
  return none

-- ## Property paths

partial def path? : P (Option Path) := do
  let some first ← pathSeq? | return none
  let mut p := first
  while ← sym "|" do
    let some q ← pathSeq? | fail "expected a path"
    p := .alt p q
  return some p

partial def pathSeq? : P (Option Path) := do
  let some first ← pathEltOrInverse? | return none
  let mut p := first
  while ← sym "/" do
    let some q ← pathEltOrInverse? | fail "expected a path"
    p := .seq p q
  return some p

partial def pathEltOrInverse? : P (Option Path) := do
  if ← sym "^" then
    let some p ← pathElt? | fail "expected a path"
    return some (.inv p)
  pathElt?

partial def pathElt? : P (Option Path) := do
  let some p ← pathPrimary? | return none
  let s ← get
  match s.input[s.pos]? with
  | some '*' => adv; return some (.zeroOrMore p)
  | some '+' => adv; return some (.oneOrMore p)
  | some '?' =>
    let next := s.input[s.pos+1]?
    if (next.map (fun c => pnCharsU c || c.isDigit)).getD false then return some p
    adv; return some (.zeroOrOne p)
  | _ => return some p

partial def pathPrimary? : P (Option Path) := do
  if ← kw "a" then return some (.iri rdfType)
  if let some i ← iri? then return some (.iri i)
  if ← sym "!" then
    if ← sym "(" then
      let mut fwd : List String := []
      let mut bwd : List String := []
      if !(← sym ")") then
        repeat
          let (inv, i) ← pathOne
          if inv then bwd := bwd ++ [i] else fwd := fwd ++ [i]
          if !(← sym "|") then break
        expect ")"
      return some (.nps fwd bwd)
    let (inv, i) ← pathOne
    return some (if inv then .nps [] [i] else .nps [i] [])
  if ← peekSym "(" then
    let s ← get
    adv 1
    match ← path? with
    | some p => expect ")"; return some p
    | none => set s; return none
  return none

partial def pathOne : P (Bool × String) := do
  let inv ← sym "^"
  if ← kw "a" then return (inv, rdfType)
  return (inv, ← iri)

-- ## Graph patterns

partial def groupGraphPattern : P Pattern := do
  expect "{"
  if ← peekKw "SELECT" then
    let q ← subSelect
    expect "}"
    return .sub q
  let mut elems : List Elem := []
  -- whether the previous element was a triples block without a closing '.'
  let mut needSep := false
  let mut canDot := false
  repeat
    if ← sym "}" then break
    if ← sym "." then
      unless canDot do fail "unexpected '.'"
      needSep := false
      canDot := false
      continue
    canDot := true
    if let some ts ← triplesSameSubject? true then
      if needSep then fail "expected '.' between triple patterns"
      elems := match elems.getLast? with
        | some (.triples prev) => elems.dropLast ++ [.triples (prev ++ ts)]
        | _ => elems ++ [.triples ts]
      needSep := true
      continue
    needSep := false
    let word := (← peekWord).toUpper
    if word != "FILTER" then closeBgp
    if word == "OPTIONAL" then
      adv 8; elems := elems ++ [.optional (← groupGraphPattern)]
    else if word == "MINUS" then
      adv 5; elems := elems ++ [.minus (← groupGraphPattern)]
    else if word == "GRAPH" then
      adv 5
      let g ← match ← var? with
        | some v => pure (PTerm.var v)
        | none => pure (PTerm.term (.iri (← iri)))
      elems := elems ++ [.graph g (← groupGraphPattern)]
    else if word == "SERVICE" then
      adv 7
      let silent ← kw "SILENT"
      let g ← match ← var? with
        | some v => pure (PTerm.var v)
        | none => pure (PTerm.term (.iri (← iri)))
      elems := elems ++ [.service g silent (← groupGraphPattern)]
    else if word == "FILTER" then
      adv 6; elems := elems ++ [.filter (← constraint)]
    else if word == "BIND" then
      adv 4
      expect "("
      let e ← expression
      expectKw "AS"
      let v ← var
      expect ")"
      elems := elems ++ [.bind e v]
    else if word == "VALUES" then
      adv 6
      let (vs, rows) ← dataBlock
      elems := elems ++ [.values vs rows]
    else if ← peekSym "{" then
      let first ← groupGraphPattern
      if ← peekKw "UNION" then
        let mut ps := [first]
        while ← kw "UNION" do ps := ps ++ [← groupGraphPattern]
        elems := elems ++ [.union ps]
      else elems := elems ++ [.group first]
    else fail "unexpected token in group graph pattern"
  closeBgp
  return .group elems

partial def constraint : P Expr := do
  if ← peekSym "(" then
    expect "("
    let e ← expression
    expect ")"
    return e
  let word := (← peekWord).toUpper
  if builtins.contains word || aggregates.contains word || word == "NOT" || word == "EXISTS" then
    return ← primary
  match ← iri? with
  | some i =>
    let e ← functionTail i
    match e with
    | .fn .. => return e
    | _ => fail "expected a function call"
  | none => fail "expected a constraint"

partial def dataBlockValue : P (Option Term) := do
  if ← kw "UNDEF" then return none
  if let some i ← iri? then return some (.iri i)
  if let some t ← rdfLiteral? then return some t
  if let some t ← numeric? true then return some t
  if let some t ← booleanLit? then return some t
  fail "expected a data value"

partial def dataBlock : P (List String × List (List (Option Term))) := do
  if let some v ← var? then
    expect "{"
    let mut rows := []
    while !(← sym "}") do
      rows := rows ++ [[← dataBlockValue]]
    return ([v], rows)
  expect "("
  let mut vs := []
  while !(← sym ")") do vs := vs ++ [← var]
  expect "{"
  let mut rows := []
  while !(← sym "}") do
    expect "("
    let mut row := []
    while !(← sym ")") do row := row ++ [← dataBlockValue]
    if row.length != vs.length then fail "VALUES row has the wrong number of values"
    rows := rows ++ [row]
  return (vs, rows)

-- ## Queries

partial def selectClause : P Form := do
  expectKw "SELECT"
  let distinct ← kw "DISTINCT"
  let reduced ← if distinct then pure false else kw "REDUCED"
  if ← sym "*" then return .select .star distinct reduced
  let mut items : List (String × Option Expr) := []
  repeat
    if let some v ← var? then items := items ++ [(v, none)]
    else if ← sym "(" then
      let e ← expression
      expectKw "AS"
      let v ← var
      expect ")"
      items := items ++ [(v, some e)]
    else break
  if items.isEmpty then fail "expected projection"
  return .select (.items items) distinct reduced

partial def solutionModifier (q : Query) : P Query := do
  let mut q := q
  if ← kw "GROUP" then
    expectKw "BY"
    let mut keys := []
    repeat
      if let some v ← var? then keys := keys ++ [(Expr.var v, none)]
      else if ← sym "(" then
        let e ← expression
        let alias ← if ← kw "AS" then some <$> var else pure none
        expect ")"
        keys := keys ++ [(e, alias)]
      else
        let word := (← peekWord).toUpper
        if builtins.contains word || aggregates.contains word then keys := keys ++ [(← primary, none)]
        else
          let s ← get
          match ← iri? with
          | some i =>
            match ← functionTail i with
            | e@(.fn ..) => keys := keys ++ [(e, none)]
            | _ => set s; break
          | none => break
    if keys.isEmpty then fail "expected GROUP BY condition"
    q := { q with groupBy := keys }
  if ← kw "HAVING" then
    let mut hs := [← constraint]
    repeat
      if (← peekSym "(") || (builtins.contains (← peekWord).toUpper) || (aggregates.contains (← peekWord).toUpper) then
        hs := hs ++ [← constraint]
      else
        let s ← get
        match ← iri? with
        | some _ => set s; hs := hs ++ [← constraint]
        | none => break
    q := { q with having := hs }
  if ← kw "ORDER" then
    expectKw "BY"
    let mut conds := []
    repeat
      if ← kw "ASC" then
        expect "("
        let e ← expression
        expect ")"
        conds := conds ++ [(true, e)]
      else if ← kw "DESC" then
        expect "("
        let e ← expression
        expect ")"
        conds := conds ++ [(false, e)]
      else if let some v ← var? then conds := conds ++ [(true, Expr.var v)]
      else
        let word := (← peekWord).toUpper
        if (← peekSym "(") || builtins.contains word || aggregates.contains word || word == "NOT" || word == "EXISTS" then
          conds := conds ++ [(true, ← constraint)]
        else
          let s ← get
          match ← iri? with
          | some _ => set s; conds := conds ++ [(true, ← constraint)]
          | none => break
    if conds.isEmpty then fail "expected ORDER BY condition"
    q := { q with orderBy := conds }
  let intLit : P Nat := do
    ws
    let s ← get
    let mut i := s.pos
    while (s.input[i]?.map Char.isDigit).getD false do i := i + 1
    if i == s.pos then fail "expected an integer"
    set { s with pos := i }
    return (String.mk (s.input.extract s.pos i).toList).toNat!
  if ← kw "LIMIT" then
    q := { q with limit := some (← intLit) }
    if ← kw "OFFSET" then q := { q with offset := some (← intLit) }
  else if ← kw "OFFSET" then
    q := { q with offset := some (← intLit) }
    if ← kw "LIMIT" then q := { q with limit := some (← intLit) }
  return q

partial def subSelect : P Query := do
  let form ← selectClause
  let _ ← kw "WHERE"
  let p ← groupGraphPattern
  let q ← solutionModifier { form, where_ := p }
  if ← kw "VALUES" then
    let vb ← dataBlock
    return { q with values := some vb }
  return q

partial def datasetClauses : P (List String × List String) := do
  let mut dflt := []
  let mut named := []
  while ← kw "FROM" do
    if ← kw "NAMED" then named := named ++ [← iri]
    else dflt := dflt ++ [← iri]
  return (dflt, named)

partial def templateTriples : P (List (PTerm × PTerm × PTerm)) := do
  let mut out := []
  repeat
    if ← sym "}" then break
    if ← sym "." then continue
    match ← triplesSameSubject? false with
    | some ts =>
      for t in ts do
        match t.p with
        | .var v => out := out ++ [(t.s, .var v, t.o)]
        | .path (.iri i) => out := out ++ [(t.s, .term (.iri i), t.o)]
        | _ => fail "property paths are not allowed in templates"
    | none => fail "expected a triple in template"
  return out
end

partial def prologue : P Unit := do
  repeat
    if ← kw "BASE" then
      let some i ← iriRef? | fail "expected IRI after BASE"
      modify fun s => { s with base := i }
    else if ← kw "PREFIX" then
      ws
      let s ← get
      let stop ← scanName s.pos pnCharsBase pnChars true
      unless s.input[stop]? == some ':' do fail "expected prefix name"
      let pfx := String.mk (s.input.extract s.pos stop).toList
      set { s with pos := stop + 1 }
      let some i ← iriRef? | fail "expected IRI after PREFIX"
      modify fun s => { s with prefixes := (pfx, i) :: s.prefixes.filter (·.1 != pfx) }
    else break

def queryBody (word : String) : P Query :=
  match word with
    | "SELECT" => do
      let form ← selectClause
      let (fg, fn) ← datasetClauses
      let _ ← kw "WHERE"
      let p ← groupGraphPattern
      solutionModifier { form, fromGraphs := fg, fromNamed := fn, where_ := p }
    | "ASK" => do
      adv 3
      let (fg, fn) ← datasetClauses
      let _ ← kw "WHERE"
      let p ← groupGraphPattern
      solutionModifier { form := .ask, fromGraphs := fg, fromNamed := fn, where_ := p }
    | "CONSTRUCT" => do
      adv 9
      if ← peekSym "{" then
        expect "{"
        modify fun s => { s with template := true }
        let tmpl ← templateTriples
        modify fun s => { s with template := false }
        let (fg, fn) ← datasetClauses
        let _ ← kw "WHERE"
        let p ← groupGraphPattern
        solutionModifier { form := .construct tmpl, fromGraphs := fg, fromNamed := fn, where_ := p }
      else
        let (fg, fn) ← datasetClauses
        expectKw "WHERE"
        expect "{"
        let ts ← templateTriples
        closeBgp
        let tmpl := ts
        let pat := Pattern.group [.triples (tmpl.map fun (s, p, o) =>
          ⟨s, (match p with | .var v => .var v | .term (.iri i) => .path (.iri i) | .term _ => .path (.iri "")), o⟩)]
        solutionModifier { form := .construct tmpl, fromGraphs := fg, fromNamed := fn, where_ := pat }
    | "DESCRIBE" => do
      adv 8
      let mut targets := []
      let star ← sym "*"
      if !star then
        repeat
          if let some v ← var? then targets := targets ++ [PTerm.var v]
          else if let some i ← iri? then targets := targets ++ [PTerm.term (.iri i)]
          else break
      let (fg, fn) ← datasetClauses
      let _ ← kw "WHERE"
      let p ← if ← peekSym "{" then groupGraphPattern else pure (Pattern.group [])
      solutionModifier { form := .describe targets star, fromGraphs := fg, fromNamed := fn, where_ := p }
    | "INSERT" | "DELETE" | "LOAD" | "CLEAR" | "DROP" | "CREATE" | "ADD" | "MOVE" | "COPY" | "WITH" =>
      fail "SPARQL Update is not supported"
    | _ => fail "expected SELECT, ASK, CONSTRUCT or DESCRIBE"

def query : P Query := do
  prologue
  let mut q ← queryBody (← peekWord).toUpper
  if ← kw "VALUES" then
    let vb ← dataBlock
    q := { q with values := some vb }
  ws
  let s ← get
  if s.pos < s.input.size then fail "unexpected trailing input"
  return { q with base := s.base }

def parse (text : String) (base : String := "") : Except String Query := do
  let text ← unescapeCodepoints text
  let (q, _) ← query.run { input := text.toList.toArray, base }
  return q

/-! ## SPARQL 1.1 Update parser -/

private def ptermHasVar : PTerm → Bool
  | .var _ => true
  | .term _ => false

private def ptermHasBnode : PTerm → Bool
  | .term (.bnode _) => true
  | .var v => v.startsWith "_:"
  | _ => false

private def tripleHasVar (t : PTerm × PTerm × PTerm) : Bool :=
  ptermHasVar t.1 || ptermHasVar t.2.1 || ptermHasVar t.2.2

private def tripleHasBnode (t : PTerm × PTerm × PTerm) : Bool :=
  ptermHasBnode t.1 || ptermHasBnode t.2.1 || ptermHasBnode t.2.2

private def checkQuadData (q : QuadPattern) (allowBnodes : Bool) : P Unit := do
  for t in q.dflt do
    if tripleHasVar t then fail "variables are not allowed in DATA block"
    if !allowBnodes && tripleHasBnode t then fail "blank nodes are not allowed in DELETE DATA"
  for (g, ts) in q.named do
    if ptermHasVar g then fail "variables are not allowed in DATA GRAPH name"
    if !allowBnodes && ptermHasBnode g then fail "blank nodes are not allowed in DELETE DATA"
    for t in ts do
      if tripleHasVar t then fail "variables are not allowed in DATA block"
      if !allowBnodes && tripleHasBnode t then fail "blank nodes are not allowed in DELETE DATA"

private def checkNoBnodesQuad (q : QuadPattern) : P Unit := do
  for t in q.dflt do
    if tripleHasBnode t then fail "blank nodes are not allowed in DELETE template"
  for (g, ts) in q.named do
    if ptermHasBnode g then fail "blank nodes are not allowed in DELETE template"
    for t in ts do
      if tripleHasBnode t then fail "blank nodes are not allowed in DELETE template"

private partial def parseQuads (isData : Bool) (allowBnodes : Bool) : P QuadPattern := do
  expect "{"
  let prevTmpl := (← get).template
  modify fun s => { s with template := true }
  let mut dflt : List (PTerm × PTerm × PTerm) := []
  let mut named : List (PTerm × List (PTerm × PTerm × PTerm)) := []
  repeat
    if ← sym "}" then break
    if ← sym "." then continue
    if ← kw "GRAPH" then
      let g ← match ← var? with
        | some v =>
          if isData then fail "variables are not allowed in DATA GRAPH name"
          pure (PTerm.var v)
        | none =>
          match ← iri? with
          | some i => pure (PTerm.term (.iri i))
          | none => fail "expected IRI or variable after GRAPH"
      expect "{"
      let ts ← templateTriples
      named := named ++ [(g, ts)]
    else
      match ← triplesSameSubject? false with
      | some ts =>
        for t in ts do
          match t.p with
          | .var v => dflt := dflt ++ [(t.s, .var v, t.o)]
          | .path (.iri i) => dflt := dflt ++ [(t.s, .term (.iri i), t.o)]
          | _ => fail "property paths are not allowed in quad templates"
      | none => fail "expected a triple or GRAPH block in quads"
  modify fun s => { s with template := prevTmpl }
  let q : QuadPattern := { dflt, named }
  if isData then checkQuadData q allowBnodes
  else if !allowBnodes then checkNoBnodesQuad q
  return q

private def parseGraphRef : P GraphRef := do
  expectKw "GRAPH"
  let some i ← iri? | fail "expected IRI after GRAPH"
  return .graph i

private def parseGraphRefAll : P GraphRef := do
  if ← kw "DEFAULT" then return .default
  if ← kw "NAMED" then return .named
  if ← kw "ALL" then return .all
  parseGraphRef

private def parseGraphOrDefault : P GraphRef := do
  if ← kw "DEFAULT" then return .default
  let _ ← kw "GRAPH"
  let some i ← iri? | fail "expected IRI for graph"
  return .graph i

private def parseUpdate1 : P UpdateOp := do
  if ← kw "LOAD" then
    let silent ← kw "SILENT"
    let some src ← iri? | fail "expected IRI after LOAD"
    let into ← if ← kw "INTO" then
      expectKw "GRAPH"
      let some i ← iri? | fail "expected IRI after INTO GRAPH"
      pure (some i)
    else pure none
    return .load silent src into
  if ← kw "CLEAR" then
    let silent ← kw "SILENT"
    return .clear silent (← parseGraphRefAll)
  if ← kw "DROP" then
    let silent ← kw "SILENT"
    return .drop silent (← parseGraphRefAll)
  if ← kw "CREATE" then
    let silent ← kw "SILENT"
    expectKw "GRAPH"
    let some i ← iri? | fail "expected IRI after CREATE GRAPH"
    return .create silent i
  if ← kw "ADD" then
    let silent ← kw "SILENT"
    let src ← parseGraphOrDefault
    expectKw "TO"
    let dst ← parseGraphOrDefault
    return .add silent src dst
  if ← kw "MOVE" then
    let silent ← kw "SILENT"
    let src ← parseGraphOrDefault
    expectKw "TO"
    let dst ← parseGraphOrDefault
    return .move silent src dst
  if ← kw "COPY" then
    let silent ← kw "SILENT"
    let src ← parseGraphOrDefault
    expectKw "TO"
    let dst ← parseGraphOrDefault
    return .copy silent src dst
  -- Modify / INSERT DATA / DELETE DATA / DELETE WHERE
  let withGraph ← if ← kw "WITH" then
    let some i ← iri? | fail "expected IRI after WITH"
    pure (some i)
  else pure none
  if withGraph.isNone then
    if ← kw "INSERT" then
      if ← kw "DATA" then
        return .insertData (← parseQuads true true)
      else
        let ins ← parseQuads false true
        let mut usingD : List String := []
        let mut usingN : List String := []
        while ← kw "USING" do
          if ← kw "NAMED" then
            let some i ← iri? | fail "expected IRI after USING NAMED"
            usingN := usingN ++ [i]
          else
            let some i ← iri? | fail "expected IRI after USING"
            usingD := usingD ++ [i]
        expectKw "WHERE"
        let p ← groupGraphPattern
        return .modify none none (some ins) usingD usingN p
    if ← kw "DELETE" then
      if ← kw "DATA" then
        return .deleteData (← parseQuads true false)
      if ← kw "WHERE" then
        return .deleteWhere (← parseQuads false false)
      let del ← parseQuads false false
      let ins ← if ← kw "INSERT" then pure (some (← parseQuads false true)) else pure none
      let mut usingD : List String := []
      let mut usingN : List String := []
      while ← kw "USING" do
        if ← kw "NAMED" then
          let some i ← iri? | fail "expected IRI after USING NAMED"
          usingN := usingN ++ [i]
        else
          let some i ← iri? | fail "expected IRI after USING"
          usingD := usingD ++ [i]
      expectKw "WHERE"
      let p ← groupGraphPattern
      return .modify none (some del) ins usingD usingN p
    fail "expected SPARQL Update operation"
  else
    -- WITH <iri> must be followed by DELETE or INSERT (not DATA / DELETE WHERE)
    let del ← if ← kw "DELETE" then
      if ← peekKw "DATA" then fail "WITH cannot be used with DELETE DATA"
      if ← peekKw "WHERE" then fail "WITH cannot be used with DELETE WHERE"
      pure (some (← parseQuads false false))
    else pure none
    let ins ← if ← kw "INSERT" then
      if ← peekKw "DATA" then fail "WITH cannot be used with INSERT DATA"
      pure (some (← parseQuads false true))
    else pure none
    if del.isNone && ins.isNone then
      fail "expected DELETE or INSERT after WITH"
    let mut usingD : List String := []
    let mut usingN : List String := []
    while ← kw "USING" do
      if ← kw "NAMED" then
        let some i ← iri? | fail "expected IRI after USING NAMED"
        usingN := usingN ++ [i]
      else
        let some i ← iri? | fail "expected IRI after USING"
        usingD := usingD ++ [i]
    expectKw "WHERE"
    let p ← groupGraphPattern
    return .modify withGraph del ins usingD usingN p

private def collectBnodeLabels (q : QuadPattern) : List String :=
  let ofPT : PTerm → List String
    | .term (.bnode l) => [l]
    | _ => []
  let ofT (t : PTerm × PTerm × PTerm) := ofPT t.1 ++ ofPT t.2.1 ++ ofPT t.2.2
  (q.dflt.flatMap ofT ++ q.named.flatMap fun (g, ts) => ofPT g ++ ts.flatMap ofT).eraseDups

private partial def updateSeq (usedBnodes : List String := []) : P (List UpdateOp) := do
  prologue
  ws
  let s ← get
  if s.pos ≥ s.input.size then return []
  let op ← parseUpdate1
  let usedBnodes' ← match op with
    | .insertData quads =>
      let bns := collectBnodeLabels quads
      for b in bns do
        if usedBnodes.contains b then
          fail s!"blank node label '_:{b}' cannot be reused across INSERT DATA operations"
      pure (usedBnodes ++ bns)
    | _ => pure usedBnodes
  if ← sym ";" then
    let rest ← updateSeq usedBnodes'
    return op :: rest
  return [op]

def parseUpdate (text : String) (base : String := "") : Except String UpdateRequest := do
  let text ← unescapeCodepoints text
  let (ops, st) ← (do
    let ops ← updateSeq
    ws
    let s ← get
    if s.pos < s.input.size then fail "unexpected trailing input"
    return ops).run { input := text.toList.toArray, base }
  return { base := st.base, ops }

end CypherLean.Sparql.Parser
