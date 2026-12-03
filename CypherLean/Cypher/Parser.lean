import CypherLean.Cypher.Wire
import CypherLean.SExpr

namespace CypherLean.Cypher

open Lean

private inductive TokenKind where
  | word | quotedName | string | integer | real | symbol | eof
  deriving BEq, Inhabited

private structure Token where
  kind : TokenKind
  text : String
  start : Nat
  stop : Nat
  deriving Inhabited

private def identStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c.toNat > 127

private def identContinue (c : Char) : Bool := identStart c || c.isDigit

private def hex (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

private def codedSyntax (code message : String) : String :=
  code ++ "\n" ++ message

private def unicodeCode (cs : Array Char) (start count : Nat) : Except String Nat := do
  let mut code := 0
  for j in [start:start+count] do
    let some h := cs[j]?.bind hex | throw (codedSyntax "InvalidUnicodeLiteral" s!"invalid Unicode escape at character {start}")
    code := 16*code + h
  pure code

private partial def quoted (cs : Array Char) (q : Char) (i : Nat)
    (acc : String := "") : Except String (String × Nat) := do
  let some c := cs[i]? | throw s!"unterminated quoted token at character {i}"
  if c == q then
    if q == '`' && cs[i+1]? == some q then quoted cs q (i+2) (acc.push q)
    else pure (acc, i+1)
  else if c == '\\' && q != '`' then
    let some esc := cs[i+1]? | throw "unterminated escape"
    if esc == 'u' || esc == 'U' then
      let count := if esc == 'u' then 4 else 8
      let n ← unicodeCode cs (i+2) count
      let stop := i+2+count
      if n ≥ 0xd800 && n ≤ 0xdbff && esc == 'u' &&
          cs[stop]? == some '\\' && cs[stop+1]? == some 'u' then
        let low ← unicodeCode cs (stop+2) 4
        unless low ≥ 0xdc00 && low ≤ 0xdfff do throw (codedSyntax "InvalidUnicodeLiteral" "invalid Unicode surrogate pair")
        let scalar := 0x10000 + (n - 0xd800) * 1024 + low - 0xdc00
        return ← quoted cs q (stop+6) (acc.push (Char.ofNat scalar))
      if n > 0x10ffff || (n ≥ 0xd800 && n ≤ 0xdfff) then throw (codedSyntax "InvalidUnicodeLiteral" "invalid Unicode scalar")
      quoted cs q stop (acc.push (Char.ofNat n))
    else
      let decoded ← match esc with
        | 'n' => pure '\n' | 'r' => pure '\r' | 't' => pure '\t'
        | 'b' => pure (Char.ofNat 8) | 'f' => pure (Char.ofNat 12)
        | '\\' | '\'' | '"' => pure esc
        | _ => throw s!"invalid escape at character {i}"
      quoted cs q (i+2) (acc.push decoded)
  else quoted cs q (i+1) (acc.push c)

private partial def scan (cs : Array Char) (i : Nat) (p : Char → Bool) : Nat :=
  match cs[i]? with
  | some c => if p c then scan cs (i+1) p else i
  | none => i

private partial def blockEnd (cs : Array Char) (i : Nat) : Except String Nat :=
  if i ≥ cs.size then .error "unterminated block comment"
  else if cs[i]! == '*' && cs[i+1]? == some '/' then .ok (i+2)
  else blockEnd cs (i+1)

private def chars (cs : Array Char) (i j : Nat) : String :=
  String.mk (cs.extract i j).toList

private partial def lex (cs : Array Char) (i : Nat := 0)
    (acc : Array Token := #[]) : Except String (Array Token) := do
  let some c := cs[i]? | pure (acc.push ⟨.eof, "", i, i⟩)
  let next := cs[i+1]?.getD ' '
  if c.isWhitespace then lex cs (i+1) acc
  else if c == '/' && next == '/' then lex cs (scan cs (i+2) (· != '\n')) acc
  else if c == '/' && next == '*' then lex cs (← blockEnd cs (i+2)) acc
  else if c == '\'' || c == '"' || c == '`' then
    let (s, j) ← quoted cs c (i+1)
    lex cs j (acc.push ⟨if c == '`' then .quotedName else .string, s, i, j⟩)
  else if c == '0' && (next == 'x' || next == 'X' || next == 'o' || next == 'O') then
    let j := scan cs (i+2) (fun c => (hex c).isSome)
    lex cs j (acc.push ⟨.integer, chars cs i j, i, j⟩)
  else if c.isDigit || (c == '.' && next.isDigit) then
    let mut j := scan cs i Char.isDigit
    let mut kind := TokenKind.integer
    if cs[j]? == some '.' && (cs[j+1]?.any Char.isDigit || cs[j+1]?.any (fun c => c == 'e' || c == 'E')) then
      j := scan cs (j+1) Char.isDigit
      kind := .real
    if cs[j]?.any (fun c => c == 'e' || c == 'E') then
      let k := j+1
      let k := if cs[k]?.any (fun c => c == '+' || c == '-') then k+1 else k
      let stop := scan cs k Char.isDigit
      if stop > k then
        j := stop
        kind := .real
    lex cs j (acc.push ⟨kind, chars cs i j, i, j⟩)
  else if c == '—' then
    throw (codedSyntax "InvalidUnicodeCharacter" s!"invalid Unicode character at character {i + 1}")
  else if identStart c then
    let j := scan cs (i+1) identContinue
    lex cs j (acc.push ⟨.word, chars cs i j, i, j⟩)
  else
    let pair := String.mk [c, next]
    let j := if ["..", "<=", ">=", "<>", "!=", "=~"].contains pair then i+2 else i+1
    lex cs j (acc.push ⟨.symbol, chars cs i j, i, j⟩)

private structure Input where
  chars : Array Char
  tokens : Array Token

private abbrev P := ReaderT Input (StateT Nat (Except String))

private def peek (ahead : Nat := 0) : P Token := do
  let tokens := (← read).tokens
  pure (tokens[(← get)+ahead]?.getD (tokens.back!))

private def atToken (t : Token) (s : String) : Bool :=
  (t.kind == .word && t.text.toUpper == s) || (t.kind == .symbol && t.text == s)

private def sees (s : String) (ahead : Nat := 0) : P Bool := do
  return atToken (← peek ahead) s

private def fail (msg : String) (code : String := "UnexpectedSyntax") : P α := do
  let t ← peek
  throw (codedSyntax code s!"{msg} at character {t.start + 1} (found {if t.kind == .eof then "end of input" else t.text})")

private def advance : P Unit := modify (· + 1)

private def accept (s : String) : P Bool := do
  if ← sees s then
    advance
    pure true
  else pure false

private def expect (s : String) : P Unit := do
  unless ← accept s do fail s!"expected {s}"

private def isName (t : Token) : Bool := t.kind == .word || t.kind == .quotedName

private def name : P String := do
  let t ← peek
  unless isName t do fail "expected a name"
  advance
  pure t.text

private def optionalName : P WireValue := do
  if isName (← peek) then return toWire (← name)
  pure .null

private def separated (p : P α) : P (List α) := do
  let mut xs := [← p]
  while ← accept "," do xs := (← p) :: xs
  pure xs.reverse

private def enclosed (ending : String) (p : P α) : P (List α) := do
  if ← accept ending then return []
  let xs ← separated p
  expect ending
  pure xs

private def attempt (p : P α) : P (Option α) := fun input i =>
  match p input i with
  | .ok (x, j) => .ok (some x, j)
  | .error _ => .ok (none, i)

private def obj := WireValue.mkObj
private def tag (k : String) (fields : List (String × WireValue) := []) := obj (("k", toWire k) :: fields)
private def arr (xs : List WireValue) := WireValue.arr xs.toArray
private def pair (a b : WireValue) := WireValue.arr #[a, b]
private def lit (k : String) (v : WireValue := .null) := tag "lit" [("v", tag k [("v", v)])]

private def integer (s : String) : Option Nat := do
  let cs := s.toList
  let (base, digits) := match cs with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (16, rest)
    | '0' :: 'o' :: rest | '0' :: 'O' :: rest => (8, rest)
    | '0' :: (rest@(_ :: _)) => (8, rest)
    | _ => (10, cs)
  guard (!digits.isEmpty)
  digits.foldlM (fun n c => do
    let d ← hex c
    guard (d < base)
    pure (n * base + d)) 0

private def number (t : Token) : P WireValue := do
  if t.kind == .integer then
    let some n := integer t.text | fail "invalid integer" "InvalidNumberLiteral"
    return lit "int" (toWire (toString n))
  let some n := SExpr.number t.text | fail "invalid decimal" "InvalidNumberLiteral"
  let f := n.toFloat
  pure (tag "lit" [("v", tag "float" [("bits", toWire (toString f.toBits.toNat))])])

private def paramName : P String := do
  let t ← peek
  if t.kind == .integer then
    advance
    pure t.text
  else name

private def infixInfo (t : Token) : Option (Nat × String × String) := do
  guard (t.kind == .symbol || t.kind == .word)
  match t.text.toUpper with
  | "OR" => some (1, "or", "") | "XOR" => some (2, "xor", "") | "AND" => some (3, "and", "")
  | "=" => some (5, "cmp", "eq") | "<>" | "!=" => some (5, "cmp", "ne")
  | "<" => some (5, "cmp", "lt") | "<=" => some (5, "cmp", "le")
  | ">" => some (5, "cmp", "gt") | ">=" => some (5, "cmp", "ge")
  | "+" => some (7, "arith", "add") | "-" => some (7, "arith", "sub")
  | "*" => some (8, "arith", "mul") | "/" => some (8, "arith", "div") | "%" => some (8, "arith", "mod")
  | "^" => some (9, "arith", "pow")
  | "IN" => some (6, "in", "") | "IS" => some (10, "is", "")
  | "STARTS" => some (10, "str", "startsWith") | "ENDS" => some (10, "str", "endsWith")
  | "CONTAINS" => some (10, "str", "contains") | "=~" => some (10, "str", "regex")
  | _ => none

mutual
private partial def expr (level : Nat := 1) : P WireValue := do
  let initial ← unary
  infixes level initial

private partial def infixes (level : Nat) (initial : WireValue) : P WireValue := do
  let mut a := initial
  repeat
    let some (precedence, kind, op) := infixInfo (← peek) | break
    if precedence < level then break
    advance
    if kind == "is" then
      let neg ← accept "NOT"
      expect "NULL"
      a := tag (if neg then "isNotNull" else "isNull") [("e", a)]
    else if kind == "cmp" then
      let mut rest := [pair (toWire op) (← expr (precedence+1))]
      repeat
        let some (_, "cmp", next) := infixInfo (← peek) | break
        advance
        rest := pair (toWire next) (← expr (precedence+1)) :: rest
      a := tag kind [("first", a), ("rest", arr rest.reverse)]
    else
      if op == "startsWith" || op == "endsWith" then expect "WITH"
      let b ← expr (precedence+1)
      a := tag kind ([("a", a), ("b", b)] ++ if op.isEmpty then [] else [("op", toWire op)])
  pure a

private partial def unary : P WireValue := do
  if ← accept "NOT" then return tag "not" [("e", ← expr 4)]
  if ← accept "+" then return tag "pos" [("e", ← expr 11)]
  if ← accept "-" then
    let e ← expr 11
    if let .ok "lit" := Wire.str e "k" then
      if let .ok v := Wire.field e "v" then
        if let .ok "int" := Wire.str v "k" then
          if let .ok n := Wire.str v "v" then
            unless n.startsWith "-" do return lit "int" (toWire ("-" ++ n))
    return tag "neg" [("e", e)]
  let mut e ← atom
  repeat
    if ← accept "." then
      e := tag "prop" [("target", e), ("key", toWire (← name))]
    else if ← accept ":" then
      let mut labels := [← name]
      while ← accept ":" do labels := (← name) :: labels
      e := tag "labels" [("target", e), ("labels", toWire labels.reverse)]
    else if ← accept "[" then
      let lo ← if ← sees ".." then pure .null else expr
      if ← accept ".." then
        let hi ← if ← sees "]" then pure .null else expr
        e := tag "slice" [("target", e), ("lo", lo), ("hi", hi)]
      else e := tag "index" [("target", e), ("idx", lo)]
      expect "]"
    else break
  pure e

private partial def atom : P WireValue := do
  let t ← peek
  if t.kind == .integer || t.kind == .real then
    let next ← peek 1
    if next.kind == .word && t.stop == next.start then
      fail "identifier adjacent to a numeric literal" "InvalidNumberLiteral"
    let value ← number t
    advance
    return value
  if t.kind == .string then
    advance
    return lit "string" (toWire t.text)
  if ← accept "NULL" then return tag "lit" [("v", tag "null")]
  if ← accept "TRUE" then return lit "bool" (toWire true)
  if ← accept "FALSE" then return lit "bool" (toWire false)
  if ← accept "$" then return tag "param" [("name", toWire (← paramName))]
  if ← sees "{" then return ← mapExpr
  if ← accept "[" then return ← listExpr
  if ← sees "(" then
    if let some p ← attempt (patternElem true) then
      return tag "patternPred" [("pattern", p)]
    expect "("
    let e ← expr
    expect ")"
    return e
  if ← accept "CASE" then return ← caseExpr
  if (← sees "EXISTS") && (← sees "{" 1) then
    advance
    expect "{"
    let body ← if (← sees "(") || (← sees "=" 1) then do
      let pattern ← separated patternPart
      let pred ← predicate
      pure (obj [("pattern", arr pattern), ("pred", pred)])
    else do pure (obj [("query", ← query)])
    expect "}"
    return tag "exists" [("body", body)]
  let n ← name
  let qualified ← attempt do
    let mut parts := [n]
    while ← accept "." do parts := (← name) :: parts
    expect "("
    pure (String.intercalate "." parts.reverse)
  match qualified with
  | none => pure (tag "var" [("name", toWire n)])
  | some fn => functionExpr fn

private partial def functionExpr (fn : String) : P WireValue := do
  let lower := fn.toLower
  if lower == "count" && (← accept "*") then
    expect ")"
    return tag "countStar"
  if ["all", "any", "none", "single"].contains lower && (← sees "IN" 1) then
    let v ← name
    expect "IN"
    let coll ← expr
    expect "WHERE"
    let pred ← expr
    expect ")"
    return tag "quant" [("q", toWire lower), ("v", toWire v), ("coll", coll), ("pred", pred)]
  if lower == "reduce" && (← sees "=" 1) then
    let acc ← name
    expect "="
    let init ← expr
    expect ","
    let v ← name
    expect "IN"
    let coll ← expr
    expect "|"
    let step ← expr
    expect ")"
    return tag "reduce" [("acc", toWire acc), ("init", init), ("v", toWire v), ("coll", coll), ("step", step)]
  let distinct ← accept "DISTINCT"
  let args ← enclosed ")" (expr 1)
  pure (tag "fn" [("name", toWire fn), ("distinct", toWire distinct), ("args", arr args)])

private partial def mapExpr : P WireValue := do
  expect "{"
  let entries ← enclosed "}" do
    let k ← name
    expect ":"
    pure (pair (toWire k) (← expr))
  pure (tag "map" [("entries", arr entries)])

private partial def listExpr : P WireValue := do
  let t ← peek
  if isName t && (← sees "IN" 1) then
    let v ← name
    expect "IN"
    let coll ← expr
    let pred ← predicate
    let proj ← if ← accept "|" then expr else pure (tag "var" [("name", toWire v)])
    expect "]"
    return tag "listComp" [("v", toWire v), ("coll", coll), ("pred", pred), ("proj", proj)]
  if (← sees "(") || (← sees "=" 1) then
    if let some (v, pattern, pred) ← attempt (do
      let v ← pathName
      let pattern ← patternElem true
      let pred ← predicate
      expect "|"
      pure (v, pattern, pred)) then
      let proj ← expr
      expect "]"
      return tag "patternComp" [("pathVar", v), ("pattern", pattern), ("pred", pred), ("proj", proj)]
  pure (tag "list" [("items", arr (← enclosed "]" (expr 1)))])

private partial def caseExpr : P WireValue := do
  let scrutinee ← if ← sees "WHEN" then pure none else some <$> expr
  expect "WHEN"
  let mut arms := []
  repeat
    let cond ← expr
    expect "THEN"
    arms := pair cond (← expr) :: arms
    unless ← accept "WHEN" do break
  let fallback ← if ← accept "ELSE" then expr else pure .null
  expect "END"
  let fields := [("arms", arr arms.reverse), ("else", fallback)]
  pure (match scrutinee with
    | none => tag "caseGeneric" fields
    | some e => tag "caseSimple" (("scrutinee", e) :: fields))

private partial def predicate : P WireValue := do
  if ← accept "WHERE" then expr else pure .null

private partial def properties : P WireValue := do
  if ← sees "{" then mapExpr
  else if ← accept "$" then pure (tag "param" [("name", toWire (← paramName))])
  else pure .null

private partial def node : P WireValue := do
  expect "("
  let v ← optionalName
  let mut labels := []
  while ← accept ":" do labels := (← name) :: labels
  let props ← properties
  expect ")"
  pure (obj [("var", v), ("labels", toWire labels.reverse), ("props", props)])

private partial def relationship : P WireValue := do
  let left ← accept "<"
  expect "-"
  let mut v := WireValue.null
  let mut types := []
  let mut range := WireValue.null
  let mut props := WireValue.null
  if ← accept "[" then
    v ← optionalName
    if ← accept ":" then
      types := [← name]
      while ← accept "|" do
        let _ ← accept ":"
        types := (← name) :: types
    if ← accept "*" then
      let bound : P (Option Nat) := do
        let t ← peek
        if t.kind != .integer then return none
        let some n := integer t.text | fail "invalid relationship bound"
        advance
        pure (some n)
      let lo ← bound
      let hi ← if ← accept ".." then bound else pure lo
      range := obj [("min", toWire (lo.getD 1)), ("max", toWire hi)]
    props ← properties
    expect "]"
  expect "-"
  let right ← accept ">"
  let dir := if left == right then "both" else if left then "left" else "right"
  pure (obj [("var", v), ("types", toWire types.reverse), ("range", range),
    ("dir", toWire dir), ("props", props)])

private partial def patternElem (requiresHop : Bool := false) : P WireValue := do
  if (← sees "(") && (← sees "(" 1) then
    expect "("
    let e ← patternElem requiresHop
    expect ")"
    return e
  let start ← node
  let mut chain := []
  while (← sees "-") || ((← sees "<") && (← sees "-" 1)) do
    let step : P WireValue := do
      let r ← relationship
      pure (pair r (← node))
    let bracketed ← if ← sees "<" then sees "[" 2 else sees "[" 1
    if bracketed then
      match ← attempt step with
      | some edge => chain := edge :: chain
      | none => fail "invalid bracketed relationship pattern" "InvalidRelationshipPattern"
    else if let some edge ← attempt step then chain := edge :: chain
    else break
  if requiresHop && chain.isEmpty then fail "expected a relationship pattern"
  pure (obj [("start", start), ("chain", arr chain.reverse)])

private partial def pathName : P WireValue := do
  if (← sees "=" 1) then
    let v ← name
    expect "="
    pure (toWire v)
  else pure .null

private partial def patternPart : P WireValue := do
  let v ← pathName
  pure (obj [("pathVar", v), ("elem", ← patternElem false)])

private partial def projection : P WireValue := do
  let distinct ← accept "DISTINCT"
  let star ← accept "*"
  let item : P WireValue := do
    let t ← peek
    let e ← expr
    let i ← get
    let input ← read
    let source := chars input.chars t.start input.tokens[i-1]!.stop
    let explicit ← accept "AS"
    let column ← if explicit then name else pure source
    pure (obj [("e", e), ("name", toWire column), ("explicit", toWire explicit)])
  let items ← if !star || (← accept ",") then separated item else pure []
  let order ← if ← accept "ORDER" then do
    expect "BY"
    separated do
      let e ← expr
      let desc ← accept "DESC"
      let desc ← if desc then pure true else accept "DESCENDING"
      unless desc do
        unless ← accept "ASC" do
          let _ ← accept "ASCENDING"
      pure (pair e (toWire (if desc then "desc" else "asc")))
    else pure []
  let skip ← if ← accept "SKIP" then expr else pure .null
  let limit ← if ← accept "LIMIT" then expr else pure .null
  pure (obj [("distinct", toWire distinct), ("star", toWire star), ("items", arr items),
    ("order", arr order), ("skip", skip), ("limit", limit)])

private partial def updateBinding : P String := do
  if ← accept "(" then
    let binding ← updateBinding
    expect ")"
    return binding
  name

private partial def setItem : P WireValue := do
  let v := ("var", toWire (← updateBinding))
  if ← accept "." then
    let key ← name
    expect "="
    return tag "setProperty" [v, ("key", toWire key), ("value", ← expr)]
  if ← accept ":" then
    let mut labels := [← name]
    while ← accept ":" do labels := (← name) :: labels
    return tag "setLabels" [v, ("labels", toWire labels.reverse)]
  let replace := !(← accept "+")
  expect "="
  return tag "setProperties" [v, ("replace", toWire replace), ("value", ← expr)]

private partial def removeItem : P WireValue := do
  let v := ("var", toWire (← updateBinding))
  if ← accept "." then return tag "removeProperty" [v, ("key", toWire (← name))]
  expect ":"
  let mut labels := [← name]
  while ← accept ":" do labels := (← name) :: labels
  return tag "removeLabels" [v, ("labels", toWire labels.reverse)]

private partial def clause : P WireValue := do
  let optional ← accept "OPTIONAL"
  if optional || (← sees "MATCH") then
    expect "MATCH"
    let pattern ← separated patternPart
    return tag "match" [("optional", toWire optional), ("pattern", arr pattern), ("pred", ← predicate)]
  if ← accept "UNWIND" then
    let e ← expr
    expect "AS"
    return tag "unwind" [("e", e), ("v", toWire (← name))]
  if ← accept "WITH" then
    let proj ← projection
    return tag "with" [("proj", proj), ("pred", ← predicate)]
  if ← accept "RETURN" then return tag "return" [("proj", ← projection)]
  if ← accept "MERGE" then
    let pattern ← patternPart
    let mut onCreate := []
    let mut onMatch := []
    while ← accept "ON" do
      let create ← accept "CREATE"
      unless create do expect "MATCH"
      expect "SET"
      let items ← separated setItem
      if create then onCreate := onCreate ++ items else onMatch := onMatch ++ items
    return tag "merge" [("pattern", pattern), ("onCreate", arr onCreate), ("onMatch", arr onMatch)]
  if ← accept "SET" then return tag "set" [("items", arr (← separated setItem))]
  if ← accept "REMOVE" then return tag "remove" [("items", arr (← separated removeItem))]
  if ← accept "CREATE" then return tag "create" [("pattern", arr (← separated patternPart))]
  let detach ← accept "DETACH"
  if detach || (← sees "DELETE") then
    expect "DELETE"
    let items := [("exprs", arr (← separated (expr 1)))]
    return tag "delete" (if detach then items ++ [("detach", toWire true)] else items)
  if ← accept "CALL" then
    let mut names := [← name]
    while ← accept "." do names := (← name) :: names
    let args ← if ← accept "(" then arr <$> enclosed ")" (expr 1) else pure .null
    let mut starYield := false
    let yields ← if ← accept "YIELD" then
      if ← accept "*" then
        starYield := true
        pure .null
      else arr <$> separated (do
        let field ← name
        let alias ← if ← accept "AS" then name else pure field
        pure (pair (toWire field) (toWire alias)))
      else pure .null
    let pred ← predicate
    let ending := (← peek).kind == .eof || (← sees ";") || (← sees "}")
    unless ending || (args != .null && !starYield) do
      fail "implicit procedure arguments and YIELD * require a standalone CALL"
        (if args == .null then "InvalidArgumentPassingMode" else "UnexpectedSyntax")
    return tag "call" [("proc", toWire (String.intercalate "." names.reverse)), ("args", args),
      ("yields", yields), ("pred", pred)]
  fail "expected a supported Cypher clause"

private partial def clauses : P WireValue := do
  let mut cs := [← clause]
  while (← peek).kind != .eof && !(← sees "UNION") && !(← sees "}") && !(← sees ";") do
    cs := (← clause) :: cs
  pure (arr cs.reverse)

private partial def query : P WireValue := do
  let first ← clauses
  let mut rest := []
  while ← accept "UNION" do
    let all ← accept "ALL"
    rest := pair (toWire all) (← clauses) :: rest
  pure (obj [("first", first), ("rest", arr rest.reverse)])
end

/-- Parse query text to the stable AST wire format used by the CLI and spec harness. -/
private def parseSource (source : String) : Except String WireValue := do
  let cs := source.toList.toArray
  let tokens ← lex cs
  let parse : P WireValue := do
    let ast ← query
    let _ ← accept ";"
    unless (← peek).kind == .eof do fail "expected end of query"
    pure ast
  return (← parse ⟨cs, tokens⟩ 0).1

structure SyntaxFailure where
  code : String
  message : String

def parseWireDiagnostic (source : String) : Except SyntaxFailure WireValue :=
  (parseSource source).mapError fun error =>
    match error.splitOn "\n" with
    | code :: first :: rest => ⟨code, String.intercalate "\n" (first :: rest)⟩
    | _ => ⟨"UnexpectedSyntax", error⟩

def parseWire (source : String) : Except String WireValue :=
  (parseWireDiagnostic source).mapError (·.message)

def parse (source : String) : Except String Query :=
  parseWire source >>= Wire.query

end CypherLean.Cypher
