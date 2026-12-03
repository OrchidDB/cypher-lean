import CypherLean.Gremlin.Syntax

/-!
# Parser for the canonical gremlin-language text

Covers the subset of `Gremlin.g4` the TinkerPop feature files use: traversal
sources (`g.withX(..).V(..)`), step chains, anonymous traversals (`__.out()` and
bare `out()`), string/number/boolean/null literals with Java numeric suffixes,
`[..]` lists and `[k: v]` maps, `{..}` sets, enum constants, `P`/`TextP`
predicates, `datetime(..)`, and `new XStrategy(key: value, ..)`.
-/

namespace CypherLean.Gremlin.Parser

open CypherLean.Gremlin

inductive Tok where
  | ident (s : String)
  | str (s : String)
  | num (text : String)
  | punct (c : Char)
  deriving BEq, Repr, Inhabited

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'
private def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

private def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

partial def tokenize (s : String) : Except String (Array Tok) := do
  let cs := s.toList.toArray
  let mut i := 0
  let mut out : Array Tok := #[]
  while i < cs.size do
    let c := cs[i]!
    if c.isWhitespace || c == ';' then
      i := i + 1
    else if c == '/' && cs[i+1]? == some '/' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if isIdStart c then
      let st := i
      while i < cs.size && isIdChar cs[i]! do i := i + 1
      out := out.push (.ident (String.mk (cs.extract st i).toList))
    else if c.isDigit || (c == '.' && (cs[i+1]?.map Char.isDigit).getD false) then
      let st := i
      while i < cs.size && (cs[i]!.isDigit || cs[i]! == '_') do i := i + 1
      if i < cs.size && cs[i]! == '.' && (cs[i+1]?.map Char.isDigit).getD false then
        i := i + 1
        while i < cs.size && cs[i]!.isDigit do i := i + 1
      if i < cs.size && (cs[i]! == 'e' || cs[i]! == 'E') &&
          ((cs[i+1]?.map Char.isDigit).getD false ||
           ((cs[i+1]? == some '-' || cs[i+1]? == some '+') && (cs[i+2]?.map Char.isDigit).getD false)) then
        i := i + 2
        while i < cs.size && cs[i]!.isDigit do i := i + 1
      if i < cs.size && "bBsSiIlLnNmMfFdD".contains cs[i]! &&
          !(cs[i+1]?.map isIdChar).getD false then
        i := i + 1
      out := out.push (.num (String.mk ((cs.extract st i).toList.filter (· != '_'))))
    else if c == '"' || c == '\'' then
      let q := c
      i := i + 1
      let mut acc := ""
      let mut closed := false
      while i < cs.size do
        let d := cs[i]!
        if d == q then
          closed := true
          i := i + 1
          break
        if d == '\\' then
          let e := cs[i+1]?.getD ' '
          i := i + 2
          match e with
          | 'n' => acc := acc.push '\n'
          | 't' => acc := acc.push '\t'
          | 'r' => acc := acc.push '\r'
          | 'b' => acc := acc.push (Char.ofNat 8)
          | 'f' => acc := acc.push (Char.ofNat 12)
          | 'u' =>
            let mut n := 0
            for k in [0:4] do
              match (cs[i+k]?).bind hexVal with
              | some h => n := n * 16 + h
              | none => throw "invalid unicode escape"
            i := i + 4
            acc := acc.push (Char.ofNat n)
          | e => acc := acc.push e
        else
          acc := acc.push d
          i := i + 1
      unless closed do throw "unterminated string literal"
      out := out.push (.str acc)
    else if "()[]{},.:-+".contains c then
      out := out.push (.punct c)
      i := i + 1
    else
      throw s!"unexpected character '{c}'"
  return out

abbrev P := StateT Nat (ReaderT (Array Tok) (Except String))

private def peek (k : Nat := 0) : P (Option Tok) := do
  return (← read)[(← get) + k]?

private def advance : P Unit := modify (· + 1)

private def fail (msg : String) : P α := do
  let t ← peek
  throw s!"{msg} at token {(← get)} ({repr t})"

private def isPunct (c : Char) : P Bool := do
  return (← peek) == some (.punct c)

private def eat (c : Char) : P Bool := do
  if ← isPunct c then advance; return true
  return false

private def expect (c : Char) : P Unit := do
  unless ← eat c do fail s!"expected '{c}'"

private def ident : P String := do
  match ← peek with
  | some (.ident s) => advance; return s
  | _ => fail "expected an identifier"

/-- Java numeric literal with an optional type suffix. -/
def numberValue (text : String) (neg : Bool) : Except String Value := do
  let last := text.back
  let (body, suffix) := if last.isAlpha && !(text.length > 1 && false) && "bBsSiIlLnNmMfFdD".contains last
    then (text.dropRight 1, some last.toLower) else (text, none)
  let isDec := body.contains '.' || body.contains 'e' || body.contains 'E'
  -- decimal mantissa / exponent
  let (mant, exp) := match body.toLower.splitOn "e" with
    | [m, e] => (m, (if e.startsWith "-" then -1 else 1) * Int.ofNat ((e.dropWhile (fun c => c == '-' || c == '+')).toNat!))
    | _ => (body, 0)
  let (whole, frac) := match mant.splitOn "." with
    | [w, f] => (w, f)
    | _ => (mant, "")
  let digits := (whole ++ frac).toNat!
  let exp10 : Int := exp - Int.ofNat frac.length
  let signed : Int := if neg then -Int.ofNat digits else Int.ofNat digits
  let intVal : Option Int := if exp10 ≥ 0 then some (signed * 10 ^ exp10.toNat) else none
  let dbl := FloatBits.ofDecimal neg digits exp10
  let needInt : Except String Int := match intVal with
    | some v => pure v
    | none => throw s!"invalid integral literal {text}"
  match suffix with
  | some 'b' => return .num (.int .byte (Num.wrap .byte (← needInt)))
  | some 's' => return .num (.int .short (Num.wrap .short (← needInt)))
  | some 'i' => return .num (.int .int (Num.wrap .int (← needInt)))
  | some 'l' => return .num (.int .long (Num.wrap .long (← needInt)))
  | some 'n' => return .num (.int .big (← needInt))
  | some 'm' => return .num (.dec signed (-exp10))
  | some 'f' => return .num (.float dbl.toFloat32.toFloat)
  | some 'd' => return .num (.double dbl)
  | _ =>
    if isDec then return .num (.double dbl)
    let some v := intVal | throw "invalid integer literal"
    if -2147483648 ≤ v && v ≤ 2147483647 then return .num (.int .int v)
    if -9223372036854775808 ≤ v && v ≤ 9223372036854775807 then return .num (.int .long v)
    return .num (.int .big v)

def bareEnums : List String :=
  ["asc", "desc", "shuffle", "local", "global", "label", "id", "key", "value", "keys", "values",
   "first", "last", "all", "mixed", "IN", "OUT", "BOTH", "from_", "to",
   "normSack", "sum", "minus", "mult", "div", "min", "max", "addAll", "assign", "and", "or",
   "single", "list", "set", "onCreate", "onMatch", "outV", "inV",
   "tokens", "ids", "labels", "indexer", "array", "map",
   "second", "minute", "hour", "day", "none", "any", "incr", "decr"]

mutual
partial def arg : P Arg := do
  match ← peek with
  | some (.str s) => advance; return .lit (.str s)
  | some (.num t) => advance; return .lit (← liftExcept (numberValue t false))
  | some (.punct '-') =>
    advance
    match ← peek with
    | some (.num t) => advance; return .lit (← liftExcept (numberValue t true))
    | some (.ident "Infinity") => advance; return .lit (.num (.double (-1.0 / 0.0)))
    | _ => fail "expected a number after '-'"
  | some (.punct '+') => advance; arg
  | some (.punct '[') => advance; collection
  | some (.punct '{') =>
    advance
    let xs ← items '}'
    return .set xs
  | some (.punct '(') =>
    advance
    let a ← arg
    expect ')'
    return a
  | some (.ident "new") =>
    advance
    let name ← ident
    expect '('
    let mut cfg : Array (String × Arg) := #[]
    unless ← eat ')' do
      repeat
        let k ← ident
        expect ':'
        let v ← arg
        cfg := cfg.push (k, v)
        if ← eat ')' then break
        expect ','
    return .strategy name cfg
  | some (.ident s) =>
    advance
    match s with
    | "true" => return .lit (.bool true)
    | "false" => return .lit (.bool false)
    | "null" => return .lit .null
    | "NaN" => return .lit (.num (.double (0.0 / 0.0)))
    | "Infinity" => return .lit (.num (.double (1.0 / 0.0)))
    | "__" =>
      let steps ← chain #[]
      return .trav steps
    | _ =>
      if ← isPunct '(' then
        -- bare call: anonymous traversal start, predicate, or function
        let args ← callArgs
        let first := Step.mk s args
        if s == "datetime" then return .call "datetime" args
        let steps ← chain #[first]
        return .trav steps
      if (← isPunct '.') && s.front.isUpper then
        do
          advance
          let member ← ident
          let qualified := s ++ "." ++ member
          let constant : Option Value := match qualified with
            | "Integer.MAX_VALUE" => some (.num (.int .int 2147483647))
            | "Integer.MIN_VALUE" => some (.num (.int .int (-2147483648)))
            | "Long.MAX_VALUE" => some (.num (.int .long 9223372036854775807))
            | "Long.MIN_VALUE" => some (.num (.int .long (-9223372036854775808)))
            | "Double.NaN" => some (.num (.double (0.0 / 0.0)))
            | "Double.POSITIVE_INFINITY" => some (.num (.double (1.0 / 0.0)))
            | "Double.NEGATIVE_INFINITY" => some (.num (.double (-1.0 / 0.0)))
            | _ => none
          if let some v := constant then return .lit v
          if ← isPunct '(' then
            let args ← callArgs
            return ← predChain (.call qualified args)
          else
            return .enum s member
      if bareEnums.contains s then return .enum "" s
      return .var s
  | _ => fail "expected an argument"

/-- `.and(..)` / `.or(..)` / `.negate()` after a predicate. -/
partial def predChain (p : Arg) : P Arg := do
  if (← peek) == some (.punct '.') then
    match ← peek 1 with
    | some (.ident "and") | some (.ident "or") =>
      advance
      let op ← ident
      let args ← callArgs
      return ← predChain (.call op (#[p] ++ args))
    | some (.ident "negate") =>
      advance; advance
      let _ ← callArgs
      return ← predChain (.call "negate" #[p])
    | _ => return p
  return p

partial def callArgs : P (Array Arg) := do
  expect '('
  items ')'

partial def items (close : Char) : P (Array Arg) := do
  let mut xs : Array Arg := #[]
  if ← eat close then return xs
  repeat
    xs := xs.push (← arg)
    if ← eat close then break
    expect ','
  return xs

/-- After `[`: a list, a map (`[k: v, ..]`), or the empty map `[:]`. -/
partial def collection : P Arg := do
  if ← eat ']' then return .list #[]
  if ← isPunct ':' then
    advance; expect ']'; return .map #[]
  let first ← mapKeyOrItem
  if ← eat ':' then
    let v ← arg
    let mut kvs : Array (Arg × Arg) := #[(first, v)]
    while ← eat ',' do
      let k ← mapKeyOrItem
      expect ':'
      kvs := kvs.push (k, ← arg)
    expect ']'
    return .map kvs
  let mut xs := #[first]
  while ← eat ',' do
    xs := xs.push (← arg)
  expect ']'
  return .list xs

/-- Map keys may be bare identifiers, which mean strings. -/
partial def mapKeyOrItem : P Arg := do
  match ← peek, ← peek 1 with
  | some (.ident s), some (.punct ':') => advance; return .lit (.str s)
  | _, _ => arg

/-- `.step(args)` repeated. -/
partial def chain (acc : Array Step) : P (Array Step) := do
  let mut steps := acc
  while (← peek) == some (.punct '.') do
    match ← peek 1 with
    | some (.ident n) =>
      if (← peek 2) != some (.punct '(') then break
      advance; advance
      let args ← callArgs
      steps := steps.push (.mk n args)
    | _ => break
  return steps
end

/-- A full traversal `g.….…`. -/
def traversal : P Traversal := do
  let src ← ident
  unless src == "g" do fail "a traversal must start with 'g'"
  let steps ← chain #[]
  if (← peek).isSome then fail "unexpected trailing input"
  return { steps }

def parse (text : String) : Except String Traversal := do
  let toks ← tokenize text
  let (t, _) ← (traversal.run 0).run toks
  return t

end CypherLean.Gremlin.Parser
