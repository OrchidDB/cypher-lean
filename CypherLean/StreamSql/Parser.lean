import CypherLean.StreamSql.IR

/-!
# Unified Flink SQL & Spark SQL Parser (Pure Lean 4)

A self-contained recursive-descent parser consuming Flink SQL, Spark SQL, and
PostgreSQL multi-statement scripts and standalone queries into
`CypherLean.StreamSql.IR`.

Supported constructs:
- Multi-statement scripts (`;`-separated): `CREATE [OR REPLACE] [TEMPORARY] TABLE`,
  `CREATE [OR REPLACE] [TEMPORARY] VIEW`, `INSERT [INTO|OVERWRITE]`, `SET`, `SELECT`
- Flink DDL: `WATERMARK FOR col AS expr`, `PRIMARY KEY (...) NOT ENFORCED`,
  computed columns (`col AS expr`), `METADATA FROM ... VIRTUAL`, `WITH (...)`
- Spark DDL: `USING <format>`, `PARTITIONED BY (...)`, `TBLPROPERTIES (...)`, CTAS
- Windowing TVFs: `TABLE(TUMBLE/HOP/CUMULATE/SESSION(...))` (positional & `=>` named)
- Legacy group windows: `GROUP BY TUMBLE/HOP/CUMULATE/SESSION(...)`, `TUMBLE_START`, etc.
- Spark `window(ts, '5 minutes' [, '1 minute'])`
- Temporal joins: `FOR SYSTEM_TIME AS OF expr`
- CEP `MATCH_RECOGNIZE` (`PARTITION BY`, `ORDER BY`, `MEASURES`, `ONE/ALL ROW(S) PER MATCH`,
  `AFTER MATCH SKIP`, `PATTERN`, `WITHIN`, `DEFINE`)
- `CROSS JOIN UNNEST(...)` and Spark `LATERAL VIEW [OUTER] explode(...)`
- Query hints `/*+ HINT(...) */`
- `QUALIFY`, `WINDOW`, window frames (`ROWS`/`RANGE BETWEEN`), `FILTER (WHERE ...)`
- `WITH [RECURSIVE]` CTEs, `UNION`/`INTERSECT`/`EXCEPT`, `DISTINCT`/`DISTINCT ON`
-/

namespace CypherLean.StreamSql.Parser

open CypherLean.StreamSql

/-! ## Tokenizer -/

private inductive TokKind where
  | word | qident | str | intLit | realLit | hint | sym | eof
  deriving BEq, Repr, Inhabited

private structure Tok where
  kind : TokKind
  text : String
  pos : Nat
  deriving Repr, Inhabited

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

private partial def skipBlockComment (cs : Array Char) (i depth : Nat) : Except String Nat := do
  if i + 1 >= cs.size then throw "unterminated /* block comment"
  if cs[i]! == '/' && cs[i + 1]! == '*' then
    skipBlockComment cs (i + 2) (depth + 1)
  else if cs[i]! == '*' && cs[i + 1]! == '/' then
    if depth == 1 then pure (i + 2) else skipBlockComment cs (i + 2) (depth - 1)
  else
    skipBlockComment cs (i + 1) depth

private partial def scanHint (cs : Array Char) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  if i + 1 >= cs.size then throw "unterminated /*+ hint comment"
  if cs[i]! == '*' && cs[i + 1]! == '/' then
    pure (String.mk acc.reverse |>.trim, i + 2)
  else
    scanHint cs (i + 1) (cs[i]! :: acc)

private partial def scanString (cs : Array Char) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  if i >= cs.size then throw "unterminated string literal"
  let c := cs[i]!
  if c == '\'' then
    if i + 1 < cs.size && cs[i + 1]! == '\'' then
      scanString cs (i + 2) ('\'' :: acc)
    else
      pure (String.mk acc.reverse, i + 1)
  else if c == '\\' && i + 1 < cs.size && cs[i + 1]! == '\'' then
    scanString cs (i + 2) ('\'' :: acc)
  else
    scanString cs (i + 1) (c :: acc)

private partial def scanQuotedIdent (cs : Array Char) (quote : Char) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  if i >= cs.size then throw s!"unterminated {quote} quoted identifier"
  let c := cs[i]!
  if c == quote then
    if i + 1 < cs.size && cs[i + 1]! == quote then
      scanQuotedIdent cs quote (i + 2) (quote :: acc)
    else
      pure (String.mk acc.reverse, i + 1)
  else
    scanQuotedIdent cs quote (i + 1) (c :: acc)

private partial def tokenizeLoop (cs : Array Char) (i : Nat) (acc : Array Tok) :
    Except String (Array Tok) := do
  if i >= cs.size then
    return acc.push { kind := .eof, text := "", pos := i }
  let c := cs[i]!
  if c.isWhitespace then
    tokenizeLoop cs (i + 1) acc
  else if c == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
    let mut j := i + 2
    while j < cs.size && cs[j]! != '\n' do j := j + 1
    tokenizeLoop cs j acc
  else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '*' then
    if i + 2 < cs.size && cs[i + 2]! == '+' then
      let (body, next) ← scanHint cs (i + 3) []
      tokenizeLoop cs next (acc.push { kind := .hint, text := body, pos := i })
    else
      let next ← skipBlockComment cs (i + 2) 1
      tokenizeLoop cs next acc
  else if c == '\'' then
    let (s, next) ← scanString cs (i + 1) []
    tokenizeLoop cs next (acc.push { kind := .str, text := s, pos := i })
  else if c == '`' || c == '"' then
    let (s, next) ← scanQuotedIdent cs c (i + 1) []
    tokenizeLoop cs next (acc.push { kind := .qident, text := s, pos := i })
  else if (c == 'X' || c == 'x' || c == 'R' || c == 'r') && i + 1 < cs.size && cs[i + 1]! == '\'' then
    let (s, next) ← scanString cs (i + 2) []
    tokenizeLoop cs next (acc.push { kind := .str, text := s, pos := i })
  else if c.isDigit || (c == '.' && i + 1 < cs.size && cs[i + 1]!.isDigit) then
    let mut j := i
    let mut isReal := false
    if c == '.' then
      isReal := true
      j := i + 1
      while j < cs.size && cs[j]!.isDigit do j := j + 1
    else
      while j < cs.size && cs[j]!.isDigit do j := j + 1
      if j < cs.size && cs[j]! == '.' && (j + 1 >= cs.size || cs[j + 1]!.isDigit || !isIdentStart cs[j + 1]!) then
        isReal := true
        j := j + 1
        while j < cs.size && cs[j]!.isDigit do j := j + 1
    if j < cs.size && (cs[j]! == 'e' || cs[j]! == 'E') then
      isReal := true
      j := j + 1
      if j < cs.size && (cs[j]! == '+' || cs[j]! == '-') then j := j + 1
      while j < cs.size && cs[j]!.isDigit do j := j + 1
    let text := String.mk (cs.extract i j).toList
    -- Consume optional Spark numeric literal suffix: L, S, Y, D, F, BD
    let jEnd := if j + 1 < cs.size && (cs[j]! == 'B' || cs[j]! == 'b') && (cs[j + 1]! == 'D' || cs[j + 1]! == 'd') then
        j + 2
      else if j < cs.size && ['L', 'l', 'S', 's', 'Y', 'y', 'D', 'd', 'F', 'f'].contains cs[j]! &&
              (j + 1 >= cs.size || !isIdentCont cs[j + 1]!) then
        j + 1
      else j
    let isReal' := isReal || (jEnd > j && ['D', 'd', 'F', 'f', 'B', 'b'].contains cs[j]!)
    tokenizeLoop cs jEnd (acc.push { kind := if isReal' then .realLit else .intLit, text, pos := i })
  else if isIdentStart c then
    let mut j := i + 1
    while j < cs.size && isIdentCont cs[j]! do j := j + 1
    let text := String.mk (cs.extract i j).toList
    tokenizeLoop cs j (acc.push { kind := .word, text, pos := i })
  else
    let two := if i + 1 < cs.size then String.mk [c, cs[i + 1]!] else ""
    let three := if i + 2 < cs.size then String.mk [c, cs[i + 1]!, cs[i + 2]!] else ""
    if three == "->>" || three == "<=>" then
      tokenizeLoop cs (i + 3) (acc.push { kind := .sym, text := three, pos := i })
    else if two == "<>" || two == "!=" || two == "<=" || two == ">=" || two == "==" ||
            two == "||" || two == "::" || two == "=>" || two == "->" then
      tokenizeLoop cs (i + 2) (acc.push { kind := .sym, text := two, pos := i })
    else
      tokenizeLoop cs (i + 1) (acc.push { kind := .sym, text := c.toString, pos := i })

private def tokenize (src : String) : Except String (Array Tok) :=
  tokenizeLoop src.toList.toArray 0 #[]

/-! ## Hint Parser -/

private def parseHintBody (body : String) : List QueryHint := Id.run do
  -- Split top-level comma-separated hints like `BROADCAST(dim), STATE_TTL('l'='1h')`
  let cs := body.toList
  let mut hints : List QueryHint := []
  let mut cur : List Char := []
  let mut depth : Nat := 0
  let mut inStr := false
  for c in cs do
    if c == '\'' then
      inStr := !inStr
      cur := c :: cur
    else if !inStr && c == '(' then
      depth := depth + 1
      cur := c :: cur
    else if !inStr && c == ')' then
      depth := depth - 1
      cur := c :: cur
    else if !inStr && depth == 0 && c == ',' then
      let s := (String.mk cur.reverse).trim
      if !s.isEmpty then
        hints := hints ++ [parseOne s]
      cur := []
    else
      cur := c :: cur
  let last := (String.mk cur.reverse).trim
  if !last.isEmpty then
    hints := hints ++ [parseOne last]
  return hints
where
  parseOne (s : String) : QueryHint :=
    match s.splitOn "(" with
    | [name] => { name := name.trim.toUpper, args := [] }
    | name :: rest =>
      let joined := String.intercalate "(" rest
      let inner := if joined.endsWith ")" then (joined.dropRight 1).trim else joined.trim
      let args := if inner.isEmpty then [] else (inner.splitOn ",").map (·.trim)
      { name := name.trim.toUpper, args }
    | [] => { name := "", args := [] }

/-! ## Parser Monad -/

private structure PState where
  toks : Array Tok
  idx : Nat := 0
  dialect : Dialect := .flink

private abbrev P := StateT PState (Except String)

private def peek (off : Nat := 0) : P Tok := do
  let st ← get
  pure (st.toks.getD (st.idx + off) { kind := .eof, text := "", pos := 0 })

private def advance : P Tok := do
  let t ← peek
  modify fun st => { st with idx := st.idx + 1 }
  pure t

private def fail (msg : String) : P α := do
  let t ← peek
  throw s!"parse error at pos {t.pos} (near '{t.text}'): {msg}"

private def isKw (kw : String) (off : Nat := 0) : P Bool := do
  let t ← peek off
  pure (t.kind == .word && t.text.toUpper == kw)

private def isSym (s : String) (off : Nat := 0) : P Bool := do
  let t ← peek off
  pure (t.kind == .sym && t.text == s)

private def eatKw (kw : String) : P Bool := do
  if ← isKw kw then let _ ← advance; pure true else pure false

private def expectKw (kw : String) : P Unit := do
  if !(← eatKw kw) then fail s!"expected keyword '{kw}'"

private def eatSym (s : String) : P Bool := do
  if ← isSym s then let _ ← advance; pure true else pure false

private def expectSym (s : String) : P Unit := do
  if !(← eatSym s) then fail s!"expected '{s}'"

private def collectHints : P (List QueryHint) := do
  let mut acc : List QueryHint := []
  while (← peek).kind == .hint do
    let t ← advance
    acc := acc ++ parseHintBody t.text
  pure acc

private def parseIdent : P String := do
  let t ← peek
  match t.kind with
  | .qident =>
    let _ ← advance
    pure t.text
  | .word =>
    -- Spark 3.4+ dynamic `IDENTIFIER('name' || '_1')` clause
    if t.text.toUpper == "IDENTIFIER" && (← isSym "(" 1) then
      let _ ← advance
      expectSym "("
      let mut parts : List String := []
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1; parts := parts ++ ["("]
        else if tk.kind == .sym && tk.text == ")" then
          depth := depth - 1
          if depth > 0 then parts := parts ++ [")"]
        else parts := parts ++ [tk.text]
      pure s!"IDENTIFIER({String.intercalate " " parts})"
    else
      let _ ← advance
      pure t.text
  | _ => fail "expected identifier"

private def parseDottedIdent : P String := do
  let mut name ← parseIdent
  while ← eatSym "." do
    let part ← parseIdent
    name := name ++ "." ++ part
  pure name

private def isAliasStopKw (u : String) : Bool :=
  ["SELECT", "FROM", "WHERE", "GROUP", "HAVING", "QUALIFY", "WINDOW", "ORDER", "LIMIT", "OFFSET",
   "UNION", "INTERSECT", "EXCEPT", "MINUS", "JOIN", "INNER", "LEFT", "RIGHT", "FULL", "CROSS",
   "ON", "USING", "FOR", "LATERAL", "MATCH_RECOGNIZE", "SET", "VALUES", "INTO",
   "WHEN", "THEN", "ELSE", "END", "AND", "OR", "AS", "FETCH", "WITH", "NATURAL",
   "PIVOT", "UNPIVOT", "DISTRIBUTE", "SORT", "CLUSTER", "TABLESAMPLE", "MAP", "REDUCE"].contains u

private def parseOptionalAlias : P (Option String) := do
  if ← eatKw "AS" then
    some <$> parseIdent
  else
    let t ← peek
    match t.kind with
    | .qident => let _ ← advance; pure (some t.text)
    | .word =>
      if isAliasStopKw t.text.toUpper then pure none
      else let _ ← advance; pure (some t.text)
    | _ => pure none

private def parseColAliasList : P (List String) := do
  if ← eatSym "(" then
    let mut cols : List String := []
    repeat
      let c ← parseIdent
      cols := cols ++ [c]
      if !(← eatSym ",") then break
    expectSym ")"
    pure cols
  else
    pure []

/-! ## Interval & Type Parsers -/

/-- Parse a duration string like `'5 minutes'`, `'10 seconds'`, `'1 hour'`, `'500 milliseconds'`. -/
def parseDurationString? (s : String) : Option IntervalLit :=
  let parts := (s.trim.splitOn " ").filter (!·.isEmpty)
  match parts with
  | [numStr, unitStr] =>
    match numStr.toNat?, IntervalUnit.ofString? unitStr with
    | some n, some u => some { amount := n, unit := u }
    | _, _ => none
  | _ => none

private def parseSignedNat? (s : String) : Option (Nat × Bool) :=
  let t := s.trim
  if t.startsWith "-" then
    (t.drop 1).trim.toNat?.map fun n => (n, true)
  else if t.startsWith "+" then
    (t.drop 1).trim.toNat?.map fun n => (n, false)
  else
    t.toNat?.map fun n => (n, false)

private def isIntervalUnitWord (s : String) : Bool :=
  (IntervalUnit.ofString? s).isSome ||
  ["YEAR", "YEARS", "MONTH", "MONTHS", "WEEK", "WEEKS", "MICROSECOND", "MICROSECONDS", "NANOSECOND", "NANOSECONDS"].contains s.toUpper

private def parseIntervalAfterKw : P Expr := do
  let leadNeg ← eatSym "-"
  let _ ← if !leadNeg then eatSym "+" else pure false
  let t ← peek
  match t.kind with
  | .str | .qident =>
    let _ ← advance
    let next ← peek
    if next.kind == .word && isIntervalUnitWord next.text then
      let nu := next.text.toUpper
      let _ ← advance
      let toStr ← if ← eatKw "TO" then
        let u2 ← advance; pure s!" TO {u2.text.toUpper}"
      else pure ""
      -- Consume any chained Spark multi-part string intervals (`INTERVAL '30' YEAR '25' MONTH ...`)
      let mut extra : List String := []
      repeat
        if ((← peek).kind == .str || (← peek).kind == .qident) && (← peek 1).kind == .word && isIntervalUnitWord (← peek 1).text then
          let s2 ← advance
          let u2 ← advance
          let t2 ← if ← eatKw "TO" then
            let u3 ← advance; pure s!" TO {u3.text.toUpper}"
          else pure ""
          extra := extra ++ [s!"'{s2.text}' {u2.text.toUpper}{t2}"]
        else break
      if extra.isEmpty && toStr.isEmpty then
        if let some u := IntervalUnit.ofString? nu then
          match parseSignedNat? t.text with
          | some (n, neg) => return .interval { amount := n, unit := u, negative := leadNeg != neg }
          | none => pure ()
      let head := s!"{if leadNeg then "-" else ""}'{t.text}' {nu}{toStr}"
      return .rawInterval (String.intercalate " " (head :: extra))
    -- Spark / Postgres style: `INTERVAL '5 minutes'`
    match parseDurationString? t.text with
    | some iv => return .interval { iv with negative := leadNeg != iv.negative }
    | none => return .rawInterval s!"{if leadNeg then "-" else ""}'{t.text}'"
  | .intLit | .realLit =>
    let _ ← advance
    let uTok ← advance
    let toStr ← if ← eatKw "TO" then
      let u2 ← advance; pure s!" TO {u2.text.toUpper}"
    else pure ""
    let firstRaw := s!"{if leadNeg then "-" else ""}{t.text} {uTok.text}{toStr}"
    -- Handle Spark multi-unit intervals: `INTERVAL 1 MONTH 2 DAYS -3 SECONDS 9 MICROSECOND`
    let mut extraParts : List String := []
    repeat
      let isNeg := (← isSym "-") && ((← peek 1).kind == .intLit || (← peek 1).kind == .realLit)
      let isPos := (← isSym "+") && ((← peek 1).kind == .intLit || (← peek 1).kind == .realLit)
      let isBare := ((← peek).kind == .intLit || (← peek).kind == .realLit) && (← peek 1).kind == .word &&
        isIntervalUnitWord (← peek 1).text
      if isNeg || isPos then
        let sTok ← advance
        let nTok ← advance
        let u2Tok ← advance
        extraParts := extraParts ++ [s!"{sTok.text}{nTok.text} {u2Tok.text}"]
      else if isBare then
        let nTok ← advance
        let u2Tok ← advance
        extraParts := extraParts ++ [s!"{nTok.text} {u2Tok.text}"]
      else break
    if extraParts.isEmpty && toStr.isEmpty && t.kind == .intLit then
      match t.text.toNat?, IntervalUnit.ofString? uTok.text with
      | some n, some u => return .interval { amount := n, unit := u, negative := leadNeg }
      | _, _ => return .rawInterval firstRaw
    else
      return .rawInterval (String.intercalate " " (firstRaw :: extraParts))
  | .sym =>
    if t.text == "(" then
      let _ ← advance
      let mut inner := "("
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        inner := inner ++ tk.text
      let uTok ← advance
      return .rawInterval s!"{if leadNeg then "-" else ""}{inner} {uTok.text.toUpper}"
    else fail "expected interval literal"
  | _ => fail "expected interval literal"

private partial def parseSqlType : P SqlType := do
  let t ← advance
  if t.kind != .word && t.kind != .qident then
    fail "expected SQL type name"
  let u := t.text.toUpper
  match u with
  | "BOOL" | "BOOLEAN" => pure .boolean
  | "TINYINT" | "BYTE" => pure .tinyint
  | "SMALLINT" | "SHORT" | "INT2" => pure .smallint
  | "INT" | "INTEGER" | "INT4" => pure .int
  | "BIGINT" | "LONG" | "INT8" => pure .bigint
  | "FLOAT" | "REAL" | "FLOAT4" => pure .float
  | "DOUBLE" | "FLOAT8" =>
    let _ ← eatKw "PRECISION"
    pure .double
  | "DECIMAL" | "NUMERIC" | "DEC" =>
    if ← eatSym "(" then
      let pTok ← advance
      let p := pTok.text.toNat?.getD 10
      let s ← if ← eatSym "," then
        let sTok ← advance; pure (sTok.text.toNat?.getD 0)
      else pure 0
      expectSym ")"
      pure (.decimal p s)
    else
      pure (.decimal 10 0)
  | "STRING" | "TEXT" => pure .string
  | "VARCHAR" | "CHAR" | "CHARACTER" =>
    let _ ← eatKw "VARYING"
    if ← eatSym "(" then
      let nTok ← advance
      expectSym ")"
      pure (.varchar nTok.text.toNat?)
    else
      pure (.varchar none)
  | "BYTES" | "BINARY" | "VARBINARY" | "BYTEA" =>
    if ← eatSym "(" then
      let _ ← advance; expectSym ")"
    pure .bytes
  | "DATE" => pure .date
  | "TIME" =>
    let p ← if ← eatSym "(" then
      let n ← advance; expectSym ")"; pure n.text.toNat?
    else pure none
    pure (.time p)
  | "TIMESTAMP" | "TIMESTAMP_LTZ" | "TIMESTAMP_NTZ" | "TIMESTAMPTZ" =>
    let p ← if ← eatSym "(" then
      let n ← advance; expectSym ")"; pure n.text.toNat?
    else pure none
    let mut ltz := u == "TIMESTAMP_LTZ" || u == "TIMESTAMPTZ"
    if ← eatKw "WITH" then
      let _ ← eatKw "LOCAL"
      let _ ← eatKw "TIME"
      let _ ← eatKw "ZONE"
      ltz := true
    else if ← eatKw "WITHOUT" then
      let _ ← eatKw "TIME"
      let _ ← eatKw "ZONE"
      ltz := false
    pure (.timestamp p ltz)
  | "ARRAY" =>
    if ← eatSym "<" then
      let elem ← parseSqlType
      expectSym ">"
      pure (.array elem)
    else
      pure (.array .string)
  | "MAP" =>
    if ← eatSym "<" then
      let k ← parseSqlType
      expectSym ","
      let v ← parseSqlType
      expectSym ">"
      pure (.map k v)
    else
      pure (.map .string .string)
  | "ROW" | "STRUCT" =>
    if ← eatSym "<" then
      let mut fields : List (String × SqlType) := []
      repeat
        let fn ← parseIdent
        let _ ← eatSym ":" -- Spark STRUCT<a: INT> vs Flink ROW<a INT>
        let ft ← parseSqlType
        fields := fields ++ [(fn, ft)]
        if !(← eatSym ",") then break
      expectSym ">"
      pure (.structType fields)
    else
      pure (.raw u)
  | "INTERVAL" =>
    let mut parts := ["INTERVAL"]
    if (← peek).kind == .word then
      let u1 ← advance
      parts := parts ++ [u1.text.toUpper]
      if ← eatKw "TO" then
        let u2 ← advance
        parts := parts ++ ["TO", u2.text.toUpper]
    pure (.raw (String.intercalate " " parts))
  | _ =>
    let mut ty := SqlType.raw t.text
    if ← eatSym "[" then
      expectSym "]"
      ty := .array ty
    pure ty

private def parseLegacyWinFn? (u : String) : Option LegacyWinFn :=
  match u with
  | "TUMBLE_START" => some .tumbleStart
  | "TUMBLE_END" => some .tumbleEnd
  | "TUMBLE_ROWTIME" => some .tumbleRowtime
  | "TUMBLE_PROCTIME" => some .tumbleProctime
  | "HOP_START" => some .hopStart
  | "HOP_END" => some .hopEnd
  | "HOP_ROWTIME" => some .hopRowtime
  | "HOP_PROCTIME" => some .hopProctime
  | "CUMULATE_START" => some .cumulateStart
  | "CUMULATE_END" => some .cumulateEnd
  | "SESSION_START" => some .sessionStart
  | "SESSION_END" => some .sessionEnd
  | "SESSION_ROWTIME" => some .sessionRowtime
  | _ => none

private def exprAsInterval? : Expr → Option IntervalLit
  | .interval iv => some iv
  | .lit (.string s) => parseDurationString? s
  | _ => none

/-! ## Expression, Relation, and Query Parsers -/

mutual

private partial def parseExpr : P Expr := do
  let lhs ← parseOr
  -- Spark higher-order lambda: `x -> body` or `(x, y) -> body`
  if ← eatSym "->" then
    let body ← parseExpr
    pure (.binOp "->" lhs body)
  else
    pure lhs

private partial def parseOr : P Expr := do
  let mut lhs ← parseAnd
  while ← eatKw "OR" do
    let rhs ← parseAnd
    lhs := .binOp "OR" lhs rhs
  pure lhs

private partial def parseAnd : P Expr := do
  let mut lhs ← parseNot
  while ← eatKw "AND" do
    let rhs ← parseNot
    lhs := .binOp "AND" lhs rhs
  pure lhs

private partial def parseNot : P Expr := do
  if ← eatKw "NOT" then
    if ← eatKw "EXISTS" then
      expectSym "("
      let q ← parseQuery
      expectSym ")"
      return .exists q true
    let e ← parseNot
    return .unOp "NOT" e
  parseComparison

private partial def parseComparison : P Expr := do
  let mut lhs ← parseAdditive
  loop lhs
where
  loop (lhs : Expr) : P Expr := do
    if ← eatKw "IS" then
      let neg ← eatKw "NOT"
      if ← eatKw "NULL" then
        loop (.isNull lhs neg)
      else if ← eatKw "UNKNOWN" then
        loop (.isNull lhs neg)
      else if ← eatKw "TRUE" then
        loop (.isBool lhs true neg)
      else if ← eatKw "FALSE" then
        loop (.isBool lhs false neg)
      else if ← eatKw "DISTINCT" then
        expectKw "FROM"
        let rhs ← parseAdditive
        loop (.isDistinctFrom lhs rhs neg)
      else
        fail "expected NULL, TRUE, FALSE, or DISTINCT FROM after IS"
    else
      let neg ← if (← isKw "NOT") &&
          ((← isKw "IN" 1) || (← isKw "BETWEEN" 1) || (← isKw "LIKE" 1) ||
           (← isKw "ILIKE" 1) || (← isKw "RLIKE" 1) || (← isKw "REGEXP" 1)) then
        let _ ← advance; pure true
      else pure false
      if ← eatKw "IN" then
        expectSym "("
        if (← isKw "SELECT") || (← isKw "WITH") then
          let q ← parseQuery
          expectSym ")"
          loop (.inSubquery lhs neg q)
        else
          let mut xs : List Expr := []
          if !(← isSym ")") then
            repeat
              xs := xs ++ [← parseExpr]
              if !(← eatSym ",") then break
          expectSym ")"
          loop (.inList lhs neg xs)
      else if ← eatKw "BETWEEN" then
        let lo ← parseAdditive
        expectKw "AND"
        let hi ← parseAdditive
        loop (.between lhs lo hi neg)
      else if ← eatKw "LIKE" then
        let pat ← parseAdditive
        if ← eatKw "ESCAPE" then let _ ← parseAdditive
        loop (.like lhs pat false neg false)
      else if ← eatKw "ILIKE" then
        let pat ← parseAdditive
        if ← eatKw "ESCAPE" then let _ ← parseAdditive
        loop (.like lhs pat true neg false)
      else if (← eatKw "RLIKE") || (← eatKw "REGEXP") then
        let pat ← parseAdditive
        loop (.like lhs pat false neg true)
      else if neg then
        fail "unexpected NOT"
      else
        let t ← peek
        if t.kind == .sym && ["=", "==", "<>", "!=", "<=>", "<", "<=", ">", ">="].contains t.text then
          let _ ← advance
          let rhs ← parseAdditive
          let op := if t.text == "!=" then "<>" else if t.text == "==" then "=" else t.text
          loop (.binOp op lhs rhs)
        else
          pure lhs

private partial def parseAdditive : P Expr := do
  let mut lhs ← parseMultiplicative
  repeat
    let t ← peek
    if t.kind == .sym && (t.text == "+" || t.text == "-" || t.text == "||" || t.text == "|" || t.text == "^" || t.text == "&") then
      let _ ← advance
      let rhs ← parseMultiplicative
      lhs := .binOp t.text lhs rhs
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← parseExpr
    else
      break
  pure lhs

private partial def parseMultiplicative : P Expr := do
  let mut lhs ← parseUnary
  repeat
    let t ← peek
    if t.kind == .sym && (t.text == "*" || t.text == "/" || t.text == "%") then
      let _ ← advance
      let rhs ← parseUnary
      lhs := .binOp t.text lhs rhs
    else if ← eatKw "DIV" then
      let rhs ← parseUnary
      lhs := .binOp "DIV" lhs rhs
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← parseExpr
    else
      break
  pure lhs

private partial def parseUnary : P Expr := do
  let t ← peek
  if t.kind == .sym && (t.text == "-" || t.text == "+" || t.text == "~") then
    let _ ← advance
    let e ← parseUnary
    return .unOp t.text e
  parsePostfix

private partial def parsePostfix : P Expr := do
  let mut e ← parsePrimary
  repeat
    if ← eatSym "::" then
      let ty ← parseSqlType
      e := .cast e ty false
    else if ← eatSym "[" then
      let idx ← parseExpr
      expectSym "]"
      e := .subscript e idx
    else if ← eatSym "." then
      if ← eatSym "*" then
        match e with
        | .col none tbl => e := .star (some tbl)
        | _ => e := .star none
      else
        let field ← parseIdent
        -- Spark dynamic identifier: `map('a', 1).IDENTIFIER('a')`
        if field.toUpper == "IDENTIFIER" && (← isSym "(") then
          expectSym "("
          let _ ← parseExpr
          expectSym ")"
          e := .fieldAccess e field
        else if ← isSym "(" then
          -- Qualified function call: `default.myDoubleAvg(x)`
          let qName := match e with | .col none tbl => s!"{tbl}.{field}" | _ => field
          e ← parseFnCall qName
        else match e with
          | .col none tbl => e := .col (some tbl) field
          | _ => e := .fieldAccess e field
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← parseExpr
    else
      break
  pure e

private partial def parseFrameBound : P FrameBound := do
  if ← eatKw "UNBOUNDED" then
    if ← eatKw "PRECEDING" then pure .unboundedPreceding
    else if ← eatKw "FOLLOWING" then pure .unboundedFollowing
    else fail "expected PRECEDING or FOLLOWING after UNBOUNDED"
  else if ← eatKw "CURRENT" then
    expectKw "ROW"
    pure .currentRow
  else
    -- Collect tokens up to PRECEDING or FOLLOWING
    let mut parts : List String := []
    while !(← isKw "PRECEDING") && !(← isKw "FOLLOWING") && (← peek).kind != .eof do
      let tok ← advance
      let s := if tok.kind == .str then s!"'{tok.text}'" else tok.text
      parts := parts ++ [s]
    let txt := String.intercalate " " parts
    if ← eatKw "PRECEDING" then pure (.preceding txt)
    else if ← eatKw "FOLLOWING" then pure (.following txt)
    else fail "expected PRECEDING or FOLLOWING in window frame"

private partial def parseWindowOver : P WindowOver := do
  if ← eatSym "(" then
    let mut wName : Option String := none
    if !(← isKw "PARTITION") && !(← isKw "ORDER") && !(← isKw "ROWS") && !(← isKw "RANGE") && !(← isSym ")") then
      wName := some (← parseIdent)
    let mut partBy : List Expr := []
    if ← eatKw "PARTITION" then
      expectKw "BY"
      repeat
        partBy := partBy ++ [← parseExpr]
        if !(← eatSym ",") then break
    let mut ordBy : List OrderItem := []
    if ← eatKw "ORDER" then
      expectKw "BY"
      ordBy ← parseOrderList
    let frame? ← (do
      if (← isKw "ROWS") || (← isKw "RANGE") then
        let unit := if ← eatKw "ROWS" then FrameUnit.rows else FrameUnit.range
        let _ ← if unit == .range then eatKw "RANGE" else pure false
        if ← eatKw "BETWEEN" then
          let s ← parseFrameBound
          expectKw "AND"
          let e ← parseFrameBound
          pure (some { unit, startBound := s, endBound? := some e })
        else
          let s ← parseFrameBound
          pure (some { unit, startBound := s, endBound? := none })
      else pure none)
    expectSym ")"
    pure { windowName? := wName, partitionBy := partBy, orderBy := ordBy, frame? }
  else
    let wName ← parseIdent
    pure { windowName? := some wName }

private partial def parseOrderList : P (List OrderItem) := do
  let mut items : List OrderItem := []
  repeat
    let e ← parseExpr
    let dir ← if ← eatKw "DESC" then pure SortDir.desc
      else let _ ← eatKw "ASC"; pure SortDir.asc
    let nulls ← (do
      if ← eatKw "NULLS" then
        if ← eatKw "FIRST" then pure NullsOrder.first
        else do expectKw "LAST"; pure NullsOrder.last
      else pure NullsOrder.default)
    items := items ++ [{ expr := e, dir, nulls }]
    if !(← eatSym ",") then break
  pure items

private partial def parsePrimary : P Expr := do
  let t ← peek
  match t.kind with
  | .str =>
    let _ ← advance
    let mut s := t.text
    -- Adjacent string literals: `'first' 'second'` or Spark `'hello' " " 'lee'`
    repeat
      if (← peek).kind == .str then
        let next ← advance
        s := s ++ next.text
      else if (← peek).kind == .qident && (← peek 1).kind == .str then
        let next ← advance
        s := s ++ next.text
      else break
    pure (.lit (.string s))
  | .intLit =>
    let _ ← advance
    pure (.lit (.int (t.text.toInt?.getD 0)))
  | .realLit =>
    let _ ← advance
    pure (.lit (.float t.text))
  | .sym =>
    if t.text == "*" then
      let _ ← advance
      pure (.star none)
    else if t.text == "(" then
      let _ ← advance
      if ← eatSym ")" then
        pure (.tuple [])
      else if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") then
        let q ← parseQuery
        expectSym ")"
        pure (.subquery q)
      else
        let e ← parseExpr
        let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
        if ← eatSym "," then
          let mut xs := [e]
          repeat
            let item ← parseExpr
            let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
            xs := xs ++ [item]
            if !(← eatSym ",") then break
          expectSym ")"
          pure (.tuple xs)
        else
          expectSym ")"
          pure e
    else
      fail s!"unexpected symbol '{t.text}' in expression"
  | .qident =>
    let _ ← advance
    if t.text.toUpper == "IDENTIFIER" && (← isSym "(") then
      expectSym "("
      let _ ← parseExpr
      expectSym ")"
      if ← isSym "(" then parseFnCall t.text
      else pure (.col none t.text)
    else if ← isSym "(" then parseFnCall t.text
    else pure (.col none t.text)
  | .word =>
    let u := t.text.toUpper
    match u with
    | "NULL" => let _ ← advance; pure (.lit .null)
    | "TRUE" => let _ ← advance; pure (.lit (.bool true))
    | "FALSE" => let _ ← advance; pure (.lit (.bool false))
    | "INTERVAL" =>
      let _ ← advance
      parseIntervalAfterKw
    | "TIMESTAMP" | "TIMESTAMP_NTZ" | "TIMESTAMP_LTZ" | "DATE" | "TIME" =>
      if (← peek 1).kind == .str || (← peek 1).kind == .qident then
        let _ ← advance
        let sTok ← advance
        let ty := match u with
          | "DATE" => SqlType.date
          | "TIME" => SqlType.time none
          | "TIMESTAMP_LTZ" => SqlType.timestamp none true
          | _ => SqlType.timestamp none false
        pure (.cast (.lit (.string sTok.text)) ty false)
      else
        let _ ← advance
        if ← isSym "(" then parseFnCall t.text
        else pure (.col none t.text)
    | "CASE" =>
      let _ ← advance
      let scrut? ← if ← isKw "WHEN" then pure none else some <$> parseExpr
      let mut arms : List (Expr × Expr) := []
      while ← eatKw "WHEN" do
        let c ← parseExpr
        expectKw "THEN"
        let r ← parseExpr
        arms := arms ++ [(c, r)]
      let els? ← if ← eatKw "ELSE" then some <$> parseExpr else pure none
      expectKw "END"
      pure (.caseWhen scrut? arms els?)
    | "EXISTS" =>
      let _ ← advance
      if (← isSym "(") && ((← isKw "SELECT" 1) || (← isKw "WITH" 1)) then
        expectSym "("
        let q ← parseQuery
        expectSym ")"
        pure (.exists q false)
      else if ← isSym "(" then
        -- Spark higher-order `exists(array, x -> pred)`
        parseFnCall "EXISTS"
      else
        pure (.col none t.text)
    | "CAST" | "TRY_CAST" =>
      let isTry := u == "TRY_CAST"
      let _ ← advance
      expectSym "("
      let e ← parseExpr
      expectKw "AS"
      let ty ← parseSqlType
      expectSym ")"
      pure (.cast e ty isTry)
    | "EXTRACT" =>
      let _ ← advance
      expectSym "("
      if (← peek).kind == .str then
        -- Spark 2-arg form `extract('year', ts)`
        let fExpr ← parseExpr
        expectSym ","
        let e ← parseExpr
        expectSym ")"
        pure (.fn "EXTRACT" false [fExpr, e] none [] none)
      else
        let field ← parseIdent
        expectKw "FROM"
        let e ← parseExpr
        expectSym ")"
        pure (.fn "EXTRACT" false [.lit (.string field.toUpper), e] none [] none)
    | "IDENTIFIER" =>
      let name ← parseIdent
      if ← isSym "(" then parseFnCall name
      else pure (.col none name)
    | "ARRAY" =>
      let _ ← advance
      if ← eatSym "[" then
        let mut xs : List Expr := []
        if !(← isSym "]") then
          repeat
            xs := xs ++ [← parseExpr]
            if !(← eatSym ",") then break
        expectSym "]"
        pure (.arrayLit xs)
      else if ← isSym "(" then
        parseFnCall "ARRAY"
      else
        pure (.col none t.text)
    | "MAP" =>
      let _ ← advance
      if ← eatSym "[" then
        let mut xs : List Expr := []
        if !(← isSym "]") then
          repeat
            xs := xs ++ [← parseExpr]
            if !(← eatSym ",") then break
        expectSym "]"
        pure (.mapLit xs)
      else if ← isSym "(" then
        parseFnCall "MAP"
      else
        pure (.col none t.text)
    | "CURRENT_TIMESTAMP" | "CURRENT_DATE" | "LOCALTIMESTAMP" =>
      let _ ← advance
      if ← eatSym "(" then
        let mut args : List Expr := []
        if !(← isSym ")") then
          repeat
            args := args ++ [← parseExpr]
            if !(← eatSym ",") then break
        expectSym ")"
        pure (.fn u false args none [] none)
      else
        pure (.fn u false [] none [] none)
    | _ =>
      let _ ← advance
      if ← isSym "(" then
        parseFnCall t.text
      else
        pure (.col none t.text)
  | _ => fail "expected expression"

private partial def parseFnCall (name : String) : P Expr := do
  expectSym "("
  let u := name.toUpper
  -- PROCTIME()
  if u == "PROCTIME" && (← isSym ")") then
    expectSym ")"
    return .proctime
  -- COUNT(*)
  if u == "COUNT" && (← isSym "*") then
    let _ ← advance
    expectSym ")"
    let filter? ← parseOptionalFilter
    let over? ← if ← eatKw "OVER" then some <$> parseWindowOver else pure none
    return .countStar filter? over?
  let distinct ← eatKw "DISTINCT"
  let mut args : List Expr := []
  let mut ordBy : List OrderItem := []
  if !(← isSym ")") then
    -- Special SQL syntax: `FLOOR(x TO DAY)` / `CEIL(x TO HOUR)` and `SUBSTRING(s FROM pos [FOR len])`
    if u == "FLOOR" || u == "CEIL" || u == "CEILING" then
      let firstArg ← parseExpr
      if ← eatKw "TO" then
        let unit ← parseIdent
        args := [firstArg, .lit (.string unit.toUpper)]
      else
        args := [firstArg]
        while ← eatSym "," do
          args := args ++ [← parseExpr]
    else if u == "SUBSTRING" || u == "SUBSTR" then
      let firstArg ← parseExpr
      if ← eatKw "FROM" then
        let posArg ← parseExpr
        if ← eatKw "FOR" then
          let lenArg ← parseExpr
          args := [firstArg, posArg, lenArg]
        else
          args := [firstArg, posArg]
      else
        args := [firstArg]
        while ← eatSym "," do
          args := args ++ [← parseExpr]
    else if u == "TRIM" then
      let _ := (← eatKw "BOTH") || (← eatKw "LEADING") || (← eatKw "TRAILING")
      if ← eatKw "FROM" then
        args := [← parseExpr]
      else
        let firstArg ← parseExpr
        if ← eatKw "FROM" then
          let target ← parseExpr
          args := [target, firstArg]
        else
          args := [firstArg]
          while ← eatSym "," do
            args := args ++ [← parseExpr]
    else if u == "POSITION" then
      let sub ← parseAdditive
      if ← eatKw "IN" then
        let target ← parseExpr
        args := [sub, target]
      else
        args := [sub]
        while ← eatSym "," do
          args := args ++ [← parseExpr]
    else if u == "OVERLAY" then
      let s ← parseExpr
      if ← eatKw "PLACING" then
        let r ← parseExpr
        expectKw "FROM"
        let p ← parseExpr
        if ← eatKw "FOR" then
          let l ← parseExpr
          args := [s, r, p, l]
        else
          args := [s, r, p]
      else
        args := [s]
        while ← eatSym "," do
          args := args ++ [← parseExpr]
    else
      repeat
        -- Handle Spark named function arguments: `param => expr`
        if (← peek 1).kind == .sym && (← peek 1).text == "=>" then
          let _ ← advance; let _ ← advance
        -- Handle Flink 2.x PTF arguments: `TABLE t [PARTITION BY ...] [ORDER BY ...]`, `MODEL m`, `DESCRIPTOR(...)`
        let arg ← (do
          if ← eatKw "TABLE" then
            let tArg ← if ← eatSym "(" then
              if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") then
                let q ← parseQuery; expectSym ")"; pure (.subquery q)
              else
                let tbl ← parseDottedIdent; expectSym ")"; pure (.col none tbl)
            else
              let tbl ← parseDottedIdent; pure (.col none tbl)
            if ← eatKw "PARTITION" then
              expectKw "BY"
              if ← eatSym "(" then
                repeat
                  let _ ← parseIdent
                  if !(← eatSym ",") then break
                expectSym ")"
              else let _ ← parseIdent
            if ← eatKw "ORDER" then
              expectKw "BY"
              if ← eatSym "(" then
                let _ ← parseOrderList; expectSym ")"
              else
                let _ ← parseOrderList
            pure tArg
          else if ← eatKw "MODEL" then
            let m ← parseDottedIdent; pure (.col none m)
          else if ← eatKw "DESCRIPTOR" then
            expectSym "("
            let mut cols : List Expr := []
            if !(← isSym ")") then
              repeat
                cols := cols ++ [.col none (← parseIdent)]
                if !(← eatSym ",") then break
            expectSym ")"
            pure (.fn "DESCRIPTOR" false cols none [] none)
          else
            parseExpr)
        -- Optional `AS alias` inside `struct(a + 0.1 AS aa)`
        let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
        args := args ++ [arg]
        if !(← eatSym ",") then break
      if ← eatKw "ORDER" then
        expectKw "BY"
        ordBy ← parseOrderList
  expectSym ")"
  -- Spark Hive `TRANSFORM(...) [ROW FORMAT ...] USING 'cmd' [AS (c1 [type1], ...)] [ROW FORMAT ...]`
  if u == "TRANSFORM" && ((← isKw "USING") || (← isKw "ROW")) then
    while !(← isKw "USING") && (← peek).kind != .eof do
      let _ ← advance
    if ← eatKw "USING" then
      let _ ← advance
      if ← eatKw "AS" then
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      if ← eatKw "ROW" then
        while !(← isKw "FROM") && !(← isKw "WHERE") && !(← isSym ")") && !(← isSym ";") && (← peek).kind != .eof do
          let _ ← advance
  -- Ordered-set aggregate `WITHIN GROUP (ORDER BY ...)`
  if ← eatKw "WITHIN" then
    expectKw "GROUP"
    expectSym "("
    expectKw "ORDER"
    expectKw "BY"
    ordBy ← parseOrderList
    expectSym ")"
  -- Optional `IGNORE NULLS` / `RESPECT NULLS` on window functions
  if (← isKw "IGNORE") || (← isKw "RESPECT") then
    if ← isKw "NULLS" 1 then
      let _ ← advance; let _ ← advance
  let filter? ← parseOptionalFilter
  let over? ← if ← eatKw "OVER" then some <$> parseWindowOver else pure none
  -- Special Flink / Spark streaming functions
  if u == "CURRENT_WATERMARK" then
    if let [arg] := args then return .currentWatermark arg
  if let some lwf := parseLegacyWinFn? u then
    if let timeExpr :: rest := args then
      return .legacyWin lwf timeExpr rest
  -- Legacy Flink group window in GROUP BY: TUMBLE(ts, interval), HOP(ts, slide, size), etc.
  if u == "TUMBLE" then
    if let [ts, szE] := args then
      if let some sz := exprAsInterval? szE then
        return .groupWindow (.tumble sz) ts
  if u == "HOP" then
    if let [ts, slE, szE] := args then
      if let (some sl, some sz) := (exprAsInterval? slE, exprAsInterval? szE) then
        return .groupWindow (.hop sl sz) ts
  if u == "CUMULATE" then
    if let [ts, stE, mxE] := args then
      if let (some st, some mx) := (exprAsInterval? stE, exprAsInterval? mxE) then
        return .groupWindow (.cumulate st mx) ts
  if u == "SESSION" then
    if let [ts, gE] := args then
      if let some g := exprAsInterval? gE then
        return .groupWindow (.session g) ts
  -- Spark `window(ts, '5 minutes' [, '1 minute'])` and `session_window(ts, '30 minutes')`
  if u == "WINDOW" then
    match args with
    | [ts, szE] =>
      if let some sz := exprAsInterval? szE then
        return .sparkWindow ts sz none
    | [ts, szE, slE] =>
      if let (some sz, some sl) := (exprAsInterval? szE, exprAsInterval? slE) then
        return .sparkWindow ts sz (some sl)
    | _ => pure ()
  if u == "SESSION_WINDOW" then
    match args with
    | [ts, gE] =>
      if let some g := exprAsInterval? gE then
        return .sparkSessionWindow ts g
    | _ => pure ()
  pure (.fn name distinct args filter? ordBy over?)

private partial def parseOptionalFilter : P (Option Expr) := do
  if ← eatKw "FILTER" then
    expectSym "("
    expectKw "WHERE"
    let e ← parseExpr
    expectSym ")"
    pure (some e)
  else
    pure none

-- ### `MATCH_RECOGNIZE` Parser

private partial def parsePatternAtom : P PatternTerm := do
  let base ← if ← eatSym "(" then
    let inner ← parsePatternAlt
    expectSym ")"
    pure inner
  else
    let name ← parseIdent
    pure (.var name)
  let t ← peek
  if t.kind == .sym && (t.text == "+" || t.text == "*" || t.text == "?") then
    let _ ← advance
    -- Handle reluctant quantifier `+?`, `*?`
    let rel := if ← eatSym "?" then "?" else ""
    pure (.quant base (t.text ++ rel))
  else if ← eatSym "{" then
    let mut q := "{"
    while !(← isSym "}") && (← peek).kind != .eof do
      let tok ← advance
      q := q ++ tok.text
    expectSym "}"
    pure (.quant base (q ++ "}"))
  else
    pure base

private partial def parsePatternSeq : P PatternTerm := do
  let mut terms : List PatternTerm := []
  while !(← isSym ")") && !(← isSym "|") && (← peek).kind != .eof do
    terms := terms ++ [← parsePatternAtom]
  match terms with
  | [single] => pure single
  | xs => pure (.seq xs)

private partial def parsePatternAlt : P PatternTerm := do
  let mut lhs ← parsePatternSeq
  while ← eatSym "|" do
    let rhs ← parsePatternSeq
    lhs := .alt lhs rhs
  pure lhs

private partial def parseMatchRecognize (input : Relation) : P Relation := do
  expectSym "("
  let mut partBy : List Expr := []
  if ← eatKw "PARTITION" then
    expectKw "BY"
    repeat
      partBy := partBy ++ [← parseExpr]
      if !(← eatSym ",") then break
  let mut ordBy : List OrderItem := []
  if ← eatKw "ORDER" then
    expectKw "BY"
    ordBy ← parseOrderList
  let mut measures : List (Expr × String) := []
  if ← eatKw "MEASURES" then
    repeat
      let e ← parseExpr
      let _ ← eatKw "AS"
      let alias ← parseIdent
      measures := measures ++ [(e, alias)]
      if !(← eatSym ",") then break
  let mut rowsPerMatch := MatchRowsPerMatch.oneRow
  if ← eatKw "ONE" then
    expectKw "ROW"; expectKw "PER"; expectKw "MATCH"
    rowsPerMatch := .oneRow
  else if ← eatKw "ALL" then
    expectKw "ROWS"; expectKw "PER"; expectKw "MATCH"
    rowsPerMatch := .allRows
  let mut skipTo := MatchSkipTo.pastLastRow
  if ← eatKw "AFTER" then
    expectKw "MATCH"; expectKw "SKIP"
    if ← eatKw "PAST" then
      expectKw "LAST"; expectKw "ROW"
      skipTo := .pastLastRow
    else if ← eatKw "TO" then
      if ← eatKw "NEXT" then
        expectKw "ROW"
        skipTo := .toNextRow
      else if ← eatKw "FIRST" then
        skipTo := .toFirst (← parseIdent)
      else if ← eatKw "LAST" then
        skipTo := .toLast (← parseIdent)
  expectKw "PATTERN"
  expectSym "("
  let pattern ← parsePatternAlt
  expectSym ")"
  let within? ← if ← eatKw "WITHIN" then
    expectKw "INTERVAL"
    match ← parseIntervalAfterKw with
    | .interval iv => pure (some iv)
    | _ => pure none
  else pure none
  let mut defines : List (String × Expr) := []
  if ← eatKw "DEFINE" then
    repeat
      let v ← parseIdent
      expectKw "AS"
      let e ← parseExpr
      defines := defines ++ [(v, e)]
      if !(← eatSym ",") then break
  expectSym ")"
  let alias? ← parseOptionalAlias
  pure (.matchRecognize input {
    partitionBy := partBy, orderBy := ordBy, measures,
    rowsPerMatch, afterMatchSkip := skipTo, pattern, within?, defines
  } alias?)

-- ### Windowing TVF Parser

private partial def parseWindowTvf : P Relation := do
  -- Already consumed `TABLE`, now expecting `( TUMBLE|HOP|CUMULATE|SESSION ( ... ) )`
  expectSym "("
  let fnTok ← advance
  let kindName := fnTok.text.toUpper
  expectSym "("
  let mut inputRel : Option Relation := none
  let mut timeCol : String := ""
  let mut partCols : List String := []
  let mut intervals : List (String × IntervalLit) := []
  repeat
    -- Optional named parameter `NAME =>`
    let paramName? ← if (← peek 1).kind == .sym && (← peek 1).text == "=>" then
      let p ← advance
      let _ ← advance -- `=>`
      pure (some p.text.toUpper)
    else pure none
    if ← eatKw "TABLE" then
      let rel ← if ← eatSym "(" then
        let q ← parseQuery
        expectSym ")"
        pure (.derived false q none [])
      else
        let tbl ← parseDottedIdent
        pure (.table tbl none [])
      inputRel := some rel
      -- Flink SESSION TVF allows `TABLE MyTable PARTITION BY (b, a)` without comma!
      if ← eatKw "PARTITION" then
        expectKw "BY"
        if ← eatSym "(" then
          repeat
            partCols := partCols ++ [← parseIdent]
            if !(← eatSym ",") then break
          expectSym ")"
        else
          partCols := partCols ++ [← parseIdent]
    else if ← eatKw "DESCRIPTOR" then
      expectSym "("
      let c ← parseIdent
      expectSym ")"
      timeCol := c
    else if ← eatKw "PARTITION" then
      expectKw "BY"
      if ← eatSym "(" then
        repeat
          partCols := partCols ++ [← parseIdent]
          if !(← eatSym ",") then break
        expectSym ")"
      else
        partCols := partCols ++ [← parseIdent]
    else if ← eatKw "INTERVAL" then
      let e ← parseIntervalAfterKw
      match exprAsInterval? e with
      | some iv => intervals := intervals ++ [(paramName?.getD "", iv)]
      | none => fail "expected valid interval literal in Windowing TVF"
    else
      -- Fallback: bare table name
      let tbl ← parseDottedIdent
      inputRel := some (.table tbl none [])
    if !(← eatSym ",") then break
  expectSym ")" -- close TUMBLE(...)
  expectSym ")" -- close TABLE(...)
  let alias? ← parseOptionalAlias
  let some rel := inputRel | fail s!"missing input TABLE in {kindName} TVF"
  let findNamed (k : String) (fallbackIdx : Nat) : Option IntervalLit :=
    (intervals.find? (·.1 == k)).map (·.2) <|> (intervals[fallbackIdx]?.map (·.2))
  let kind ← match kindName with
    | "TUMBLE" =>
      match findNamed "SIZE" 0 with
      | some sz => pure (.tumble sz)
      | none => fail "TUMBLE requires a size interval"
    | "HOP" =>
      match findNamed "SLIDE" 0, findNamed "SIZE" 1 with
      | some sl, some sz => pure (.hop sl sz)
      | _, _ => fail "HOP requires slide and size intervals"
    | "CUMULATE" =>
      match findNamed "STEP" 0, findNamed "MAXSIZE" 1 <|> findNamed "SIZE" 1 with
      | some st, some mx => pure (.cumulate st mx)
      | _, _ => fail "CUMULATE requires step and max_size intervals"
    | "SESSION" =>
      match findNamed "GAP" 0 with
      | some g => pure (.session g)
      | none => fail "SESSION requires a gap interval"
    | other => fail s!"unknown Windowing TVF '{other}'"
  pure (.windowTvf kind rel timeCol partCols alias?)

-- ### `FROM` / `JOIN` Relation Parser

private partial def parsePrimaryRelation : P Relation := do
  let lateral ← eatKw "LATERAL"
  let rel0 ← (do
    if ← eatKw "TABLE" then
      if (← isSym "(") &&
         ((← isKw "TUMBLE" 1) || (← isKw "HOP" 1) || (← isKw "CUMULATE" 1) || (← isKw "SESSION" 1)) then
        parseWindowTvf
      else
        expectSym "("
        let fnName ← parseIdent
        expectSym "("
        let mut args : List Expr := []
        if !(← isSym ")") then
          repeat
            if (← peek 1).kind == .sym && (← peek 1).text == "=>" then
              let _ ← advance; let _ ← advance
            let arg ← (do
              if ← eatKw "TABLE" then
                let tArg ← if ← eatSym "(" then
                  if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") then
                    let q ← parseQuery; expectSym ")"; pure (.subquery q)
                  else
                    let tbl ← parseDottedIdent; expectSym ")"; pure (.col none tbl)
                else
                  let tbl ← parseDottedIdent; pure (.col none tbl)
                if ← eatKw "PARTITION" then
                  expectKw "BY"
                  if ← eatSym "(" then
                    repeat
                      let _ ← parseIdent
                      if !(← eatSym ",") then break
                    expectSym ")"
                  else let _ ← parseIdent
                if ← eatKw "ORDER" then
                  expectKw "BY"
                  if ← eatSym "(" then
                    let _ ← parseOrderList; expectSym ")"
                  else
                    let _ ← parseOrderList
                pure tArg
              else if ← eatKw "MODEL" then
                let m ← parseDottedIdent; pure (.col none m)
              else if ← eatKw "DESCRIPTOR" then
                expectSym "("
                let mut cols : List Expr := []
                if !(← isSym ")") then
                  repeat
                    cols := cols ++ [.col none (← parseIdent)]
                    if !(← eatSym ",") then break
                expectSym ")"
                pure (.fn "DESCRIPTOR" false cols none [] none)
              else
                parseExpr)
            args := args ++ [arg]
            if !(← eatSym ",") then break
        expectSym ")"
        expectSym ")"
        let alias? ← parseOptionalAlias
        let colAliases ← parseColAliasList
        pure (.tableFunc lateral false fnName args false alias? colAliases)
    else if ← eatKw "UNNEST" then
      expectSym "("
      let mut args : List Expr := []
      repeat
        args := args ++ [← parseExpr]
        if !(← eatSym ",") then break
      expectSym ")"
      let withOrd ← if ← eatKw "WITH" then do expectKw "ORDINALITY"; pure true else pure false
      let alias? ← parseOptionalAlias
      let colAliases ← parseColAliasList
      pure (.tableFunc lateral false "UNNEST" args withOrd alias? colAliases)
    else if ← eatKw "VALUES" then
      let mut rows : List (List Expr) := []
      repeat
        if ← eatSym "(" then
          let mut row : List Expr := []
          if !(← isSym ")") then
            repeat
              row := row ++ [← parseExpr]
              let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
              if !(← eatSym ",") then break
          expectSym ")"
          rows := rows ++ [row]
        else
          rows := rows ++ [[← parseExpr]]
        if !(← eatSym ",") then break
      let alias? ← parseOptionalAlias
      let colAliases ← parseColAliasList
      pure (.derived lateral (.values rows) alias? colAliases)
    else if ← eatSym "(" then
      if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") || (← isKw "FROM") then
        let q ← parseQuery
        expectSym ")"
        let alias? ← parseOptionalAlias
        let colAliases ← parseColAliasList
        pure (.derived lateral q alias? colAliases)
      else
        let savedSt ← get
        let tryRel : Except String (Relation × PState) :=
          (do
            let inner ← parseRelation
            expectSym ")"
            let _ ← parseOptionalAlias
            let _ ← parseColAliasList
            pure inner).run savedSt
        match tryRel with
        | .ok (inner, st') =>
          set st'
          pure inner
        | .error _ =>
          set savedSt
          let q ← parseQuery
          expectSym ")"
          let alias? ← parseOptionalAlias
          let colAliases ← parseColAliasList
          pure (.derived lateral q alias? colAliases)
    else
      let name ← parseDottedIdent
      if ← isSym "(" then
        expectSym "("
        let mut args : List Expr := []
        if !(← isSym ")") then
          repeat
            if (← peek 1).kind == .sym && (← peek 1).text == "=>" then
              let _ ← advance; let _ ← advance
            let arg ← (do
              if ← eatKw "TABLE" then
                let tArg ← if ← eatSym "(" then
                  if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") then
                    let q ← parseQuery; expectSym ")"; pure (.subquery q)
                  else
                    let tbl ← parseDottedIdent; expectSym ")"; pure (.col none tbl)
                else
                  let tbl ← parseDottedIdent; pure (.col none tbl)
                if ← eatKw "PARTITION" then
                  expectKw "BY"
                  if ← eatSym "(" then
                    repeat
                      let _ ← parseIdent
                      if !(← eatSym ",") then break
                    expectSym ")"
                  else let _ ← parseIdent
                if ← eatKw "ORDER" then
                  expectKw "BY"
                  if ← eatSym "(" then
                    let _ ← parseOrderList; expectSym ")"
                  else
                    let _ ← parseOrderList
                pure tArg
              else if ← eatKw "MODEL" then
                let m ← parseDottedIdent; pure (.col none m)
              else if ← eatKw "DESCRIPTOR" then
                expectSym "("
                let mut cols : List Expr := []
                if !(← isSym ")") then
                  repeat
                    cols := cols ++ [.col none (← parseIdent)]
                    if !(← eatSym ",") then break
                expectSym ")"
                pure (.fn "DESCRIPTOR" false cols none [] none)
              else
                parseExpr)
            args := args ++ [arg]
            if !(← eatSym ",") then break
        expectSym ")"
        let withOrd ← if ← eatKw "WITH" then do expectKw "ORDINALITY"; pure true else pure false
        let alias? ← parseOptionalAlias
        let colAliases ← parseColAliasList
        pure (.tableFunc lateral false name args withOrd alias? colAliases)
      else
        let hints ← collectHints
        let alias? ← parseOptionalAlias
        let _ ← parseColAliasList
        pure (.table name alias? hints))
  let mut rel := rel0
  -- Postfix: `MATCH_RECOGNIZE (...)` or Spark `LATERAL VIEW [OUTER] fn(...) [tbl] AS col1, ...`
  repeat
    if ← eatKw "MATCH_RECOGNIZE" then
      rel ← parseMatchRecognize rel
    else if (← isKw "LATERAL") && (← isKw "VIEW" 1) then
      let _ ← advance; let _ ← advance
      let isOuter ← eatKw "OUTER"
      let fnName ← parseIdent
      expectSym "("
      let mut args : List Expr := []
      if !(← isSym ")") then
        repeat
          args := args ++ [← parseExpr]
          if !(← eatSym ",") then break
      expectSym ")"
      let tblAlias? ← if ← isKw "AS" then pure none else some <$> parseIdent
      expectKw "AS"
      let mut colAliases : List String := []
      repeat
        colAliases := colAliases ++ [← parseIdent]
        if !(← eatSym ",") then break
      let tf := Relation.tableFunc true isOuter fnName args false tblAlias? colAliases
      rel := .join (if isOuter then .left else .cross) rel tf none []
    else if (← eatKw "PIVOT") || (← eatKw "UNPIVOT") || (← eatKw "TABLESAMPLE") then
      let _ := (← eatKw "INCLUDE") || (← eatKw "EXCLUDE")
      let _ ← eatKw "NULLS"
      expectSym "("
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      let _ ← parseOptionalAlias
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← parseExpr
    else
      break
  pure rel

private partial def parseRelation : P Relation := do
  let mut lhs ← parsePrimaryRelation
  repeat
    let joinKind? : Option JoinKind ← (do
      let _ ← eatKw "NATURAL"
      if ← eatKw "JOIN" then pure (some .inner)
      else if ← eatKw "INNER" then do expectKw "JOIN"; pure (some .inner)
      else if ← eatKw "CROSS" then do expectKw "JOIN"; pure (some .cross)
      else if ← eatKw "LEFT" then
        if ← eatKw "SEMI" then do expectKw "JOIN"; pure (some .leftSemi)
        else if ← eatKw "ANTI" then do expectKw "JOIN"; pure (some .leftAnti)
        else do let _ ← eatKw "OUTER"; expectKw "JOIN"; pure (some .left)
      else if ← eatKw "RIGHT" then do let _ ← eatKw "OUTER"; expectKw "JOIN"; pure (some .right)
      else if ← eatKw "FULL" then do let _ ← eatKw "OUTER"; expectKw "JOIN"; pure (some .full)
      else pure none)
    match joinKind? with
    | none => break
    | some jk =>
      let rhs ← parsePrimaryRelation
      -- Check for Flink temporal join: `FOR SYSTEM_TIME AS OF <expr>`
      if ← eatKw "FOR" then
        expectKw "SYSTEM_TIME"
        expectKw "AS"
        expectKw "OF"
        let asOf ← parseExpr
        -- Optional alias after `FOR SYSTEM_TIME AS OF` (some Flink queries put alias after)
        let extraAlias? ← parseOptionalAlias
        let on? ← if ← eatKw "ON" then some <$> parseExpr else pure none
        let (bTable, bAlias?) := match rhs with
          | .table n a _ => (n, a <|> extraAlias?)
          | _ => ("__build", extraAlias?)
        lhs := .temporalJoin jk lhs bTable bAlias? asOf on?
      else
        let (on?, usingCols) ← (do
          if ← eatKw "ON" then
            pure (some (← parseExpr), [])
          else if ← eatKw "USING" then
            expectSym "("
            let mut cols : List String := []
            repeat
              cols := cols ++ [← parseIdent]
              if !(← eatSym ",") then break
            expectSym ")"
            pure (none, cols)
          else
            pure (none, []))
        lhs := .join jk lhs rhs on? usingCols
  pure lhs

-- ### Query & SetOp Parser

private partial def parseSelectCore (ctes : List Cte) (recursive : Bool) : P Query := do
  expectKw "SELECT"
  let hints ← collectHints
  let mut distinct := false
  let mut distinctOn : List Expr := []
  if ← eatKw "DISTINCT" then
    distinct := true
    if ← eatKw "ON" then
      expectSym "("
      repeat
        distinctOn := distinctOn ++ [← parseExpr]
        if !(← eatSym ",") then break
      expectSym ")"
  else
    -- Only eat `ALL` quantifier when NOT followed by `,` (so `SELECT all, city` works!)
    if (← isKw "ALL") && !(← isSym "," 1) && !(← isKw "FROM" 1) then
      let _ ← advance
  let mut items : List (Expr × Option String) := []
  repeat
    let e ← parseExpr
    let alias? ← parseOptionalAlias
    items := items ++ [(e, alias?)]
    if !(← eatSym ",") then break
  let mut froms : List Relation := []
  if ← eatKw "FROM" then
    repeat
      froms := froms ++ [← parseRelation]
      if !(← eatSym ",") then break
  let where? ← if ← eatKw "WHERE" then some <$> parseExpr else pure none
  let mut groupBy : List Expr := []
  if ← eatKw "GROUP" then
    expectKw "BY"
    repeat
      if (← isKw "GROUPING") && (← isKw "SETS" 1) then
        let _ ← advance; let _ ← advance
        expectSym "("
        let mut sets : List Expr := []
        if !(← isSym ")") then
          repeat
            if (← isKw "GROUPING") && (← isKw "SETS" 1) then
              let _ ← advance; let _ ← advance
              expectSym "("
              let mut nested : List Expr := []
              if !(← isSym ")") then
                repeat
                  nested := nested ++ [← parseExpr]
                  if !(← eatSym ",") then break
              expectSym ")"
              sets := sets ++ [.fn "GROUPING SETS" false nested none [] none]
            else
              sets := sets ++ [← parseExpr]
            if !(← eatSym ",") then break
        expectSym ")"
        groupBy := groupBy ++ [.fn "GROUPING SETS" false sets none [] none]
      else
        groupBy := groupBy ++ [← parseExpr]
      if !(← eatSym ",") then
        if !((← isKw "GROUPING") && (← isKw "SETS" 1)) then break
    -- Spark `GROUP BY a, b WITH CUBE` / `WITH ROLLUP`
    if ← eatKw "WITH" then
      if ← eatKw "CUBE" then
        groupBy := [.fn "CUBE" false groupBy none [] none]
      else if ← eatKw "ROLLUP" then
        groupBy := [.fn "ROLLUP" false groupBy none [] none]
  let having? ← if ← eatKw "HAVING" then some <$> parseExpr else pure none
  let mut windows : List NamedWindow := []
  if ← eatKw "WINDOW" then
    repeat
      let wName ← parseIdent
      expectKw "AS"
      let spec ← parseWindowOver
      windows := windows ++ [{ name := wName, spec }]
      if !(← eatSym ",") then break
  let qualify? ← if ← eatKw "QUALIFY" then some <$> parseExpr else pure none
  let mut orderBy : List OrderItem := []
  if ← eatKw "ORDER" then
    expectKw "BY"
    orderBy ← parseOrderList
  -- Spark `DISTRIBUTE BY` / `CLUSTER BY` / `SORT BY`
  repeat
    if (← eatKw "SORT") || (← eatKw "DISTRIBUTE") || (← eatKw "CLUSTER") then
      expectKw "BY"
      let extra ← parseOrderList
      if orderBy.isEmpty then orderBy := extra
    else break
  let mut limit? : Option Expr := none
  if ← eatKw "LIMIT" then
    limit? := some (← parseExpr)
  let mut offset? : Option Expr := none
  if ← eatKw "OFFSET" then
    let e ← parseExpr
    let _ := (← eatKw "ROWS") || (← eatKw "ROW")
    offset? := some e
  if ← eatKw "FETCH" then
    let _ := (← eatKw "FIRST") || (← eatKw "NEXT")
    let n ← parseExpr
    let _ := (← eatKw "ROWS") || (← eatKw "ROW")
    let _ ← eatKw "ONLY"
    limit? := some n
  if offset?.isNone && (← eatKw "OFFSET") then
    let e ← parseExpr
    let _ := (← eatKw "ROWS") || (← eatKw "ROW")
    offset? := some e
  pure (.select ctes recursive hints distinct distinctOn items froms
                where? groupBy having? qualify? windows orderBy limit? offset?)

private partial def parseQuery : P Query := do
  let mut ctes : List Cte := []
  let mut recursive := false
  if ← eatKw "WITH" then
    recursive ← eatKw "RECURSIVE"
    repeat
      let name ← parseIdent
      let colNames ← parseColAliasList
      expectKw "AS"
      expectSym "("
      let q ← parseQuery
      expectSym ")"
      ctes := ctes ++ [{ name, colNames, query := q }]
      if !(← eatSym ",") then break
  let lhs0 ← (do
    if ← eatKw "VALUES" then
      let mut rows : List (List Expr) := []
      repeat
        if ← eatSym "(" then
          let mut row : List Expr := []
          if !(← isSym ")") then
            repeat
              row := row ++ [← parseExpr]
              let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
              if !(← eatSym ",") then break
          expectSym ")"
          rows := rows ++ [row]
        else
          rows := rows ++ [[← parseExpr]]
        if !(← eatSym ",") then break
      if ← eatKw "AS" then
        let _ ← if ← isSym "(" then pure none else some <$> parseIdent
        let _ ← parseColAliasList
      else
        let _ ← parseOptionalAlias
        let _ ← parseColAliasList
      pure (.values rows)
    else if ← eatKw "FROM" then
      -- Spark / Hive `FROM rel SELECT ...` or `FROM rel MAP/REDUCE ...` syntax
      let mut froms : List Relation := []
      repeat
        froms := froms ++ [← parseRelation]
        if !(← eatSym ",") then break
      if (← isKw "MAP") || (← isKw "REDUCE") then
        let mut depth : Nat := 0
        while (← peek).kind != .eof do
          if depth == 0 && ((← isSym ";") || (← isSym ")")) then break
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
        pure (.select ctes recursive [] false [] [(.star none, none)] froms none [] none none [] [] none none)
      else
        let q ← parseSelectCore ctes recursive
        match q with
        | .select c r h d do_ its _ w gb hv ql ws ob lm of_ =>
          pure (.select c r h d do_ its froms w gb hv ql ws ob lm of_)
        | other => pure other
    else if ← eatKw "TABLE" then
      let tbl ← parseDottedIdent
      pure (.select ctes recursive [] false [] [(.star none, none)] [.table tbl none []] none [] none none [] [] none none)
    else if ← eatSym "(" then
      let inner ← parseQuery
      expectSym ")"
      pure inner
    else
      parseSelectCore ctes recursive)
  let mut lhs := lhs0
  repeat
    let setOp? : Option SetOp ← (do
      if ← eatKw "UNION" then
        if ← eatKw "ALL" then pure (some .unionAll)
        else do let _ ← eatKw "DISTINCT"; pure (some .union)
      else if ← eatKw "INTERSECT" then
        if ← eatKw "ALL" then pure (some .intersectAll)
        else do let _ ← eatKw "DISTINCT"; pure (some .intersect)
      else if (← eatKw "EXCEPT") || (← eatKw "MINUS") then
        if ← eatKw "ALL" then pure (some .exceptAll)
        else do let _ ← eatKw "DISTINCT"; pure (some .except)
      else pure none)
    match setOp? with
    | none => break
    | some op =>
      let rhs ← (do
        if ← eatSym "(" then
          let inner ← parseQuery
          expectSym ")"
          pure inner
        else if ← eatKw "TABLE" then
          let tbl ← parseDottedIdent
          pure (.select [] false [] false [] [(.star none, none)] [.table tbl none []] none [] none none [] [] none none)
        else if ← eatKw "VALUES" then
          let mut rows : List (List Expr) := []
          repeat
            if ← eatSym "(" then
              let mut row : List Expr := []
              if !(← isSym ")") then
                repeat
                  row := row ++ [← parseExpr]
                  if !(← eatSym ",") then break
              expectSym ")"
              rows := rows ++ [row]
            else
              rows := rows ++ [[← parseExpr]]
            if !(← eatSym ",") then break
          pure (.values rows)
        else
          parseSelectCore [] false)
      lhs := .setOp op lhs rhs [] none none
  -- Trailing ORDER BY / LIMIT / OFFSET on set operations
  match lhs with
  | .setOp op l r [] none none =>
    let orderBy ← if ← eatKw "ORDER" then do expectKw "BY"; parseOrderList else pure []
    let limit? ← if ← eatKw "LIMIT" then some <$> parseExpr else pure none
    let offset? ← if ← eatKw "OFFSET" then some <$> parseExpr else pure none
    if !orderBy.isEmpty || limit?.isSome || offset?.isSome then
      pure (.setOp op l r orderBy limit? offset?)
    else pure lhs
  | _ => pure lhs

end

/-! ## DDL & Multi-Statement Script Parser -/

private def parseKeyValOptions : P (List (String × String)) := do
  expectSym "("
  let mut opts : List (String × String) := []
  if !(← isSym ")") then
    repeat
      let kTok ← advance
      let k := kTok.text
      let _ ← eatSym "="
      let vTok ← advance
      let v := vTok.text
      opts := opts ++ [(k, v)]
      if !(← eatSym ",") then break
  expectSym ")"
  pure opts

private def parseCreateTable (temporary orReplace : Bool) : P Stmt := do
  let ifNotExists ← if ← eatKw "IF" then do expectKw "NOT"; expectKw "EXISTS"; pure true else pure false
  let name ← parseDottedIdent
  let mut columns : List ColumnDef := []
  let mut watermark? : Option WatermarkDef := none
  let mut primaryKey : List String := []
  let mut pkNotEnforced := false
  if ← eatSym "(" then
    if !(← isSym ")") then
      repeat
        if ← eatKw "WATERMARK" then
          if ← eatKw "FOR" then
            let col ← parseIdent
            expectKw "AS"
            let expr ← parseExpr
            watermark? := some { column := col, expr }
          else
            -- Spark 3.5+ Structured Streaming SQL: `WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
            let col ← parseIdent
            expectKw "DELAY"
            expectKw "OF"
            let delay ← parseExpr
            watermark? := some { column := col, expr := .binOp "-" (.col none col) delay }
        else if ← eatKw "PRIMARY" then
          expectKw "KEY"
          expectSym "("
          repeat
            primaryKey := primaryKey ++ [← parseIdent]
            if !(← eatSym ",") then break
          expectSym ")"
          if ← eatKw "NOT" then
            expectKw "ENFORCED"
            pkNotEnforced := true
        else if ← eatKw "CONSTRAINT" then
          let _ ← parseIdent
          expectKw "PRIMARY"
          expectKw "KEY"
          expectSym "("
          repeat
            primaryKey := primaryKey ++ [← parseIdent]
            if !(← eatSym ",") then break
          expectSym ")"
          if ← eatKw "NOT" then
            expectKw "ENFORCED"
            pkNotEnforced := true
        else
          let colName ← parseIdent
          if ← eatKw "AS" then
            let expr ← parseExpr
            columns := columns ++ [.computed colName expr]
          else
            let ty ← parseSqlType
            let mut notNull := false
            if ← eatKw "NOT" then
              expectKw "NULL"
              notNull := true
            if ← eatKw "METADATA" then
              let fromKey? ← if ← eatKw "FROM" then
                let s ← advance; pure (some s.text)
              else pure none
              let isVirtual ← eatKw "VIRTUAL"
              columns := columns ++ [.metadata colName ty fromKey? isVirtual]
            else
              -- Inline PRIMARY KEY
              if ← eatKw "PRIMARY" then
                expectKw "KEY"
                primaryKey := primaryKey ++ [colName]
                if ← eatKw "NOT" then
                  expectKw "ENFORCED"
                  pkNotEnforced := true
              if ← eatKw "DEFAULT" then
                let _ ← parseExpr
              if ← eatKw "COMMENT" then
                let _ ← advance
              columns := columns ++ [.physical colName ty notNull]
        if !(← eatSym ",") then break
    expectSym ")"
  let mut usingFormat? : Option String := none
  let mut partitionBy : List String := []
  let mut withOptions : List (String × String) := []
  let mut tblProperties : List (String × String) := []
  let mut asQuery? : Option Query := none
  repeat
    if ← eatKw "USING" then
      usingFormat? := some (← parseDottedIdent)
    else if ← eatKw "OPTIONS" then
      expectSym "("
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if ← eatKw "CLUSTERED" then
      expectKw "BY"
      expectSym "("
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      if ← eatKw "SORTED" then
        expectKw "BY"
        expectSym "("
        let mut d2 : Nat := 1
        while d2 > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then d2 := d2 + 1
          else if tk.kind == .sym && tk.text == ")" then d2 := d2 - 1
      if ← eatKw "INTO" then
        let _ ← advance
        let _ ← eatKw "BUCKETS"
    else if ← eatKw "LIKE" then
      let _ ← parseDottedIdent
    else if ← eatKw "PARTITIONED" then
      expectKw "BY"
      expectSym "("
      repeat
        let c ← parseIdent
        -- Spark allows `PARTITIONED BY (dt STRING)`
        if !(← isSym ",") && !(← isSym ")") then
          let _ ← parseSqlType
        partitionBy := partitionBy ++ [c]
        if !(← eatSym ",") then break
      expectSym ")"
    else if ← eatKw "WITH" then
      withOptions ← parseKeyValOptions
    else if ← eatKw "TBLPROPERTIES" then
      tblProperties ← parseKeyValOptions
    else if ← eatKw "COMMENT" then
      let _ ← advance
    else if ← eatKw "LOCATION" then
      let _ ← advance
    else if ← eatKw "AS" then
      asQuery? := some (← parseQuery)
      break
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← parseExpr
    else
      break
  pure (.createTable {
    temporary, orReplace, ifNotExists, name, columns, watermark?,
    primaryKey, pkNotEnforced, partitionBy, usingFormat?, withOptions, tblProperties, asQuery?
  })

private def parseCreateView (temporary orReplace : Bool) : P Stmt := do
  let ifNotExists ← if ← eatKw "IF" then do expectKw "NOT"; expectKw "EXISTS"; pure true else pure false
  let name ← parseDottedIdent
  let mut colNames : List String := []
  if ← eatSym "(" then
    if !(← isSym ")") then
      repeat
        let c ← parseIdent
        -- Spark allows typed view columns `CREATE TEMP VIEW v(a INT COMMENT '...') USING parquet`
        if !(← isSym ",") && !(← isSym ")") then
          if ← eatKw "COMMENT" then let _ ← advance
          else
            let _ ← parseSqlType
            if ← eatKw "COMMENT" then let _ ← advance
        colNames := colNames ++ [c]
        if !(← eatSym ",") then break
    expectSym ")"
  if ← eatKw "TBLPROPERTIES" then
    let _ ← parseKeyValOptions
  if ← eatKw "COMMENT" then
    let _ ← advance
  if ← eatKw "USING" then
    let _ ← parseDottedIdent
    if ← eatKw "OPTIONS" then
      expectSym "("
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    pure (.createView { temporary, orReplace, ifNotExists, name, colNames, query := .values [] })
  else
    expectKw "AS"
    let query ← parseQuery
    pure (.createView { temporary, orReplace, ifNotExists, name, colNames, query })

private def parseStmt : P Stmt := do
  if ← eatKw "SET" then
    if (← isKw "TIME") && (← isKw "ZONE" 1) then
      let _ ← advance; let _ ← advance
      let mut valParts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let vt ← advance
        valParts := valParts ++ [vt.text]
      return .setOption "TIME ZONE" (String.intercalate " " valParts)
    let key ← if (← peek).kind == .str then do let t ← advance; pure t.text
      else
        let mut k ← parseDottedIdent
        if ← eatSym ":" then
          k := k ++ ":" ++ (← parseDottedIdent)
        pure k
    let val ← if ← eatSym "=" then
      let mut valParts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let vt ← advance
        valParts := valParts ++ [vt.text]
      pure (String.intercalate " " valParts)
    else pure ""
    pure (.setOption key val)
  else if ← eatKw "CREATE" then
    let orReplace ← if ← eatKw "OR" then do expectKw "REPLACE"; pure true else pure false
    let _ ← eatKw "GLOBAL"
    let temporary := (← eatKw "TEMPORARY") || (← eatKw "TEMP")
    if ← eatKw "TABLE" then
      parseCreateTable temporary orReplace
    else if ← eatKw "VIEW" then
      parseCreateView temporary orReplace
    else if (← eatKw "DATABASE") || (← eatKw "SCHEMA") || (← eatKw "FUNCTION") then
      let mut parts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let tk ← advance
        parts := parts ++ [tk.text]
      pure (.comment ("CREATE " ++ String.intercalate " " parts))
    else
      fail "expected TABLE or VIEW after CREATE"
  else if ← eatKw "INSERT" then
    let overwrite ← if ← eatKw "OVERWRITE" then pure true
      else do expectKw "INTO"; pure false
    let _ ← eatKw "TABLE"
    let target ← parseDottedIdent
    let mut partSpec : List (String × Option Expr) := []
    if ← eatKw "PARTITION" then
      expectSym "("
      repeat
        let k ← parseIdent
        let v? ← if ← eatSym "=" then some <$> parseExpr else pure none
        partSpec := partSpec ++ [(k, v?)]
        if !(← eatSym ",") then break
      expectSym ")"
    let targetCols ← parseColAliasList
    let query ← parseQuery
    -- Flink 2.x FLIP-480: `ON CONFLICT DO DEDUPLICATE | NOTHING | ERROR`
    let onConflict? ← if ← eatKw "ON" then
      expectKw "CONFLICT"
      expectKw "DO"
      let act ← advance
      pure (some act.text.toUpper)
    else pure none
    pure (.insertInto { overwrite, target, partitionSpec := partSpec, targetCols, query, onConflict? })
  else if (← isKw "DROP") || (← isKw "ALTER") || (← isKw "SHOW") || (← isKw "DESCRIBE") ||
          (← isKw "DESC") || (← isKw "EXPLAIN") || (← isKw "USE") || (← isKw "RESET") ||
          (← isKw "CACHE") || (← isKw "UNCACHE") || (← isKw "ANALYZE") || (← isKw "REFRESH") ||
          (← isKw "TRUNCATE") || (← isKw "DELETE") || (← isKw "UPDATE") || (← isKw "MERGE") ||
          (← isKw "LOAD") || (← isKw "ADD") || (← isKw "MSCK") || (← isKw "CLEAR") ||
          (← isKw "COMMENT") || (← isKw "REPLACE") || (← isKw "REPAIR") || (← isKw "MAP") ||
          (← isKw "REDUCE") then
    let mut parts : List String := []
    while !(← isSym ";") && (← peek).kind != .eof do
      let tk ← advance
      parts := parts ++ [tk.text]
    pure (.comment (String.intercalate " " parts))
  else if ← isKw "WITH" then
    -- Handle `WITH cte AS (...) INSERT INTO ...` as well as normal `WITH cte AS (...) SELECT ...`
    let savedIdx := (← get).idx
    let _ ← eatKw "WITH"
    let rec ← eatKw "RECURSIVE"
    let mut ctes : List Cte := []
    repeat
      let name ← parseIdent
      let colNames ← parseColAliasList
      expectKw "AS"
      expectSym "("
      let q ← parseQuery
      expectSym ")"
      ctes := ctes ++ [{ name, colNames, query := q }]
      if !(← eatSym ",") then break
    if ← eatKw "INSERT" then
      let overwrite ← if ← eatKw "OVERWRITE" then pure true
        else do expectKw "INTO"; pure false
      let _ ← eatKw "TABLE"
      let target ← parseDottedIdent
      let targetCols ← parseColAliasList
      let q ← parseQuery
      let qWithCtes := match q with
        | .select _ _ h d do_ its fs w gb hv ql ws ob lm of_ =>
          Query.select ctes rec h d do_ its fs w gb hv ql ws ob lm of_
        | other => other
      pure (.insertInto { overwrite, target, targetCols, query := qWithCtes })
    else
      modify fun st => { st with idx := savedIdx }
      .query <$> parseQuery
  else
    .query <$> parseQuery

private partial def parseScriptLoop (acc : Script) : P Script := do
  while ← eatSym ";" do pure ()
  if (← peek).kind == .eof then
    return acc
  let stmt ← parseStmt
  let _ ← eatSym ";"
  parseScriptLoop (acc ++ [stmt])

/-! ## Public Entrypoints -/

/-- Parse a multi-statement SQL script in the given dialect. -/
def parseStreamSql (dialect : Dialect) (src : String) : Except String Script := do
  let toks ← tokenize src
  let (script, _) ← (parseScriptLoop []).run { toks, idx := 0, dialect }
  pure script

/-- Parse a Flink SQL script (single query or multi-statement DDL + DML pipeline). -/
def parseFlinkSql (src : String) : Except String Script :=
  parseStreamSql .flink src

/-- Parse a Spark SQL script (single query or multi-statement DDL + DML pipeline). -/
def parseSparkSql (src : String) : Except String Script :=
  parseStreamSql .spark src

/-- Parse a single SQL query in the given dialect. -/
def parseQuerySql (dialect : Dialect) (src : String) : Except String Query := do
  let toks ← tokenize src
  let (q, st) ← parseQuery.run { toks, idx := 0, dialect }
  let next := st.toks.getD st.idx { kind := .eof, text := "", pos := 0 }
  if next.kind != .eof && !(next.kind == .sym && next.text == ";") then
    throw s!"unexpected trailing token '{next.text}' at pos {next.pos}"
  pure q

end CypherLean.StreamSql.Parser
