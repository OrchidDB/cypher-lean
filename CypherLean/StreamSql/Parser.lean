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
set_option maxRecDepth 2000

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

private partial def skipBlockComment (cs : Array Char) (i : Nat) : Except String Nat := do
  if i + 1 >= cs.size then throw "unterminated /* block comment"
  if cs[i]! == '*' && cs[i + 1]! == '/' then
    pure (i + 2)
  else
    skipBlockComment cs (i + 1)

private partial def scanHint (cs : Array Char) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  if i + 1 >= cs.size then throw "unterminated /*+ hint comment"
  if cs[i]! == '*' && cs[i + 1]! == '/' then
    pure (String.mk acc.reverse |>.trim, i + 2)
  else
    scanHint cs (i + 1) (cs[i]! :: acc)

private partial def scanString (backslashEscape : Bool) (cs : Array Char) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  if i >= cs.size then throw "unterminated string literal"
  let c := cs[i]!
  if c == '\'' then
    if i + 1 < cs.size && cs[i + 1]! == '\'' then
      scanString backslashEscape cs (i + 2) ('\'' :: acc)
    else
      pure (String.mk acc.reverse, i + 1)
  else if (backslashEscape || (i + 2 < cs.size && cs[i + 1]! == '\'' && cs[i + 2]!.isAlpha)) &&
          c == '\\' && i + 1 < cs.size && (cs[i + 1]! == '\\' || cs[i + 1]! == '\'') then
    scanString backslashEscape cs (i + 2) (cs[i + 1]! :: acc)
  else
    scanString backslashEscape cs (i + 1) (c :: acc)

private partial def scanQuotedIdent (cs : Array Char) (quote : Char) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  if i >= cs.size then throw s!"unterminated {quote} quoted identifier"
  let c := cs[i]!
  if c == '\\' && i + 1 < cs.size && (cs[i + 1]! == '\\' || cs[i + 1]! == quote) then
    scanQuotedIdent cs quote (i + 2) (cs[i + 1]! :: acc)
  else if c == quote then
    if i + 1 < cs.size && cs[i + 1]! == quote then
      scanQuotedIdent cs quote (i + 2) (quote :: acc)
    else
      pure (String.mk acc.reverse, i + 1)
  else
    scanQuotedIdent cs quote (i + 1) (c :: acc)

private partial def scanTripleString (cs : Array Char) (q : Char) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  if i + 2 >= cs.size then throw "unterminated triple-quoted string"
  if cs[i]! == q && cs[i + 1]! == q && cs[i + 2]! == q then
    pure (String.mk acc.reverse, i + 3)
  else if cs[i]! == '\\' && i + 1 < cs.size then
    scanTripleString cs q (i + 2) (cs[i + 1]! :: acc)
  else
    scanTripleString cs q (i + 1) (cs[i]! :: acc)

private partial def scanDollarString (cs : Array Char) (tag : String) (i : Nat) (acc : List Char) :
    Except String (String × Nat) := do
  let delim := "$" ++ tag ++ "$"
  let dlen := delim.length
  if i + dlen > cs.size then throw "unterminated dollar-quoted string"
  let slice := String.mk (cs.extract i (i + dlen)).toList
  if slice == delim then
    pure (String.mk acc.reverse, i + dlen)
  else
    scanDollarString cs tag (i + 1) (cs[i]! :: acc)

private partial def tokenizeLoop (hashComments backslashEscape : Bool) (cs : Array Char) (i : Nat) (acc : Array Tok) :
    Except String (Array Tok) := do
  if i >= cs.size then
    return acc.push { kind := .eof, text := "", pos := i }
  let c := cs[i]!
  if c.isWhitespace then
    tokenizeLoop hashComments backslashEscape cs (i + 1) acc
  else if c == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
    let mut j := i + 2
    while j < cs.size && cs[j]! != '\n' do j := j + 1
    tokenizeLoop hashComments backslashEscape cs j acc
  else if c == '#' && (i + 1 >= cs.size || (cs[i + 1]! != '>' && !cs[i + 1]!.isDigit && (hashComments || i == 0 || cs[i - 1]! == '\n' || !isIdentStart cs[i + 1]!))) then
    let mut j := i + 1
    while j < cs.size && cs[j]! != '\n' do j := j + 1
    tokenizeLoop hashComments backslashEscape cs j acc
  else if c == '@' && i + 1 < cs.size && cs[i + 1]! == '{' then
    -- GoogleSQL query hint `@{ key = val, ... }`
    let mut j := i + 2
    let mut depth : Nat := 1
    while j < cs.size && depth > 0 do
      if cs[j]! == '{' then depth := depth + 1
      else if cs[j]! == '}' then depth := depth - 1
      j := j + 1
    tokenizeLoop hashComments backslashEscape cs j acc
  else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '*' then
    if i + 2 < cs.size && cs[i + 2]! == '+' then
      let (body, next) ← scanHint cs (i + 3) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .hint, text := body, pos := i })
    else
      let next ← skipBlockComment cs (i + 2)
      tokenizeLoop hashComments backslashEscape cs next acc
  else if c == '\'' && i + 2 < cs.size && cs[i + 1]! == '\'' && cs[i + 2]! == '\'' &&
          !(i + 3 < cs.size && cs[i + 3]! == '\'' && (i + 4 >= cs.size || cs[i + 4]! != '\'')) then
    let (s, next) ← scanTripleString cs '\'' (i + 3) []
    tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
  else if c == '"' && i + 2 < cs.size && cs[i + 1]! == '"' && cs[i + 2]! == '"' then
    let (s, next) ← scanTripleString cs '"' (i + 3) []
    tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
  else if c == '\'' then
    let (s, next) ← scanString backslashEscape cs (i + 1) []
    -- Optional Teradata hex string suffix `'4D4D'XC` / `'01'XB`
    let next' := if next + 1 < cs.size && (cs[next]! == 'X' || cs[next]! == 'x') &&
                    (cs[next + 1]! == 'C' || cs[next + 1]! == 'c' || cs[next + 1]! == 'B' || cs[next + 1]! == 'b') then
        next + 2
      else next
    tokenizeLoop hashComments backslashEscape cs next' (acc.push { kind := .str, text := s, pos := i })
  else if (c == 'U' || c == 'u') && i + 2 < cs.size && cs[i + 1]! == '&' && (cs[i + 2]! == '\'' || cs[i + 2]! == '"') then
    if cs[i + 2]! == '\'' then
      let (s, next) ← scanString backslashEscape cs (i + 3) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
    else
      let (s, next) ← scanQuotedIdent cs '"' (i + 3) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .qident, text := s, pos := i })
  else if c == '`' || c == '"' then
    match scanQuotedIdent cs c (i + 1) [] with
    | .ok (s, next) => tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .qident, text := s, pos := i })
    | .error _ =>
      if c == '"' then tokenizeLoop hashComments backslashEscape cs (i + 1) (acc.push { kind := .sym, text := "\"", pos := i })
      else throw s!"unterminated {c} quoted identifier"
  else if (c == 'X' || c == 'x' || c == 'R' || c == 'r' || c == 'B' || c == 'b' || c == 'E' || c == 'e' || c == 'N' || c == 'n') &&
          i + 1 < cs.size && (cs[i + 1]! == '\'' || cs[i + 1]! == '"') then
    let q := cs[i + 1]!
    -- Guard `B''''` / `B""""` (empty byte literal with escaped quote, NOT triple quote!)
    let isFourQuotes := i + 4 < cs.size && cs[i + 2]! == q && cs[i + 3]! == q && cs[i + 4]! == q && (i + 5 >= cs.size || cs[i + 5]! != q)
    if !isFourQuotes && i + 3 < cs.size && cs[i + 2]! == q && cs[i + 3]! == q then
      let (s, next) ← scanTripleString cs q (i + 4) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
    else if q == '\'' then
      let esc := (c == 'E' || c == 'e') || backslashEscape
      let (s, next) ← scanString esc cs (i + 2) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
    else
      if c == 'R' || c == 'r' then
        -- Raw double-quoted string `r"\\foo.bar\"` (no backslash escaping)
        let mut j := i + 2
        while j < cs.size && cs[j]! != '"' do j := j + 1
        let s := String.mk (cs.extract (i + 2) j).toList
        let next := if j < cs.size then j + 1 else j
        tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
      else
        let (s, next) ← scanQuotedIdent cs '"' (i + 2) []
        tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
  else if ((c == 'R' || c == 'r') && i + 2 < cs.size && (cs[i + 1]! == 'B' || cs[i + 1]! == 'b') ||
           (c == 'B' || c == 'b') && i + 2 < cs.size && (cs[i + 1]! == 'R' || cs[i + 1]! == 'r')) &&
          (cs[i + 2]! == '\'' || cs[i + 2]! == '"') then
    let q := cs[i + 2]!
    if i + 4 < cs.size && cs[i + 3]! == q && cs[i + 4]! == q then
      let (s, next) ← scanTripleString cs q (i + 5) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
    else if q == '\'' then
      let (s, next) ← scanString backslashEscape cs (i + 3) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
    else
      let (s, next) ← scanQuotedIdent cs '"' (i + 3) []
      tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
  else if c == '$' && i + 1 < cs.size && cs[i + 1]! == '$' then
    let (s, next) ← scanDollarString cs "" (i + 2) []
    tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
  else if c == '$' && i + 2 < cs.size && !cs[i + 1]!.isWhitespace && cs[i + 1]! != '$' then
    let mut j := i + 1
    while j < cs.size && !cs[j]!.isWhitespace && cs[j]! != '$' && cs[j]! != '(' && cs[j]! != ')' && cs[j]! != ',' && cs[j]! != ';' do j := j + 1
    if j < cs.size && cs[j]! == '$' then
      let tag := String.mk (cs.extract (i + 1) j).toList
      match scanDollarString cs tag (j + 1) [] with
      | .ok (s, next) =>
        tokenizeLoop hashComments backslashEscape cs next (acc.push { kind := .str, text := s, pos := i })
      | .error _ =>
        -- ClickHouse identifier like `$é$` (no closing delimiter)
        let text := String.mk (cs.extract i (j + 1)).toList
        tokenizeLoop hashComments backslashEscape cs (j + 1) (acc.push { kind := .word, text, pos := i })
    else
      tokenizeLoop hashComments backslashEscape cs (i + 1) (acc.push { kind := .sym, text := "$", pos := i })
  else if c == '0' && i + 1 < cs.size && (cs[i + 1]! == 'x' || cs[i + 1]! == 'X' || cs[i + 1]! == 'b' || cs[i + 1]! == 'B') then
    let mut j := i + 2
    while j < cs.size && (cs[j]!.isDigit || ('a' ≤ cs[j]! && cs[j]! ≤ 'f') || ('A' ≤ cs[j]! && cs[j]! ≤ 'F') || cs[j]! == '_') do
      j := j + 1
    let text := String.mk (cs.extract i j).toList
    tokenizeLoop hashComments backslashEscape cs j (acc.push { kind := .intLit, text, pos := i })
  else if c.isDigit || (c == '.' && i + 1 < cs.size && cs[i + 1]!.isDigit) then
    let mut j := i
    let mut isReal := false
    if c == '.' then
      isReal := true
      j := i + 1
      while j < cs.size && (cs[j]!.isDigit || cs[j]! == '_') do j := j + 1
    else
      while j < cs.size && (cs[j]!.isDigit || cs[j]! == '_') do j := j + 1
      if j < cs.size && cs[j]! == '.' && (j + 1 >= cs.size || cs[j + 1]!.isDigit || !isIdentStart cs[j + 1]!) then
        isReal := true
        j := j + 1
        while j < cs.size && (cs[j]!.isDigit || cs[j]! == '_') do j := j + 1
    if j < cs.size && (cs[j]! == 'e' || cs[j]! == 'E') then
      isReal := true
      j := j + 1
      if j < cs.size && (cs[j]! == '+' || cs[j]! == '-') then j := j + 1
      while j < cs.size && (cs[j]!.isDigit || cs[j]! == '_') do j := j + 1
    let text := String.mk (cs.extract i j).toList
    -- Consume optional Spark numeric literal suffix: L, S, Y, D, F, BD
    let jEnd := if j + 1 < cs.size && (cs[j]! == 'B' || cs[j]! == 'b') && (cs[j + 1]! == 'D' || cs[j + 1]! == 'd') then
        j + 2
      else if j < cs.size && ['L', 'l', 'S', 's', 'Y', 'y', 'D', 'd', 'F', 'f'].contains cs[j]! &&
              (j + 1 >= cs.size || !isIdentCont cs[j + 1]!) then
        j + 1
      else j
    let isReal' := isReal || (jEnd > j && ['D', 'd', 'F', 'f', 'B', 'b'].contains cs[j]!)
    tokenizeLoop hashComments backslashEscape cs jEnd (acc.push { kind := if isReal' then .realLit else .intLit, text, pos := i })
  else if isIdentStart c then
    let mut j := i + 1
    while j < cs.size && isIdentCont cs[j]! do j := j + 1
    let text := String.mk (cs.extract i j).toList
    tokenizeLoop hashComments backslashEscape cs j (acc.push { kind := .word, text, pos := i })
  else
    let two := if i + 1 < cs.size then String.mk [c, cs[i + 1]!] else ""
    let three := if i + 2 < cs.size then String.mk [c, cs[i + 1]!, cs[i + 2]!] else ""
    let four := if i + 3 < cs.size then String.mk [c, cs[i + 1]!, cs[i + 2]!, cs[i + 3]!] else ""
    let five := if i + 4 < cs.size then String.mk [c, cs[i + 1]!, cs[i + 2]!, cs[i + 3]!, cs[i + 4]!] else ""
    if five == "<<->>" then
      tokenizeLoop hashComments backslashEscape cs (i + 5) (acc.push { kind := .sym, text := five, pos := i })
    else if four == "!~~*" then
      tokenizeLoop hashComments backslashEscape cs (i + 4) (acc.push { kind := .sym, text := four, pos := i })
    else if three == "->>" || three == "<=>" || three == "#>>" || three == "!~*" || three == "!~~" || three == "||/" || three == "~~*" || three == "-|-" || three == "<->" then
      tokenizeLoop hashComments backslashEscape cs (i + 3) (acc.push { kind := .sym, text := three, pos := i })
    else if two == "<>" || two == "!=" || two == "<=" || two == ">=" || two == "==" ||
            two == "||" || two == "::" || two == "=>" || two == "->" || two == "//" ||
            two == ":=" || two == "^@" || two == "#>" || two == "@>" || two == "<@" ||
            two == "~*" || two == "!~" || two == "@@" || two == "<<" || two == ">>" ||
            two == "&&" || two == "~~" || two == "|/" || two == "?|" || two == "?&" || two == "@?" || two == "^=" then
      tokenizeLoop hashComments backslashEscape cs (i + 2) (acc.push { kind := .sym, text := two, pos := i })
    else
      tokenizeLoop hashComments backslashEscape cs (i + 1) (acc.push { kind := .sym, text := c.toString, pos := i })

private def tokenize (src : String) (dialect : Dialect := .flink) : Except String (Array Tok) :=
  let hashComments := dialect == .bigquery || dialect == .clickhouse
  let backslashEscape := dialect == .mysql || dialect == .spark || dialect == .sparkStreaming ||
    dialect == .databricks || dialect == .bigquery || dialect == .snowflake ||
    dialect == .clickhouse || dialect == .duckdb || dialect == .doris || dialect == .starrocks
  tokenizeLoop hashComments backslashEscape src.toList.toArray 0 #[]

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

private def PState.peek (st : PState) (off : Nat := 0) : Tok :=
  st.toks.getD (st.idx + off) { kind := .eof, text := "", pos := 0 }

private def PState.isKw (st : PState) (kw : String) (off : Nat := 0) : Bool :=
  let t := st.peek off
  t.kind == .word && t.text.toUpper == kw

private def PState.isSym (st : PState) (s : String) (off : Nat := 0) : Bool :=
  let t := st.peek off
  t.kind == .sym && t.text == s

private def PState.isAnyKw (st : PState) (kws : List String) (off : Nat := 0) : Bool :=
  let t := st.peek off
  t.kind == .word && kws.contains t.text.toUpper

private def PState.isAnySym (st : PState) (syms : List String) (off : Nat := 0) : Bool :=
  let t := st.peek off
  t.kind == .sym && syms.contains t.text

@[noinline] private def peek (off : Nat := 0) : P Tok := do
  return (← get).peek off

@[noinline] private def advance : P Tok := do
  let t ← peek
  modify fun st => { st with idx := st.idx + 1 }
  pure t

@[noinline] private def fail (msg : String) : P α := do
  let t ← peek
  throw s!"parse error at pos {t.pos} (near '{t.text}'): {msg}"

@[noinline] private def isKw (kw : String) (off : Nat := 0) : P Bool := do
  return (← get).isKw kw off

@[noinline] private def isSym (s : String) (off : Nat := 0) : P Bool := do
  return (← get).isSym s off

@[noinline] private def isAnyKw (kws : List String) (off : Nat := 0) : P Bool := do
  return (← get).isAnyKw kws off

@[noinline] private def isAnySym (syms : List String) (off : Nat := 0) : P Bool := do
  return (← get).isAnySym syms off

@[noinline] private def eatKw (kw : String) : P Bool := do
  if ← isKw kw then let _ ← advance; pure true else pure false

@[noinline] private def eatAnyKw (kws : List String) : P Bool := do
  if ← isAnyKw kws then let _ ← advance; pure true else pure false

@[noinline] private def expectKw (kw : String) : P Unit := do
  if !(← eatKw kw) then fail s!"expected keyword '{kw}'"

@[noinline] private def eatSym (s : String) : P Bool := do
  if ← isSym s then let _ ← advance; pure true else pure false

@[noinline] private def expectSym (s : String) : P Unit := do
  if !(← eatSym s) then fail s!"expected '{s}'"

@[noinline] private def skipBalancedParens : P Unit := do
  let mut depth : Nat := 1
  while depth > 0 && (← peek).kind != .eof do
    let tk ← advance
    if tk.kind == .sym && tk.text == "(" then depth := depth + 1
    else if tk.kind == .sym && tk.text == ")" then depth := depth - 1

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
  | .intLit | .realLit =>
    -- MySQL allows digit-prefixed unquoted identifiers like `00f`, `1d` (also handles Spark suffix `00f`/`1d`)
    if (← peek 1).kind == .word && (← peek 1).pos == t.pos + t.text.length then
      let _ ← advance; let w ← advance; pure (t.text ++ w.text)
    else if t.kind == .realLit then
      let _ ← advance; pure t.text
    else fail "expected identifier"
  | _ => fail "expected identifier"

private def parseDottedIdent : P String := do
  let mut name ← parseIdent
  while (← isSym ".") && !((← isSym "(" 1) || (← isSym "*" 1) || (← isSym ":" 1)) do
    let _ ← advance
    if ← isSym "." then
      name := name ++ "."
    else
      let part ← parseIdent
      name := name ++ "." ++ part
  pure name

private def isAliasStopKw (u : String) : Bool :=
  ["SELECT", "FROM", "WHERE", "GROUP", "HAVING", "QUALIFY", "WINDOW", "ORDER", "LIMIT", "OFFSET",
   "UNION", "INTERSECT", "EXCEPT", "MINUS", "JOIN", "INNER", "LEFT", "RIGHT", "FULL", "CROSS",
   "ON", "USING", "FOR", "LATERAL", "MATCH_RECOGNIZE", "SET", "VALUES", "INTO",
   "WHEN", "THEN", "ELSE", "END", "AND", "OR", "AS", "FETCH", "WITH", "NATURAL",
   "PIVOT", "UNPIVOT", "DISTRIBUTE", "SORT", "CLUSTER", "TABLESAMPLE", "MAP", "REDUCE",
   "PREWHERE", "SAMPLE", "FINAL", "SETTINGS", "CHANGES", "MATCH_CONDITION", "CONNECT", "START",
   "BY", "GLOBAL", "ANY", "ALL", "ASOF", "ARRAY", "REPEATABLE", "SEED",
   "AT", "BEFORE", "VERSION", "OUTER", "SEMI", "ANTI", "FORMAT", "ALIGN", "INTERPOLATE",
   "ASSERT_ROWS_MODIFIED", "PERCENT", "ROWS", "ROW", "POSITIONAL", "WITHIN", "EMIT", "PARTITION",
   "INDEXED", "INSERT", "FORCE", "USE", "IGNORE", "NOT", "RETURNING", "STRAIGHT_JOIN", "LOCK"].contains u

private def parseOptionalAlias : P (Option String) := do
  if ← eatKw "AS" then
    let res ← if (← peek).kind == .intLit then
        -- ksqlDB allows digit-prefixed alias after AS, e.g. `ROUND(v, -1) AS 1R`
        let n ← advance
        let mut s := n.text
        if (← peek).kind == .word && (← peek).pos == n.pos + n.text.length then
          s := s ++ (← advance).text
        pure (some s)
      else if (← peek).kind == .str then
        -- Feldera / SQLite / Postgres test syntax: `SELECT 1 AS 'year'`
        let s ← advance
        pure (some s.text)
      else
        some <$> parseIdent
    if ← eatKw "UESCAPE" then let _ ← advance
    pure res
  else
    let t ← peek
    match t.kind with
    | .qident => let _ ← advance; pure (some t.text)
    | .word =>
      if t.text.toUpper == "WINDOW" && !(← isKw "AS" 2) &&
         !((← isKw "TUMBLING" 1) || (← isKw "HOPPING" 1) || (← isKw "SESSION" 1) ||
           (← isKw "TUMBLING" 2) || (← isKw "HOPPING" 2) || (← isKw "SESSION" 2)) then
        let _ ← advance; pure (some t.text)
      else if t.text.toUpper == "AT" && !(← isSym "(" 1) && !(← isKw "TIME" 1) then
        let _ ← advance; pure (some t.text)
      else if t.text.toUpper == "NEAREST" && !((← isKw "JOIN" 1) || (← isKw "ON" 1) || (← isKw "USING" 1) || (← isKw "WHERE" 1) || (← isSym "," 1)) then
        pure none
      else if t.text.toUpper == "INSERT" && !((← isKw "INTO" 1) || (← isKw "OVERWRITE" 1)) then
        let _ ← advance; pure (some t.text)
      else if isAliasStopKw t.text.toUpper then pure none
      else let _ ← advance; pure (some t.text)
    | _ => pure none

private def parseColAliasList : P (List String) := do
  if ← eatSym "(" then
    let mut cols : List String := []
    if !(← isSym ")") then
      repeat
        let c ← parseIdent
        cols := cols ++ [c]
        -- Optional Postgres typed column alias `AS y("rank" INT, "name" VARCHAR(50))`
        let mut depth : Nat := 0
        while (← peek).kind != .eof do
          if depth == 0 && ((← isSym ",") || (← isSym ")")) then break
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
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
  ["YEAR", "YEARS", "QUARTER", "QUARTERS", "MONTH", "MONTHS", "WEEK", "WEEKS",
   "DECADE", "DECADES", "CENTURY", "CENTURIES", "MILLENNIUM", "MILLENNIA",
   "MICROSECOND", "MICROSECONDS", "NANOSECOND", "NANOSECONDS"].contains s.toUpper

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
      let toStr ← if (← isKw "TO") && (← peek 1).kind == .word && isIntervalUnitWord (← peek 1).text then
        let _ ← advance; let u2 ← advance; pure s!" TO {u2.text.toUpper}"
      else pure ""
      -- Consume any chained Spark multi-part string intervals (`INTERVAL '30' YEAR '25' MONTH ...` or `INTERVAL '23' HOUR + '59' MINUTE`)
      let mut extra : List String := []
      repeat
        let hasPlus := (← isSym "+") && ((← peek 1).kind == .str || (← peek 1).kind == .qident) && (← peek 2).kind == .word && isIntervalUnitWord (← peek 2).text
        if hasPlus then let _ ← advance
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
    if (← peek 1).kind != .word || !isIntervalUnitWord (← peek 1).text then
      -- GoogleSQL arithmetic interval: `INTERVAL 10 * n + 5 DAY`
      let mut parts : List String := []
      while (← peek).kind != .eof && !((← peek).kind == .word && isIntervalUnitWord (← peek).text) do
        let tk ← advance
        parts := parts ++ [tk.text]
      let uTok ← advance
      let toStr ← if (← isKw "TO") && (← peek 1).kind == .word && isIntervalUnitWord (← peek 1).text then
        let _ ← advance; let u2 ← advance; pure s!" TO {u2.text.toUpper}"
      else pure ""
      return .rawInterval s!"{if leadNeg then "-" else ""}{String.intercalate " " parts} {uTok.text}{toStr}"
    let _ ← advance
    let uTok ← advance
    let toStr ← if (← isKw "TO") && (← peek 1).kind == .word && isIntervalUnitWord (← peek 1).text then
      let _ ← advance; let u2 ← advance; pure s!" TO {u2.text.toUpper}"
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
  | .word =>
    -- BigQuery / ClickHouse / MySQL dynamic interval: `INTERVAL col MINUTE`, `INTERVAL DAYOFMONTH(dt) - 1 DAY`
    if (← isSym "(" 1) then
      let mut parts : List String := []
      let mut depth : Nat := 0
      while (← peek).kind != .eof do
        if depth == 0 && (← peek).kind == .word && isIntervalUnitWord (← peek).text then break
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
        parts := parts ++ [tk.text]
      let uTok ← advance
      return .rawInterval s!"{if leadNeg then "-" else ""}{String.intercalate " " parts} {uTok.text}"
    let col ← parseDottedIdent
    let uTok ← advance
    let toStr ← if (← isKw "TO") && (← peek 1).kind == .word && isIntervalUnitWord (← peek 1).text then
      let _ ← advance; let u2 ← advance; pure s!" TO {u2.text.toUpper}"
    else pure ""
    return .rawInterval s!"{if leadNeg then "-" else ""}{col} {uTok.text}{toStr}"
  | .sym =>
    if t.text == "@" then
      -- GoogleSQL `INTERVAL @step DAY`
      let _ ← advance
      let pTok ← advance
      let uTok ← advance
      return .rawInterval s!"{if leadNeg then "-" else ""}@{pTok.text} {uTok.text}"
    else if t.text == "(" then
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

/-- Eat a closing `>` in type syntax, splitting a `>>` token if nested (e.g. `STRUCT<a ARRAY<INT64>>`). -/
private def expectTypeGt : P Unit := do
  let t ← peek
  if t.kind == .sym && t.text == ">" then
    let _ ← advance
  else if t.kind == .sym && t.text == ">>" then
    -- Replace current `>>` token with `>` in-place so the outer type consumes the second `>`
    modify fun st =>
      if h : st.idx < st.toks.size then
        { st with toks := st.toks.set st.idx { t with text := ">" } h }
      else st
  else
    fail s!"expected '>'"

private def parseOptParen1 (ty : SqlType) : P SqlType := do
  if ← eatSym "(" then do let _ ← advance; expectSym ")"
  pure ty

private def parseOptParen2 (ty : SqlType) : P SqlType := do
  if ← eatSym "(" then
    let _ ← advance
    if ← eatSym "," then let _ ← advance
    expectSym ")"
  pure ty

mutual
private partial def parseSqlType : P SqlType := do
  let base ← parseSqlTypeBase
  let mut ty := base
  while (← eatSym "[") || (← eatKw "LIST") || (← eatKw "ARRAY") do
    if ← eatSym "[" then
      if (← peek).kind == .intLit then let _ ← advance
      expectSym "]"
    else
      if (← peek).kind == .intLit then let _ ← advance
      let _ ← eatSym "]"
    ty := .array ty
  -- Optional `UNSIGNED` / `SIGNED` / `BINARY` / `UNICODE` / `ASCII` / `CHARSET` / `COLLATE` / `OPTIONS`
  repeat
    if (← eatKw "UNSIGNED") || (← eatKw "SIGNED") || (← eatKw "BINARY") || (← eatKw "UNICODE") || (← eatKw "ASCII") || (← eatKw "ZEROFILL") then
      pure ()
    else if ← eatKw "COLLATE" then
      if (← peek).kind == .str then let _ ← advance else let _ ← parseDottedIdent
    else if ← eatKw "CHARSET" then
      let _ ← advance
    else if (← isKw "CHARACTER") && (← isKw "SET" 1) then
      let _ ← advance; let _ ← advance; let _ ← advance
    else if ← eatKw "COMMENT" then
      let _ ← advance
    else if ← eatKw "OPTIONS" then
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else break
  pure ty

private partial def parseSqlTypeBase : P SqlType := do
  let t ← advance
  if t.kind != .word && t.kind != .qident then
    fail "expected SQL type name"
  let u := t.text.toUpper
  if u == "BOOL" || u == "BOOLEAN" then return .boolean
  if ["TINYINT", "BYTE", "UINT8"].contains u then return ← parseOptParen1 .tinyint
  if ["SMALLINT", "SHORT", "INT2", "INT16", "UINT16"].contains u then return ← parseOptParen1 .smallint
  if ["INT", "INTEGER", "INT4", "INT32", "UINT32"].contains u then return ← parseOptParen1 .int
  if ["BIGINT", "LONG", "INT8", "INT64", "UINT64"].contains u then return ← parseOptParen1 .bigint
  if u == "SIGNED" || u == "UNSIGNED" then
    let _ ← eatAnyKw ["INTEGER", "INT"]
    return .bigint
  if ["FLOAT", "REAL", "FLOAT4", "FLOAT32"].contains u then return ← parseOptParen2 .float
  if ["DOUBLE", "FLOAT8", "FLOAT64"].contains u then
    let _ ← eatKw "PRECISION"
    return ← parseOptParen2 .double
  if u == "NULLABLE" || u == "LOWCARDINALITY" then
    expectSym "("
    let inner ← parseSqlType
    expectSym ")"
    return inner
  if ["DECIMAL", "NUMERIC", "DEC", "NUMBER", "BIGNUMERIC"].contains u then
    if ← eatSym "(" then
      let pTok ← advance
      let p := pTok.text.toNat?.getD 10
      let s ← if ← eatSym "," then
        let sTok ← advance; pure (sTok.text.toNat?.getD 0)
      else pure 0
      expectSym ")"
      return .decimal p s
    else
      return .decimal 10 0
  if u == "STRING" || u == "TEXT" then return ← parseOptParen1 .string
  if ["VARCHAR", "CHAR", "CHARACTER", "NCHAR", "NVARCHAR"].contains u then
    let _ ← eatKw "VARYING"
    if ← eatSym "(" then
      if ← eatSym ")" then return .varchar none
      else
        let isDbl ← eatSym "("
        let nTok ← advance
        if isDbl then expectSym ")"
        expectSym ")"
        return .varchar nTok.text.toNat?
    else
      return .varchar none
  if ["BYTES", "BINARY", "VARBINARY", "BYTEA"].contains u then
    let _ ← eatKw "VARYING"
    return ← parseOptParen1 .bytes
  if u == "DATE" || u == "DATE32" then return .date
  if ["TIMESTAMP", "TIMESTAMP_LTZ", "TIMESTAMP_NTZ", "TIMESTAMP_TZ", "TIMESTAMPTZ", "DATETIME", "DATETIME64"].contains u then
    let p ← if ← eatSym "(" then
      let _ ← eatSym "-"
      let n ← advance
      if ← eatSym "," then let _ ← advance
      expectSym ")"
      pure n.text.toNat?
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
    return .timestamp p ltz
  match u with
  | "TIME" =>
    let p ← if ← eatSym "(" then
      let _ ← eatSym "-"
      let n ← advance; expectSym ")"; pure n.text.toNat?
    else pure none
    if ← eatAnyKw ["WITH", "WITHOUT"] then
      let _ ← eatKw "TIME"; let _ ← eatKw "ZONE"
    pure (.time p)
  | "ARRAY" =>
    if ← eatSym "<" then
      let elem ← parseSqlType
      expectTypeGt
      pure (.array elem)
    else if ← eatSym "(" then
      let elem ← parseSqlType
      if (← isKw "NOT") && (← isKw "NULL" 1) then let _ ← advance; let _ ← advance
      expectSym ")"
      pure (.array elem)
    else
      pure (.array .string)
  | "MAP" =>
    if ← eatSym "<" then
      let k ← parseSqlType
      expectSym ","
      let v ← parseSqlType
      expectTypeGt
      pure (.map k v)
    else if ← eatSym "(" then
      let k ← parseSqlType
      if (← isKw "NOT") && (← isKw "NULL" 1) then let _ ← advance; let _ ← advance
      expectSym ","
      let v ← parseSqlType
      if (← isKw "NOT") && (← isKw "NULL" 1) then let _ ← advance; let _ ← advance
      expectSym ")"
      pure (.map k v)
    else if ← eatSym "[" then
      -- Materialize `MAP[TEXT => INT]`
      let k ← parseSqlType
      let _ := (← eatSym "=>") || (← eatSym ",")
      let v ← parseSqlType
      expectSym "]"
      pure (.map k v)
    else
      pure (.map .string .string)
  | "ROW" | "STRUCT" | "TUPLE" =>
    if ← eatSym "<>" then
      pure (.structType [])
    else if (← isSym "<") || (← isSym "(") then
      let isAngle ← eatSym "<"
      if !isAngle then expectSym "("
      let isEnd : P Bool := do
        if isAngle then pure ((← isSym ">") || (← isSym ">>"))
        else isSym ")"
      let mut fields : List (String × SqlType) := []
      let mut idx : Nat := 0
      if !(← isEnd) then
        repeat
          let savedIdx := (← get).idx
          let isNamed ← (do
            let tk := (← peek)
            let tk1 := (← peek 1)
            let tk1Up := tk1.text.toUpper
            pure ((tk.kind == .word || tk.kind == .qident) &&
                  ((tk1.kind == .word && !["COLLATE", "OPTIONS", "NOT", "NULL"].contains tk1Up) ||
                   tk1.kind == .qident || (tk1.kind == .sym && tk1.text == ":"))))
          if isNamed then
            let fn ← parseIdent
            let _ ← eatSym ":"
            let ft ← parseSqlType
            if (← isKw "NOT") && (← isKw "NULL" 1) then let _ ← advance; let _ ← advance
            else let _ ← eatKw "NULL"
            fields := fields ++ [(fn, ft)]
          else
            modify fun st => { st with idx := savedIdx }
            let ft ← parseSqlType
            if (← isKw "NOT") && (← isKw "NULL" 1) then let _ ← advance; let _ ← advance
            else let _ ← eatKw "NULL"
            fields := fields ++ [(s!"_{idx}", ft)]
          idx := idx + 1
          if !(← eatSym ",") then break
          if ← isEnd then break
      if isAngle then expectTypeGt else expectSym ")"
      pure (.structType fields)
    else
      pure (.raw u)
  | "INTERVAL" =>
    let mut parts := ["INTERVAL"]
    if (← peek).kind == .word && isIntervalUnitWord (← peek).text then
      let u1 ← advance
      parts := parts ++ [u1.text.toUpper]
      if (← isKw "TO") && (← peek 1).kind == .word && isIntervalUnitWord (← peek 1).text then
        let _ ← advance
        let u2 ← advance
        parts := parts ++ ["TO", u2.text.toUpper]
    pure (.raw (String.intercalate " " parts))
  | "RANGE" =>
    if ← eatSym "<" then
      let inner ← parseSqlType
      expectTypeGt
      pure (.raw s!"RANGE<{reprStr inner}>")
    else
      pure (.raw "RANGE")
  | _ =>
    let mut tName := t.text
    while (← isSym ".") && !((← isSym ":" 1) || (← isSym "(" 1) || (← isSym "*" 1)) do
      let _ ← advance
      let part ← parseIdent
      tName := tName ++ "." ++ part
    if ← eatSym "(" then
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if ← eatSym "<" then
      let _ ← parseSqlType
      while ← eatSym "," do let _ ← parseSqlType
      expectTypeGt
    pure (.raw tName)
end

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

private class ParseCtx where
  expr : P Expr
  query : P Query
  relation : P Relation
  additive : P Expr

section WithParse
variable [ParseCtx]

@[nospecialize, noinline] private partial def parseFrameBound : P FrameBound := do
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

@[nospecialize, noinline] private partial def parseOrderList : P (List OrderItem) := do
  let mut items : List OrderItem := []
  repeat
    let e ← ParseCtx.expr
    let dir ← if ← eatKw "DESC" then pure SortDir.desc
      else let _ ← eatKw "ASC"; pure SortDir.asc
    let nulls ← (do
      if ← eatKw "NULLS" then
        if ← eatKw "FIRST" then pure NullsOrder.first
        else do expectKw "LAST"; pure NullsOrder.last
      else pure NullsOrder.default)
    -- ClickHouse `ORDER BY col WITH FILL [FROM ...] [TO ...] [STEP ...] [STALENESS ...]`
    if (← isKw "WITH") && (← isKw "FILL" 1) then
      let _ ← advance; let _ ← advance
      repeat
        if (← eatKw "FROM") || (← eatKw "TO") || (← eatKw "STEP") || (← eatKw "STALENESS") then
          let _ ← ParseCtx.expr
        else break
    items := items ++ [{ expr := e, dir, nulls }]
    if !(← eatSym ",") then break
  -- ClickHouse `INTERPOLATE [(col [AS expr], ...)]`
  if ← eatKw "INTERPOLATE" then
    if ← eatSym "(" then
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
  pure items

@[nospecialize, noinline] private partial def parseWindowOver : P WindowOver := do
  if ← eatSym "(" then
    let mut wName : Option String := none
    if !(← isKw "PARTITION") && !(← isKw "ORDER") && !(← isKw "ROWS") && !(← isKw "RANGE") && !(← isKw "GROUPS") && !(← isSym ")") then
      wName := some (← parseIdent)
    let mut partBy : List Expr := []
    if ← eatKw "PARTITION" then
      expectKw "BY"
      repeat
        partBy := partBy ++ [← ParseCtx.expr]
        if !(← eatSym ",") then break
    let mut ordBy : List OrderItem := []
    if ← eatKw "ORDER" then
      expectKw "BY"
      ordBy ← parseOrderList
    let frame? ← (do
      if (← isKw "ROWS") || (← isKw "RANGE") || (← isKw "GROUPS") then
        let unit := if ← eatKw "ROWS" then FrameUnit.rows else FrameUnit.range
        if unit == .range then
          let _ := (← eatKw "RANGE") || (← eatKw "GROUPS")
        if ← eatKw "BETWEEN" then
          let s ← parseFrameBound
          expectKw "AND"
          let e ← parseFrameBound
          pure (some { unit, startBound := s, endBound? := some e })
        else
          let s ← parseFrameBound
          pure (some { unit, startBound := s, endBound? := none })
      else pure none)
    -- Postgres `EXCLUDE CURRENT ROW | GROUP | TIES | NO OTHERS`
    if ← eatKw "EXCLUDE" then
      let _ := (← eatKw "CURRENT") || (← eatKw "NO")
      let _ ← advance
    expectSym ")"
    pure { windowName? := wName, partitionBy := partBy, orderBy := ordBy, frame? }
  else
    let wName ← parseIdent
    pure { windowName? := some wName }

@[nospecialize, noinline] private partial def parseOptionalFilter : P (Option Expr) := do
  if ← eatKw "FILTER" then
    expectSym "("
    let _ ← eatKw "WHERE"
    let e ← ParseCtx.expr
    expectSym ")"
    pure (some e)
  else
    pure none

-- ### `MATCH_RECOGNIZE` Parser

@[nospecialize, noinline] private partial def parseFnCall (name : String) : P Expr := do
  expectSym "("
  let u := name.toUpper
  -- PROCTIME()
  if u == "PROCTIME" && (← isSym ")") then
    expectSym ")"
    return .proctime
  -- COUNT(*) or GoogleSQL `COUNT(*, ...)` or `COUNT(* WHERE ... / HAVING ... / GROUP BY ...)`
  if u == "COUNT" && (← isSym "*") then
    let _ ← advance
    while ← eatSym "," do
      if (← peek 1).kind == .sym && (← peek 1).text == "=>" then
        let _ ← advance; let _ ← advance
      let _ ← ParseCtx.expr
    repeat
      if ← eatKw "WHERE" then let _ ← ParseCtx.expr
      else if ← eatKw "HAVING" then
        let _ := (← eatKw "MAX") || (← eatKw "MIN")
        let _ ← ParseCtx.expr
      else if ← eatKw "GROUP" then
        expectKw "BY"
        repeat
          let _ ← ParseCtx.expr
          if !(← eatSym ",") then break
      else if ← eatKw "ORDER" then
        expectKw "BY"; let _ ← parseOrderList
      else if ← eatKw "LIMIT" then let _ ← ParseCtx.expr
      else break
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
      let firstArg ← ParseCtx.expr
      if ← eatKw "TO" then
        let unit ← parseIdent
        args := [firstArg, .lit (.string unit.toUpper)]
      else
        args := [firstArg]
        while ← eatSym "," do
          args := args ++ [← ParseCtx.expr]
    else if u == "SUBSTRING" || u == "SUBSTR" || u == "MID" then
      let firstArg ← ParseCtx.expr
      if (← isKw "FROM") || (← isKw "FOR") then
        let mut extra : List Expr := []
        while (← eatKw "FROM") || (← eatKw "FOR") do
          extra := extra ++ [← ParseCtx.expr]
        args := firstArg :: extra
      else
        args := [firstArg]
        while ← eatSym "," do
          args := args ++ [← ParseCtx.expr]
    else if u == "CONVERT" then
      let firstArg ← ParseCtx.expr
      if ← eatSym "," then
        -- Probe MySQL `CONVERT(expr, TYPE)` vs Postgres `CONVERT(bytes, 'LATIN1', 'UTF8')`
        let savedSt ← get
        let tryMySql : Except String (SqlType × PState) :=
          (show P SqlType from do
            let ty ← parseSqlType
            if !(← isSym ")") then fail "not 2-arg type CONVERT"
            pure ty).run savedSt
        match tryMySql with
        | .ok (_, st') => set st'; args := [firstArg]
        | .error _ =>
          set savedSt
          args := [firstArg, ← ParseCtx.expr]
          while ← eatSym "," do
            args := args ++ [← ParseCtx.expr]
      else if ← eatKw "USING" then
        let _ ← parseIdent
        args := [firstArg]
      else
        args := [firstArg]
    else if u == "TRIM" then
      let _ := (← eatKw "BOTH") || (← eatKw "LEADING") || (← eatKw "TRAILING")
      if ← eatKw "FROM" then
        args := [← ParseCtx.expr]
      else
        let firstArg ← ParseCtx.expr
        if ← eatKw "FROM" then
          let target ← ParseCtx.expr
          args := [target, firstArg]
        else
          args := [firstArg]
          while ← eatSym "," do
            args := args ++ [← ParseCtx.expr]
    else if u == "POSITION" then
      let sub ← ParseCtx.additive
      if ← eatKw "IN" then
        let target ← ParseCtx.expr
        args := [sub, target]
      else
        args := [sub]
        while ← eatSym "," do
          args := args ++ [← ParseCtx.expr]
    else if u == "OVERLAY" then
      let s ← ParseCtx.expr
      if ← eatKw "PLACING" then
        let r ← ParseCtx.expr
        expectKw "FROM"
        let p ← ParseCtx.expr
        if ← eatKw "FOR" then
          let l ← ParseCtx.expr
          args := [s, r, p, l]
        else
          args := [s, r, p]
      else
        args := [s]
        while ← eatSym "," do
          args := args ++ [← ParseCtx.expr]
    else
      -- Handle leading `ORDER BY` or `WHERE` inside empty-arg aggregate/window fn like `CUME_DIST(ORDER BY foo)` / `CountStar(WHERE x = 1)`
      if ← eatKw "ORDER" then
        expectKw "BY"
        ordBy ← parseOrderList
      else if ← eatKw "WHERE" then
        let _ ← ParseCtx.expr
      else
        repeat
          if ← eatSym "," then continue
          if ← isSym ")" then break
          -- Handle named function arguments: `param => expr` or DuckDB `param := expr` or Postgres `VARIADIC expr` / `NAME ident`
          if (← peek 1).kind == .sym && ((← peek 1).text == "=>" || (← peek 1).text == ":=") then
            let _ ← advance; let _ ← advance
          let _ ← eatKw "VARIADIC"
          if (← isKw "NAME") && ((← peek 1).kind == .word || (← peek 1).kind == .qident) && !(← isSym "(" 1) &&
             !(["ORDER", "GROUP", "HAVING", "WHERE", "LIMIT", "IGNORE", "RESPECT", "AS", "FROM",
                "SEPARATOR", "AND", "OR", "IS", "IN", "NOT", "LIKE", "BETWEEN", "THEN", "ELSE", "END"].contains (← peek 1).text.toUpper) then
            let _ ← advance
          -- Handle Flink 2.x PTF arguments: `TABLE t [PARTITION BY ...] [ORDER BY ...]`, `MODEL m`, `DESCRIPTOR(...)`
          let arg ← (do
            if (← isKw "TABLE") && ((← isSym "(" 1) || ((← peek 1).kind == .word && !((← isKw "IS" 1) || (← isKw "AS" 1) || (← isKw "IN" 1) || (← isKw "AND" 1) || (← isKw "OR" 1) || (← isKw "LIKE" 1)))) then
              let _ ← advance
              let tArg ← if ← eatSym "(" then
                if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") then
                  let q ← ParseCtx.query; expectSym ")"; pure (.subquery q)
                else
                  let tbl ← parseDottedIdent; expectSym ")"; pure (.col none tbl)
              else
                let tbl ← parseDottedIdent
                if ← eatSym "(" then
                  let mut depth : Nat := 1
                  while depth > 0 && (← peek).kind != .eof do
                    let tk ← advance
                    if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                    else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
                pure (.col none tbl)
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
            else if (← isKw "MODEL") && ((← peek 1).kind == .word || (← peek 1).kind == .qident) then
              let _ ← advance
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
            else if (← isKw "SELECT") || (← isKw "WITH") then
              -- Snowflake `parse_json(SELECT '{}')` / `func(SELECT 1, 2)`
              .subquery <$> ParseCtx.query
            else
              ParseCtx.expr)
          -- Optional Snowflake/DuckDB `EXCLUDE (...)` / `REPLACE (...)` after `*` / `t.*` inside function calls
          while (← eatKw "EXCLUDE") || (← eatKw "REPLACE") do
            if ← eatSym "(" then
              let mut depth : Nat := 1
              while depth > 0 && (← peek).kind != .eof do
                let tk ← advance
                if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
            else let _ ← parseIdent
          -- Optional Snowflake typed lambda param `transform(x, a int -> a + 1)`
          if (← peek).kind == .word && (← isSym "->" 1) then
            let _ ← advance; let _ ← advance
            let _ ← ParseCtx.expr
          -- Optional ksqlDB `MAP(keyExpr := valExpr)` or Postgres `JSON_OBJECTAGG(k: v)` syntax
          if (← eatSym ":=") || (← eatSym ":") then
            let _ ← ParseCtx.expr
          if ← eatKw "FORMAT" then
            let _ ← advance
          -- Optional StarRocks/Snowflake `IGNORE|RESPECT NULLS` after individual arg (`LEAD(x IGNORE NULLS, 1, 0)`)
          if ((← isKw "IGNORE") || (← isKw "RESPECT")) && (← isKw "NULLS" 1) then
            let _ ← advance; let _ ← advance
          -- Optional `AS alias` / `AS a.b.c` / `AS (pkg.ext).field` inside `struct(...)` / `REPLACE_FIELDS(...)` / `NEW ...(...)`
          if ← eatKw "AS" then
            if ← eatSym "(" then
              let _ ← parseDottedIdent
              expectSym ")"
            else
              let _ ← parseDottedIdent
            while ← eatSym "." do
              if ← eatSym "(" then
                let _ ← parseDottedIdent
                expectSym ")"
              else
                let _ ← parseDottedIdent
          -- Optional GoogleSQL `CLAMPED BETWEEN lo AND hi` and `WITH REPORT(...)`
          if ← eatKw "CLAMPED" then
            expectKw "BETWEEN"
            let _ ← ParseCtx.additive
            expectKw "AND"
            let _ ← ParseCtx.additive
          if (← isKw "WITH") && (← isKw "REPORT" 1) then
            let _ ← advance; let _ ← advance
            if ← eatSym "(" then
              let mut depth : Nat := 1
              while depth > 0 && (← peek).kind != .eof do
                let tk ← advance
                if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
          -- Snowflake `DATE_PART(year FROM expr)` and Calcite/Feldera `FLOOR(ts TO HOUR)`
          if u == "DATE_PART" && (← eatKw "FROM") then
            let target ← ParseCtx.expr
            args := args ++ [arg, target]
          else if (u == "FLOOR" || u == "CEIL" || u == "CEILING") && (← eatKw "TO") then
            let unit ← parseIdent
            args := args ++ [arg, .lit (.string unit.toUpper)]
          else
            args := args ++ [arg]
          if !(← eatSym ",") then break
          if ← isSym ")" then break
        -- Optional BigQuery/GoogleSQL aggregate modifiers inside `(...)`:
        -- `IGNORE|RESPECT NULLS`, `WHERE cond`, `HAVING MAX|MIN expr`, `GROUP BY ...`, `ORDER BY ...`, `LIMIT n`
        repeat
          let st ← get
          if st.isAnyKw ["IGNORE", "RESPECT"] then
            if st.isKw "NULLS" 1 then let _ ← advance; let _ ← advance
            else break
          else if st.isKw "WHERE" then
            let _ ← advance; let _ ← ParseCtx.expr
          else if st.isKw "HAVING" then
            let _ ← advance; let _ ← eatAnyKw ["MAX", "MIN"]; let _ ← ParseCtx.expr
          else if st.isKw "GROUP" then
            let _ ← advance; expectKw "BY"
            repeat
              let _ ← ParseCtx.expr
              if !(← eatSym ",") then break
          else if st.isKw "ORDER" then
            let _ ← advance; expectKw "BY"
            ordBy ← parseOrderList
          else if st.isKw "LIMIT" then
            let _ ← advance; let _ ← ParseCtx.expr
          else if st.isKw "SEPARATOR" then
            let _ ← advance; let _ ← ParseCtx.expr
          else if st.isKw "RETURNING" then
            let _ ← advance; let _ ← parseSqlType
            if ← eatKw "FORMAT" then
              let _ ← advance
              if ← eatKw "ENCODING" then let _ ← advance
          else if st.isKw "FORMAT" then
            let _ ← advance; let _ ← advance
            if ← eatKw "ENCODING" then let _ ← advance
          else if st.isAnyKw ["ABSENT", "NULL"] && st.isKw "ON" 1 then
            let _ ← advance; let _ ← advance; let _ ← advance
          else if st.isAnyKw ["WITH", "WITHOUT"] && st.isKw "UNIQUE" 1 then
            let _ ← advance; let _ ← advance; let _ ← eatKw "KEYS"
          else if st.isKw "USING" then
            let _ ← advance; let _ ← parseIdent
            let st2 ← get
            if st2.isKw "WITH" && st2.isKw "ERROR" 1 then do let _ ← advance; let _ ← advance
          else if st.isKw "ON" && st.isAnyKw ["OVERFLOW", "EMPTY", "ERROR"] 1 then
            let _ ← advance; let _ ← advance
            while !(← isAnySym [")", ","]) && !(← isAnyKw ["ON", "RETURNING"]) && (← peek).kind != .eof do let _ ← advance
          else if (st.isKw "WITH" && st.isAnyKw ["WRAPPER", "ARRAY", "UNCONDITIONAL", "CONDITIONAL", "TIME"] 1) ||
                  (st.isKw "WITHOUT" && st.isAnyKw ["WRAPPER", "ARRAY", "CONDITIONAL", "UNCONDITIONAL"] 1) then
            while !(← isAnySym [")", ","]) && !(← isAnyKw ["ON", "RETURNING"]) && (← peek).kind != .eof do let _ ← advance
          else if st.isAnyKw ["OMIT", "KEEP"] && st.isKw "QUOTES" 1 then
            let _ ← advance; let _ ← advance
            let st2 ← get
            if st2.isKw "ON" && st2.isKw "SCALAR" 1 then
              let _ ← advance; let _ ← advance; let _ ← eatKw "STRING"
          else if st.isAnyKw ["NULL", "EMPTY", "ERROR"] && st.isKw "ON" 1 then
            let _ ← advance; let _ ← advance; let _ ← advance
          else if st.isKw "DEFAULT" && !st.isAnySym [",", ")"] then
            let _ ← advance; let _ ← ParseCtx.expr
          else
            break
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
      if (← isKw "ROW") && (← isKw "FORMAT" 1) then
        let mut depth : Nat := 0
        while (← peek).kind != .eof do
          if depth == 0 && ((← isKw "FROM") || (← isSym ";") || (← isSym ")")) then break
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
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
  -- Optional `FROM FIRST/LAST` and `IGNORE NULLS` / `RESPECT NULLS` on window functions
  if (← isKw "FROM") && ((← isKw "FIRST" 1) || (← isKw "LAST" 1)) then
    let _ ← advance; let _ ← advance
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

@[nospecialize, noinline] private partial def parsePrimary : P Expr := do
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
      -- DuckDB `*COLUMNS(*)` unpack
      if ← isKw "COLUMNS" then
        let c ← parsePrimary
        pure c
      else
        pure (.star none)
    else if t.text == "#" && (← peek 1).kind == .intLit then
      -- DuckDB positional column reference `#1`, `#2`
      let _ ← advance
      let n ← advance
      pure (.col none ("#" ++ n.text))
    else if t.text == ":" && ((← peek 1).kind == .intLit || (← peek 1).kind == .word) then
      -- Snowflake/Oracle positional bind `:1` / `:name`
      let _ ← advance
      let nxt ← advance
      pure (.col none (":" ++ nxt.text))
    else if t.text == "?" then
      -- Positional JDBC/Snowflake bind parameter `?`
      let _ ← advance
      pure (.col none "?")
    else if t.text == "%" && (← peek 1).kind == .word then
      -- Postgres/psycopg2 `%s` placeholder
      let _ ← advance; let w ← advance
      pure (.col none ("%" ++ w.text))
    else if t.text == "%" && (← isSym "(" 1) then
      -- Postgres/psycopg2 `%(id_param)s` placeholder
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      if (← peek).kind == .word then let _ ← advance
      pure (.col none "%(param)s")
    else if t.text == "[" && (← peek 1).kind == .word && (← isSym "]" 2) &&
            ((← isSym "." 3) || (← isKw "AS" 3) || (← isSym ")" 3) || (← isSym "," 3)) then
      -- SQLite/T-SQL bracketed identifier `[a].[b]`
      let _ ← advance; let w ← advance; expectSym "]"
      pure (.col none w.text)
    else if t.text == "[" then
      -- Bare array literal `[1, 2, 3]` or DuckDB list comprehension `[expr FOR x [, i] IN iter [IF cond]]`
      let _ ← advance
      let mut xs : List Expr := []
      if !(← isSym "]") then
        let first ← ParseCtx.expr
        if ← eatKw "FOR" then
          repeat
            let _ ← parseIdent
            if !(← eatSym ",") then break
          expectKw "IN"
          let _ ← ParseCtx.expr
          if ← eatKw "IF" then let _ ← ParseCtx.expr
          xs := [first]
        else
          xs := [first]
          while ← eatSym "," do
            if ← isSym "]" then break
            xs := xs ++ [← ParseCtx.expr]
      expectSym "]"
      pure (.arrayLit xs)
    else if t.text == "{" then
      -- Struct / Map literal `{'a': 1, 'b': 2}` / `{* EXCLUDE (c)}` / ODBC `{ fn CONVERT(...) }` / `{}`
      let _ ← advance
      if ← eatKw "FN" then
        let fnE ← ParseCtx.expr
        expectSym "}"
        pure fnE
      else
        let mut xs : List Expr := []
        if !(← isSym "}") then
          repeat
            let k ← ParseCtx.expr
            if (← eatKw "EXCLUDE") || (← eatKw "EXCEPT") || (← eatKw "REPLACE") then
              if ← eatSym "(" then
                let mut depth : Nat := 1
                while depth > 0 && (← peek).kind != .eof do
                  let tk ← advance
                  if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                  else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
              else let _ ← parseIdent
            if ← eatSym ":" then
              let v ← ParseCtx.expr
              xs := xs ++ [k, v]
            else
              xs := xs ++ [k]
            if !(← eatSym ",") then break
            if ← isSym "}" then break
        expectSym "}"
        pure (.mapLit xs)
    else if t.text == "$" && (← isSym "{" 1) then
      -- Databricks `${var}` variable substitution
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "{" then depth := depth + 1
        else if tk.kind == .sym && tk.text == "}" then depth := depth - 1
      pure (.col none "${var}")
    else if t.text == "$" || t.text == "@" || t.text == "@@" then
      -- Query parameters `$1`, `$var`, `$"var"`, `@param`, `@@sysvar`
      let _ ← advance
      let nxt ← peek
      if nxt.kind == .word || nxt.kind == .qident || nxt.kind == .intLit then
        let _ ← advance
        pure (.col none (t.text ++ nxt.text))
      else if t.text.startsWith "_" && (← peek).kind == .str then
        -- MySQL charset introducer `_utf8mb4 'hola'` / `_latin1 x'...'`
        let s ← advance
        pure (.lit (.string s.text))
      else
        pure (.col none t.text)
    else if t.text == "(" then
      let _ ← advance
      if ← eatSym ")" then
        pure (.tuple [])
      else if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") || (← isKw "FROM") then
        let q ← ParseCtx.query
        expectSym ")"
        pure (.subquery q)
      else
        let e ← ParseCtx.expr
        let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
        if ← eatSym "," then
          let mut xs := [e]
          repeat
            let item ← ParseCtx.expr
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
      let _ ← ParseCtx.expr
      expectSym ")"
      if ← isSym "(" then parseFnCall t.text
      else pure (.col none t.text)
    else if ← isSym "(" then parseFnCall t.text
    else pure (.col none t.text)
  | .word =>
    let u := t.text.toUpper
    if ["TIMESTAMP", "TIMESTAMP_NTZ", "TIMESTAMP_LTZ", "TIMESTAMPTZ", "DATE", "TIME", "DATETIME",
        "NUMERIC", "DECIMAL", "BIGNUMERIC", "JSON", "POINT", "BOX", "LINE", "POLYGON", "CIRCLE",
        "INET", "CIDR", "UUID"].contains u then
      let st ← get
      let t1 := st.peek 1
      let t4 := st.peek 4
      if (u == "TIMESTAMP" || u == "TIME") && st.isAnyKw ["WITH", "WITHOUT"] 1 && st.isKw "TIME" 2 && st.isKw "ZONE" 3 &&
         (t4.kind == .str || t4.kind == .qident) then
        let _ ← advance; let isWith ← eatKw "WITH"; let _ ← eatKw "WITHOUT"; let _ ← advance; let _ ← advance
        let sTok ← advance
        let ty := if u == "TIME" then SqlType.time none else SqlType.timestamp none isWith
        return .cast (.lit (.string sTok.text)) ty false
      else if t1.kind == .str || t1.kind == .qident then
        let _ ← advance
        let sTok ← advance
        let ty := match u with
          | "DATE" => SqlType.date
          | "TIME" => SqlType.time none
          | "TIMESTAMP_LTZ" => SqlType.timestamp none true
          | "NUMERIC" | "BIGNUMERIC" => SqlType.decimal 38 9
          | "JSON" => SqlType.raw "JSON"
          | _ => SqlType.timestamp none false
        return .cast (.lit (.string sTok.text)) ty false
      else
        let _ ← advance
        if ← isSym "(" then return ← parseFnCall t.text
        else return .col none t.text
    match u with
    | "WITH" =>
      -- GoogleSQL inline `WITH(a AS expr, b AS expr, body_expr)`
      if ← isSym "(" 1 then
        let _ ← advance
        expectSym "("
        let mut lastE : Expr := .lit .null
        if !(← isSym ")") then
          repeat
            if ((← peek).kind == .word || (← peek).kind == .qident) && (← isKw "AS" 1) then
              let _ ← advance; let _ ← advance
              lastE ← ParseCtx.expr
            else
              lastE ← ParseCtx.expr
            if !(← eatSym ",") then break
            if ← isSym ")" then break
        expectSym ")"
        pure lastE
      else
        let _ ← advance
        pure (.col none t.text)
    | "LAMBDA" =>
      -- DuckDB / Polars `LAMBDA x : body` or `LAMBDA x, y : body`
      let _ ← advance
      let mut params : List Expr := []
      repeat
        params := params ++ [.col none (← parseIdent)]
        if !(← eatSym ",") then break
      expectSym ":"
      let body ← ParseCtx.expr
      pure (.fn "LAMBDA" false (params ++ [body]) none [] none)
    | "NEW" =>
      -- GoogleSQL `NEW proto_type(...)` or `NEW proto_type { k: v ... }`
      let _ ← advance
      let tn ← parseDottedIdent
      if ← isSym "(" then parseFnCall tn
      else if ← eatSym "{" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "{" then depth := depth + 1
          else if tk.kind == .sym && tk.text == "}" then depth := depth - 1
        pure (.mapLit [])
      else pure (.col none tn)
    | "NULL" => let _ ← advance; pure (.lit .null)
    | "TRUE" => let _ ← advance; pure (.lit (.bool true))
    | "FALSE" => let _ ← advance; pure (.lit (.bool false))
    | "INTERVAL" =>
      let st ← get
      if st.isAnyKw ["ROWS", "RANGE", "GROUPS", "ASC", "DESC"] 1 ||
         st.isAnySym [",", ")", ";"] 1 || (st.peek 1).kind == .eof then
        let _ ← advance; pure (.col none t.text)
      else
        let _ ← advance
        parseIntervalAfterKw
    | "RANGE" =>
      let _ ← advance
      if ← eatSym "<" then
        let inner ← parseSqlType
        expectTypeGt
        if (← peek).kind == .str || (← peek).kind == .qident then
          let sTok ← advance
          pure (.cast (.lit (.string sTok.text)) (.raw s!"RANGE<{reprStr inner}>") false)
        else
          pure (.col none "RANGE")
      else if ← isSym "(" then parseFnCall "RANGE"
      else pure (.col none t.text)
    | "CASE" =>
      let _ ← advance
      let scrut? ← if ← isKw "WHEN" then pure none else some <$> ParseCtx.expr
      let mut arms : List (Expr × Expr) := []
      while ← eatKw "WHEN" do
        let c ← ParseCtx.expr
        expectKw "THEN"
        let r ← ParseCtx.expr
        arms := arms ++ [(c, r)]
      let els? ← if ← eatKw "ELSE" then some <$> ParseCtx.expr else pure none
      expectKw "END"
      pure (.caseWhen scrut? arms els?)
    | "EXISTS" =>
      let _ ← advance
      if (← isSym "(") && ((← isKw "SELECT" 1) || (← isKw "WITH" 1) || (← isKw "VALUES" 1)) then
        expectSym "("
        let q ← ParseCtx.query
        expectSym ")"
        pure (.exists q false)
      else if ← isSym "(" then
        -- Spark higher-order `exists(array, x -> pred)`
        parseFnCall "EXISTS"
      else if t.text.startsWith "_" && (← peek).kind == .str then
        -- MySQL charset introducer `_utf8mb4 'hola'` / `_latin1 x'...'`
        let s ← advance
        pure (.lit (.string s.text))
      else
        pure (.col none t.text)
    | "CAST" | "TRY_CAST" | "SAFE_CAST" | "TRYCAST" =>
      let isTry := u == "TRY_CAST" || u == "SAFE_CAST" || u == "TRYCAST"
      let _ ← advance
      expectSym "("
      let e ← ParseCtx.expr
      if ← eatSym "," then
        -- ClickHouse 2-arg `CAST(expr, 'TypeName')`
        let tyExpr ← ParseCtx.expr
        expectSym ")"
        let tyName := match tyExpr with | .lit (.string s) => s | _ => "TEXT"
        pure (.cast e (.raw tyName) isTry)
      else
        expectKw "AS"
        if ← eatKw "FORMAT" then
          -- Teradata `CAST('1992-01' AS FORMAT 'YYYY-DD')`
          let _ ← ParseCtx.expr
          expectSym ")"
          pure (.cast e (.raw "FORMAT") isTry)
        else
          let ty ← parseSqlType
          -- Optional Snowflake `RENAME FIELDS` / `ADD FIELDS` and BigQuery/Polars `FORMAT '...' [AT TIME ZONE '...']`
          if (← isKw "RENAME") || (← isKw "ADD") then
            if ← isKw "FIELDS" 1 then let _ ← advance; let _ ← advance
          if ← eatKw "FORMAT" then
            let _ ← ParseCtx.expr
            if ← eatKw "AT" then
              let _ ← eatKw "TIME"; let _ ← eatKw "ZONE"; let _ ← ParseCtx.expr
          expectSym ")"
          pure (.cast e ty isTry)
    | "EXTRACT" =>
      let _ ← advance
      expectSym "("
      if (← peek).kind == .str then
        -- Spark 2-arg form `extract('year', ts)`
        let fExpr ← ParseCtx.expr
        expectSym ","
        let e ← ParseCtx.expr
        expectSym ")"
        pure (.fn "EXTRACT" false [fExpr, e] none [] none)
      else
        let field ← parseIdent
        if ← eatSym "," then
          -- ClickHouse 2-arg `extract(haystack, pattern)`
          let pat ← ParseCtx.expr
          expectSym ")"
          pure (.fn "EXTRACT" false [.col none field, pat] none [] none)
        else
          -- BigQuery `EXTRACT(WEEK(THURSDAY) FROM d)`
          if ← eatSym "(" then
            let _ ← parseIdent
            expectSym ")"
          expectKw "FROM"
          let e ← ParseCtx.expr
          expectSym ")"
          pure (.fn "EXTRACT" false [.lit (.string field.toUpper), e] none [] none)
    | "IDENTIFIER" =>
      let name ← parseIdent
      if ← isSym "(" then parseFnCall name
      else pure (.col none name)
    | "ARRAY" | "LIST" | "MULTISET" =>
      let _ ← advance
      if ← eatSym "<" then
        let _ ← parseSqlType
        expectTypeGt
      if ← eatSym "[" then
        let mut xs : List Expr := []
        if !(← isSym "]") then
          repeat
            xs := xs ++ [← ParseCtx.expr]
            if !(← eatSym ",") then break
            if ← isSym "]" then break
        expectSym "]"
        pure (.arrayLit xs)
      else if (← isSym "(") && ((← isKw "SELECT" 1) || (← isKw "WITH" 1)) then
        -- BigQuery / GoogleSQL `ARRAY(SELECT ...)`
        expectSym "("
        let q ← ParseCtx.query
        expectSym ")"
        pure (.fn u false [.subquery q] none [] none)
      else if ← isSym "(" then
        parseFnCall u
      else if t.text.startsWith "_" && (← peek).kind == .str then
        -- MySQL charset introducer `_utf8mb4 'hola'` / `_latin1 x'...'`
        let s ← advance
        pure (.lit (.string s.text))
      else
        pure (.col none t.text)
    | "STRUCT" =>
      let _ ← advance
      if ← eatSym "<>" then pure ()
      else if ← eatSym "<" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "<" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ">" then depth := depth - 1
      if ← isSym "(" then
        parseFnCall "STRUCT"
      else if ← eatSym "{" then
        -- GoogleSQL `STRUCT{f1: expr, f2: expr}`
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "{" then depth := depth + 1
          else if tk.kind == .sym && tk.text == "}" then depth := depth - 1
        pure (.mapLit [])
      else if t.text.startsWith "_" && (← peek).kind == .str then
        -- MySQL charset introducer `_utf8mb4 'hola'` / `_latin1 x'...'`
        let s ← advance
        pure (.lit (.string s.text))
      else
        pure (.col none t.text)
    | "MAP" =>
      let _ ← advance
      if ← eatSym "[" then
        let mut xs : List Expr := []
        if !(← isSym "]") then
          repeat
            xs := xs ++ [← ParseCtx.expr]
            if !(← eatSym ",") then break
        expectSym "]"
        pure (.mapLit xs)
      else if ← eatSym "{" then
        let mut xs : List Expr := []
        if !(← isSym "}") then
          repeat
            let k ← ParseCtx.expr
            if ← eatSym ":" then
              let v ← ParseCtx.expr
              xs := xs ++ [k, v]
            else
              xs := xs ++ [k]
            if !(← eatSym ",") then break
            if ← isSym "}" then break
        expectSym "}"
        pure (.mapLit xs)
      else if ← isSym "(" then
        parseFnCall "MAP"
      else if t.text.startsWith "_" && (← peek).kind == .str then
        -- MySQL charset introducer `_utf8mb4 'hola'` / `_latin1 x'...'`
        let s ← advance
        pure (.lit (.string s.text))
      else
        pure (.col none t.text)
    | "CURRENT_TIMESTAMP" | "CURRENT_DATE" | "LOCALTIMESTAMP" =>
      let _ ← advance
      if ← eatSym "(" then
        let mut args : List Expr := []
        if !(← isSym ")") then
          repeat
            args := args ++ [← ParseCtx.expr]
            if !(← eatSym ",") then break
        expectSym ")"
        pure (.fn u false args none [] none)
      else
        pure (.fn u false [] none [] none)
    | "APPROXIMATE" =>
      -- Redshift `SELECT APPROXIMATE COUNT(DISTINCT y)`
      let _ ← advance
      parsePrimary
    | _ =>
      let _ ← advance
      if (← isSym "(") && !((← isSym "+" 1) && (← isSym ")" 2)) &&
         !((← isKw "NAMED" 1) || (← isKw "TITLE" 1) || (← isKw "FORMAT" 1) || (← isKw "CASESPECIFIC" 1)) then
        parseFnCall t.text
      else if t.text.startsWith "_" && (← peek).kind == .str then
        -- MySQL charset introducer `_utf8mb4 'hola'` / `_latin1 x'...'`
        let s ← advance
        pure (.lit (.string s.text))
      else
        pure (.col none t.text)
  | _ => fail "expected expression"

@[nospecialize, noinline] private partial def parsePostfix : P Expr := do
  let mut e ← parsePrimary
  repeat
    let st ← get
    let t0 := st.peek 0
    let t1 := st.peek 1
    if st.isSym "::" then
      let _ ← advance
      let ty ← parseSqlType
      e := .cast e ty false
    else if st.isSym ":" && st.isSym "[" 1 then
      -- Databricks variant path `c1:["foo bar"]`
      let _ ← advance
    else if st.isSym ":" && (t1.kind == .word || t1.kind == .qident) && !st.isSym "(" 2 &&
            !(match e with | .lit _ => true | _ => false) &&
            !st.isAnyKw ["TRUE", "FALSE", "NULL"] 1 then
      -- Snowflake semi-structured path `top:field` / `top:"field"` (not ternary `: TRUE` or literal!)
      let _ ← advance
      let tk ← advance
      e := .fieldAccess e tk.text
    else if st.isSym "!" && (t1.kind == .word || t1.kind == .qident) then
      -- Snowflake ML/Cortex `model!func(...)`
      let _ ← advance
      let tk ← advance
      if ← isSym "(" then e ← parseFnCall tk.text
      else e := .fieldAccess e tk.text
    else if st.isSym "(" && st.isSym "+" 1 && st.isSym ")" 2 then
      -- Oracle/Snowflake outer join operator `t2.c2 (+)`
      let _ ← advance; let _ ← advance; let _ ← advance
    else if st.isSym "?" && st.isSym "::" 1 then
      -- GoogleSQL safe cast operator `1 ?:: int64`
      let _ ← advance; let _ ← advance
      let ty ← parseSqlType
      e := .cast e ty true
    else if st.isSym "?" && st.dialect == .clickhouse then
      -- ClickHouse ternary `cond ? a : b` (leave `?` in Postgres as JSONB key-exists operator!)
      let _ ← advance
      let tBranch ← ParseCtx.expr
      expectSym ":"
      let fBranch ← ParseCtx.expr
      e := .caseWhen none [(e, tBranch)] (some fBranch)
    else if st.isSym "[" then
      let _ ← advance
      -- Support empty `[]` (ClickHouse `json.a.b[].c`), subscript `a[i]`, and slice `a[lo:hi:step]` / `a[:-:-1]`
      if ← eatSym "]" then
        e := .subscript e (.lit .null)
      else
        let idx ← if ← isSym ":" then pure (.lit .null) else ParseCtx.expr
        while ← eatSym ":" do
          let st' ← get
          if st'.isSym "-" && st'.isAnySym [":", "]"] 1 then
            let _ ← advance
          else if !st'.isAnySym ["]", ":"] then
            let _ ← ParseCtx.expr
        expectSym "]"
        e := .subscript e idx
    else if t0.kind == .realLit && t0.text.startsWith "." then
      -- BigQuery/ClickHouse `data.144`, `data.144A_FLAG`, `t.1a`, `STRING(data.1e10)`, `(expr).1`
      let nTok ← advance
      let mut field := nTok.text.drop 1
      let nt ← peek
      if nt.kind == .word && nt.pos == nTok.pos + nTok.text.length then
        let wTok ← advance
        field := field ++ wTok.text
      e := .fieldAccess e field
    else if st.isSym "." then
      let _ ← advance
      let st' ← get
      let nt := st'.peek 0
      if st'.isSym "*" then
        let _ ← advance
        match e with
        | .col none tbl => e := .star (some tbl)
        | _ => e := .star none
      else if st'.isSym ":" then
        let _ ← advance
        -- ClickHouse JSON typed path `json.a.:Int64`
        let ty ← parseSqlType
        e := .cast e ty false
      else if st'.isSym "(" then
        let _ ← advance
        -- GoogleSQL chained call `(val).(safe.sqrt)()`
        let fn ← parseDottedIdent
        expectSym ")"
        if ← isSym "(" then
          e ← parseFnCall fn
        else
          e := .fieldAccess e fn
      else if nt.kind == .intLit then
        -- ClickHouse tuple positional field `t.1`
        let n ← advance
        e := .fieldAccess e n.text
      else if nt.kind == .sym && nt.text == "$" then
        -- Snowflake stage positional column `t.$1`
        let _ ← advance
        let n ← advance
        e := .fieldAccess e ("$" ++ n.text)
      else if st'.isSym "[" then
        let _ ← advance
        -- SQLite/T-SQL bracketed field `[a].[b]`
        let field ← parseIdent
        expectSym "]"
        e := .fieldAccess e field
      else if st'.isSym "^" then
        let _ ← advance
        -- ClickHouse `col.^nested`
        let field ← parseIdent
        e := .fieldAccess e ("^" ++ field)
      else
        let field ← parseIdent
        let st2 ← get
        -- Spark dynamic identifier: `map('a', 1).IDENTIFIER('a')`
        if field.toUpper == "IDENTIFIER" && st2.isSym "(" then
          expectSym "("
          let _ ← ParseCtx.expr
          expectSym ")"
          e := .fieldAccess e field
        else if st2.isSym "(" && !(st2.isSym "+" 1 && st2.isSym ")" 2) then
          -- Qualified function call: `default.myDoubleAvg(x)` or chained `a.sqrt()` (not Oracle `(+)`!)
          let qName := match e with | .col none tbl => s!"{tbl}.{field}" | _ => field
          e ← parseFnCall qName
        else match e with
          | .col none tbl => e := .col (some tbl) field
          | _ => e := .fieldAccess e field
    else if st.isSym "(" && st.isAnyKw ["NAMED", "TITLE", "FORMAT", "CASESPECIFIC"] 1 then
      -- Teradata expression attribute `x (NAMED result)` / `x (TITLE '...')` / `x (FORMAT '...')`
      let _ ← advance
      skipBalancedParens
    else if st.isSym "(" then
      -- ClickHouse parametric function call: `quantile(0.5)(a)` / `HISTOGRAM(0.5, 0.6)(x, y)`
      match e with
      | .fn fnName _ _ _ _ _ => e ← parseFnCall fnName
      | _ => break
    else if st.isKw "AT" && st.isKw "TIME" 1 && st.isKw "ZONE" 2 then
      let _ ← advance; let _ ← advance; let _ ← advance
      let tz ← parsePrimary
      e := .fn "AT_TIME_ZONE" false [e, tz] none [] none
    else if st.isKw "APPLY" && st.isSym "(" 1 then
      -- ClickHouse `COLUMNS('.*field') APPLY(toUInt64)`
      let _ ← advance
      expectSym "("
      let _ ← ParseCtx.expr
      expectSym ")"
    else if st.isKw "UESCAPE" then
      let _ ← advance; let _ ← advance
    else if st.isKw "AGAINST" && st.isSym "(" 1 then
      -- MySQL `MATCH(...) AGAINST('abc' IN BOOLEAN MODE)`
      let _ ← advance; let _ ← advance
      skipBalancedParens
    else if st.isKw "COLLATE" then
      -- GoogleSQL / Postgres `expr COLLATE "binary"` or `COLLATE @collation_name`
      let _ ← advance
      let _ ← eatSym "@"
      let _ ← advance
    else if t0.kind == .word && isIntervalUnitWord t0.text &&
            (st.isAnyKw ["AS", "TO", "FROM", "WHERE", "AND", "OR"] 1 ||
             st.isAnySym [",", ")", ";", "=", "<", ">", "<=", ">=", "<>", "!=", "*", "/", "+", "-"] 1 ||
             t1.kind == .eof) &&
            (match e with | .binOp "-" _ _ => true | _ => false) then
      -- ANSI/Calcite/Feldera interval qualifier after subtraction: `(c1 - c2) MONTH`, `(c1 - c2) DAY TO SECOND`
      let _ ← advance
      if ← eatKw "TO" then
        let _ ← advance
    else if st.isKw "WATERMARK" then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← advance
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← ParseCtx.expr
    else
      break
  pure e

@[nospecialize, noinline] private partial def parseUnary : P Expr := do
  let t ← peek
  if t.kind == .sym && (t.text == "-" || t.text == "+" || t.text == "~" || t.text == "!" || t.text == "|/" || t.text == "||/" ||
     (t.text == "@" && ((← isSym "(" 1) || ((← peek 1).kind == .word && (← peek 2).kind == .str)))) then
    let _ ← advance
    let e ← parseUnary
    return .unOp t.text e
  if (← eatKw "PRIOR") || (← eatKw "CONNECT_BY_ROOT") ||
     ((← isKw "BINARY") && ((← peek 1).kind == .word || (← peek 1).kind == .str || (← isSym "(" 1))) then
    if ← isKw "BINARY" then let _ ← advance
    let e ← parseUnary
    return .unOp t.text.toUpper e
  parsePostfix

@[nospecialize, noinline] private partial def parseMultiplicative : P Expr := do
  let mut lhs ← parseUnary
  repeat
    let t ← peek
    if t.kind == .sym && (t.text == "*" || t.text == "/" || t.text == "//" ||
       (t.text == "%" && (← peek 1).kind != .eof && !(← isSym ";" 1) && !(← isSym ")" 1) && !(← isSym "," 1) &&
        !(← isKw "OFFSET" 1) && !(← isKw "BY" 1) && !(← isKw "WHERE" 1) && !(← isKw "SETTINGS" 1) &&
        !(← isKw "FORMAT" 1) && !(← isKw "REPEATABLE" 1) && !(← isKw "SEED" 1) && !(← isKw "ORDER" 1) &&
        !(← isKw "GROUP" 1) && !(← isKw "HAVING" 1) && !(← isKw "LIMIT" 1))) then
      let _ ← advance
      let rhs ← parseUnary
      lhs := .binOp t.text lhs rhs
    else if ((← isKw "DIV") || (← isKw "MOD")) &&
            (← peek 1).kind != .eof && !(← isSym "," 1) && !(← isSym ";" 1) && !(← isSym ")" 1) && !(← isKw "FROM" 1) then
      let _ ← advance
      let rhs ← parseUnary
      lhs := .binOp "DIV" lhs rhs
    else if (← isKw "APPLY") && (← isSym "(" 1) then
      -- ClickHouse `COLUMNS('.*field') APPLY(toUInt64)`
      let _ ← advance
      expectSym "("
      let _ ← ParseCtx.expr
      expectSym ")"
    else if (← eatKw "UESCAPE") then
      let _ ← advance
    else if (← isKw "AGAINST") && (← isSym "(" 1) then
      -- MySQL `MATCH(...) AGAINST('abc' IN BOOLEAN MODE)`
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if (← eatKw "COLLATE") then
      -- GoogleSQL / Postgres `expr COLLATE "binary"` or `COLLATE @collation_name`
      let _ ← eatSym "@"
      let _ ← advance
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← ParseCtx.expr
    else
      break
  pure lhs

@[nospecialize, noinline] private partial def parseAdditiveImpl : P Expr := do
  let mut lhs ← parseMultiplicative
  repeat
    let t ← peek
    if t.kind == .sym && ["+", "-", "||", "|", "^", "&", "->", "->>", "#>", "#>>", "<<", ">>"].contains t.text &&
       !(t.text == "|" && (← isSym ">" 1)) &&
       !(t.text == "->" && ((← isKw "NOT" 1) || (← isKw "CASE" 1) || (← isKw "EXISTS" 1))) then
      let _ ← advance
      let rhs ← parseMultiplicative
      lhs := .binOp t.text lhs rhs
    else if (← isKw "APPLY") && (← isSym "(" 1) then
      -- ClickHouse `COLUMNS('.*field') APPLY(toUInt64)`
      let _ ← advance
      expectSym "("
      let _ ← ParseCtx.expr
      expectSym ")"
    else if (← eatKw "UESCAPE") then
      let _ ← advance
    else if (← isKw "AGAINST") && (← isSym "(" 1) then
      -- MySQL `MATCH(...) AGAINST('abc' IN BOOLEAN MODE)`
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if (← eatKw "COLLATE") then
      -- GoogleSQL / Postgres `expr COLLATE "binary"` or `COLLATE @collation_name`
      let _ ← eatSym "@"
      let _ ← advance
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← ParseCtx.expr
    else
      break
  pure lhs

@[nospecialize, noinline] private partial def parseComparison : P Expr := do
  let mut lhs ← ParseCtx.additive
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
        let rhs ← ParseCtx.additive
        loop (.isDistinctFrom lhs rhs neg)
      else if ← eatKw "LABELED" then
        -- GoogleSQL graph `n IS [NOT] LABELED Account` / `e IS LABELED % | ! %`
        repeat
          let _ := (← eatSym "!") || (← eatSym "(")
          if ← eatSym "%" then pure () else let _ ← parseIdent
          let _ ← eatSym ")"
          if !((← eatSym "|") || (← eatSym "&")) then break
        loop (.isNull lhs neg)
      else if (← eatKw "SOURCE") || (← eatKw "DESTINATION") then
        -- GoogleSQL graph `a IS [NOT] SOURCE|DESTINATION OF t`
        expectKw "OF"
        let _ ← parsePostfix
        loop (.isNull lhs neg)
      else if ← eatKw "JSON" then
        -- Postgres `x IS [NOT] JSON [VALUE|SCALAR|OBJECT|ARRAY] [[WITH|WITHOUT] UNIQUE KEYS]`
        let _ := (← eatKw "VALUE") || (← eatKw "SCALAR") || (← eatKw "OBJECT") || (← eatKw "ARRAY")
        let _ := (← eatKw "WITH") || (← eatKw "WITHOUT")
        if ← eatKw "UNIQUE" then let _ ← eatKw "KEYS"
        loop (.isNull lhs neg)
      else
        -- SQLite `x IS [NOT] y`
        let rhs ← ParseCtx.additive
        loop (.binOp (if neg then "<>" else "=") lhs rhs)
    else if (← isKw "NOT") && (← isSym "=" 1) then
      -- Teradata `a NOT= b`
      let _ ← advance; let _ ← advance
      let rhs ← ParseCtx.additive
      loop (.binOp "<>" lhs rhs)
    else if (← isKw "SOUNDS") && (← isKw "LIKE" 1) then
      let _ ← advance; let _ ← advance
      let rhs ← ParseCtx.additive
      loop (.binOp "LIKE" lhs rhs)
    else if (← isKw "OVERLAPS") && (← peek 1).kind != .eof && !(← isSym "," 1) && !(← isSym ";" 1) && !(← isSym ")" 1) && !(← isKw "FROM" 1) then
      let _ ← advance
      let rhs ← ParseCtx.additive
      loop (.binOp "OVERLAPS" lhs rhs)
    else if (← isKw "OPERATOR") && (← isSym "(" 1) then
      -- Postgres `a OPERATOR(pg_catalog.~) b`
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      let rhs ← ParseCtx.additive
      loop (.binOp "OPERATOR" lhs rhs)
    else if (← isKw "NOT") && (← isKw "NULL" 1) then
      -- SQLite `a NOT NULL`
      let _ ← advance; let _ ← advance
      loop (.isNull lhs true)
    else if (← eatKw "ISNULL") || (← eatKw "NOTNULL") then
      loop (.isNull lhs false)
    else
      let _ ← eatKw "GLOBAL"
      let neg ← if (← isKw "NOT") &&
          ((← isKw "IN" 1) || (← isKw "BETWEEN" 1) || (← isKw "LIKE" 1) ||
           (← isKw "ILIKE" 1) || (← isKw "RLIKE" 1) || (← isKw "REGEXP" 1) || (← isKw "SIMILAR" 1) ||
           (← isKw "MEMBER" 1) ||
           (← isKw "MATCH" 1) || (← isKw "MATCH_ANY" 1) || (← isKw "MATCH_ALL" 1) ||
           (← isKw "MATCH_PHRASE" 1) || (← isKw "MATCH_PHRASE_PREFIX" 1) || (← isKw "MATCH_PHRASE_EDGE" 1) || (← isKw "MATCH_REGEXP" 1)) then
        let _ ← advance; pure true
      else pure false
      if ← eatKw "IN" then
        if ← eatKw "UNNEST" then
          expectSym "("
          let arr ← ParseCtx.expr
          expectSym ")"
          loop (.inList lhs neg [arr])
        else if ← eatSym "(" then
          if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") then
            let q ← ParseCtx.query
            expectSym ")"
            loop (.inSubquery lhs neg q)
          else
            let mut xs : List Expr := []
            if !(← isSym ")") then
              repeat
                xs := xs ++ [← ParseCtx.expr]
                if !(← eatSym ",") then break
            expectSym ")"
            loop (.inList lhs neg xs)
        else
          -- ClickHouse `x IN tbl` / `x IN 1 + 2` without parens
          let rhs ← ParseCtx.additive
          loop (.inList lhs neg [rhs])
      else if ← eatKw "BETWEEN" then
        let _ := (← eatKw "SYMMETRIC") || (← eatKw "ASYMMETRIC")
        let lo ← ParseCtx.additive
        while ← eatSym "," do let _ ← ParseCtx.additive
        expectKw "AND"
        let hi ← ParseCtx.additive
        if ← eatKw "EACH" then let _ ← ParseCtx.additive
        loop (.between lhs lo hi neg)
      else if ← eatKw "LIKE" then
        let _ := (← eatKw "ALL") || (← eatKw "ANY") || (← eatKw "SOME")
        let pat ← if ← eatKw "UNNEST" then do expectSym "("; let a ← ParseCtx.expr; expectSym ")"; pure a
          else ParseCtx.additive
        if ← eatKw "ESCAPE" then let _ ← ParseCtx.additive
        loop (.like lhs pat false neg false)
      else if ← eatKw "ILIKE" then
        let _ := (← eatKw "ALL") || (← eatKw "ANY") || (← eatKw "SOME")
        let pat ← if ← eatKw "UNNEST" then do expectSym "("; let a ← ParseCtx.expr; expectSym ")"; pure a
          else ParseCtx.additive
        if ← eatKw "ESCAPE" then let _ ← ParseCtx.additive
        loop (.like lhs pat true neg false)
      else if (← isKw "SIMILAR") && (← isKw "TO" 1) then
        let _ ← advance; let _ ← advance
        let pat ← ParseCtx.additive
        if ← eatKw "ESCAPE" then let _ ← ParseCtx.additive
        loop (.like lhs pat false neg true)
      else if (← isKw "MEMBER") && (← isKw "OF" 1) then
        let _ ← advance; let _ ← advance
        let rhs ← ParseCtx.additive
        loop (.binOp "IN" lhs rhs)
      else if ((← isKw "RLIKE") || (← isKw "REGEXP") ||
              (← isKw "MATCH") || (← isKw "MATCH_ANY") || (← isKw "MATCH_ALL") ||
              (← isKw "MATCH_PHRASE") || (← isKw "MATCH_PHRASE_PREFIX") || (← isKw "MATCH_PHRASE_EDGE") || (← isKw "MATCH_REGEXP")) &&
              (← peek 1).kind != .eof && !(← isSym "," 1) && !(← isSym ";" 1) && !(← isSym ")" 1) && !(← isKw "FROM" 1) then
        let _ ← advance
        let pat ← ParseCtx.additive
        if (← isKw "USING") && (← isKw "ANALYZER" 1) then
          let _ ← advance; let _ ← advance; let _ ← advance
        loop (.like lhs pat false neg true)
      else if neg then
        fail "unexpected NOT"
      else
        let t ← peek
        if t.kind == .sym && ["=", "==", "<>", "!=", "<=>", "<", "<=", ">", ">=", "~", "~*", "!~", "!~*", "~~", "~~*", "!~~", "!~~*", "&&", "@>", "<@", "^@", "?", "?|", "?&", "@?", "@@", "^=", "-|-", "<->", "<<->>"].contains t.text then
          let _ ← advance
          let _ := (← eatKw "ANY") || (← eatKw "ALL") || (← eatKw "SOME")
          let rhs ← if ← eatKw "UNNEST" then do
            expectSym "("; let a ← ParseCtx.expr; expectSym ")"; pure a
          else ParseCtx.additive
          let op := if t.text == "!=" then "<>" else if t.text == "==" then "=" else t.text
          loop (.binOp op lhs rhs)
        else if t.kind == .word && ["LT", "LE", "GT", "GE", "EQ", "NE"].contains t.text.toUpper &&
                (← peek 1).kind != .eof && !(← isSym "," 1) && !(← isSym ";" 1) && !(← isSym ")" 1) && !(← isKw "FROM" 1) then
          let _ ← advance
          let rhs ← ParseCtx.additive
          loop (.binOp t.text.toUpper lhs rhs)
        else
          pure lhs

@[nospecialize, noinline] private partial def parseNot : P Expr := do
  if ← eatKw "NOT" then
    if ← eatKw "EXISTS" then
      expectSym "("
      let q ← ParseCtx.query
      expectSym ")"
      return .exists q true
    let e ← parseNot
    return .unOp "NOT" e
  parseComparison

@[nospecialize, noinline] private partial def parseAnd : P Expr := do
  let mut lhs ← parseNot
  while ← eatKw "AND" do
    let rhs ← parseNot
    lhs := .binOp "AND" lhs rhs
  pure lhs

@[nospecialize, noinline] private partial def parseOr : P Expr := do
  let mut lhs ← parseAnd
  while (← eatKw "OR") || (← eatKw "XOR") do
    let rhs ← parseAnd
    lhs := .binOp "OR" lhs rhs
  pure lhs

@[nospecialize, noinline] private partial def parseExprImpl : P Expr := do
  let lhs ← parseOr
  -- Spark/ClickHouse `x -> body`, ksqlDB `x => body`, and MySQL `@var := expr`
  if (← eatSym "->") || (← eatSym "=>") || (← eatSym ":=") then
    let body ← ParseCtx.expr
    pure (.binOp "->" lhs body)
  else
    pure lhs

mutual
private partial def parsePatternAtom : P PatternTerm := do
  let base ← if ← eatSym "(" then
    let inner ← parsePatternAlt
    expectSym ")"
    pure inner
  else if (← eatSym "^") || (← eatSym "$") then
    pure (.var "^")
  else if (← peek).kind == .str && (← peek).text == "" then
    -- GoogleSQL `PATTERN ( a? $$$$ )` tokenized as empty `$$...$$`
    let _ ← advance
    pure (.var "$")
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

end

@[nospecialize, noinline] private partial def parseMatchRecognize (input : Relation) : P Relation := do
  expectSym "("
  let mut partBy : List Expr := []
  if ← eatKw "PARTITION" then
    expectKw "BY"
    repeat
      partBy := partBy ++ [← ParseCtx.expr]
      if !(← eatSym ",") then break
  let mut ordBy : List OrderItem := []
  if ← eatKw "ORDER" then
    expectKw "BY"
    ordBy ← parseOrderList
  let mut measures : List (Expr × String) := []
  if ← eatKw "MEASURES" then
    repeat
      let e ← ParseCtx.expr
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
  -- Trino / SQL:2016 `SUBSET AB = (A, B), ...`
  if ← eatKw "SUBSET" then
    repeat
      let _ ← parseIdent; expectSym "="
      expectSym "("
      repeat
        let _ ← parseIdent
        if !(← eatSym ",") then break
      expectSym ")"
      if !(← eatSym ",") then break
  let mut defines : List (String × Expr) := []
  if ← eatKw "DEFINE" then
    repeat
      let v ← parseIdent
      expectKw "AS"
      let e ← ParseCtx.expr
      defines := defines ++ [(v, e)]
      if !(← eatSym ",") then break
  -- GoogleSQL `MATCH_RECOGNIZE (... OPTIONS (...))`
  if ← eatKw "OPTIONS" then
    if ← eatSym "(" then
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
  expectSym ")"
  let alias? ← parseOptionalAlias
  pure (.matchRecognize input {
    partitionBy := partBy, orderBy := ordBy, measures,
    rowsPerMatch, afterMatchSkip := skipTo, pattern, within?, defines
  } alias?)

-- ### Windowing TVF Parser

@[nospecialize, noinline] private partial def parseWindowTvf : P Relation := do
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
        let q ← ParseCtx.query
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
    else if (← isSym "(") && ((← isKw "SELECT" 1) || (← isKw "WITH" 1) || (← isKw "VALUES" 1)) then
      expectSym "("
      let q ← ParseCtx.query
      expectSym ")"
      inputRel := some (.derived false q none [])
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
    else if ← isKw "INTERVAL" then
      let e ← ParseCtx.expr
      match exprAsInterval? e with
      | some iv => intervals := intervals ++ [(paramName?.getD "", iv)]
      | none => intervals := intervals ++ [(paramName?.getD "", { amount := 1, unit := .second })]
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

@[nospecialize, noinline] private partial def parsePrimaryRelation : P Relation := do
  let lateral ← eatKw "LATERAL"
  if (← isKw "STREAM") && ((← peek 1).kind == .word || (← peek 1).kind == .qident) then
    let _ ← advance
  let rel0 ← (do
    if (← isKw "TABLE") && (← isSym "(" 1) then
      let _ ← advance
      if (← isSym "(") &&
         ((← isKw "TUMBLE" 1) || (← isKw "HOP" 1) || (← isKw "CUMULATE" 1) || (← isKw "SESSION" 1)) then
        parseWindowTvf
      else if (← peek 1).kind == .str || ((← peek 1).kind == .sym && ((← peek 1).text == "$" || (← peek 1).text == "?" || (← peek 1).text == ":")) then
        -- Snowflake `TABLE('t1')` / `TABLE($MYVAR)` / `TABLE(?)` / `TABLE(:BINDING)`
        expectSym "("
        let e ← ParseCtx.expr
        expectSym ")"
        let alias? ← parseOptionalAlias
        let tbl := match e with | .lit (.string s) => s | .col _ s => s | _ => "__table"
        pure (.table tbl alias? [])
      else
        expectSym "("
        let mut fnName ← parseDottedIdent
        if ← eatSym "!" then fnName := fnName ++ "!" ++ (← parseIdent)
        expectSym "("
        let mut args : List Expr := []
        if !(← isSym ")") then
          repeat
            if (← peek 1).kind == .sym && (← peek 1).text == "=>" then
              let _ ← advance; let _ ← advance
            let arg ← (do
              if (← isKw "TABLE") && ((← isSym "(" 1) || (← peek 1).kind == .word) then
                let _ ← advance
                let tArg ← if ← eatSym "(" then
                  if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "VALUES") then
                    let q ← ParseCtx.query; expectSym ")"; pure (.subquery q)
                  else
                    let tbl ← parseDottedIdent; expectSym ")"; pure (.col none tbl)
                else
                  let tbl ← parseDottedIdent
                  if ← eatSym "(" then
                    let mut depth : Nat := 1
                    while depth > 0 && (← peek).kind != .eof do
                      let tk ← advance
                      if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                      else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
                  pure (.col none tbl)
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
              else if (← isKw "MODEL") && ((← peek 1).kind == .word || (← peek 1).kind == .qident) then
                let _ ← advance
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
              else if (← isKw "SELECT") || (← isKw "WITH") then
                .subquery <$> ParseCtx.query
              else
                ParseCtx.expr)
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
        if (← peek 1).kind == .sym && (← peek 1).text == "=>" then
          let _ ← advance; let _ ← advance
        let a ← ParseCtx.expr
        let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
        args := args ++ [a]
        if !(← eatSym ",") then break
      expectSym ")"
      let alias1? ← parseOptionalAlias
      let colAliases1 ← parseColAliasList
      let withOrd ← if ← eatKw "WITH" then
        if (← eatKw "ORDINALITY") || (← eatKw "OFFSET") then pure true
        else pure false
      else pure false
      let alias2? ← parseOptionalAlias
      let colAliases2 ← parseColAliasList
      pure (.tableFunc lateral false "UNNEST" args withOrd (alias1? <|> alias2?) (if colAliases1.isEmpty then colAliases2 else colAliases1))
    else if (← eatKw "GRAPH_TABLE") || (← eatKw "SEMANTIC_VIEW") || (← eatKw "XMLTABLE") || (← eatKw "JSON_TABLE") then
      -- GoogleSQL `GRAPH_TABLE(...)` / Snowflake `SEMANTIC_VIEW(...)` / Postgres `XMLTABLE(...)` / MySQL `JSON_TABLE(...)`
      expectSym "("
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      let alias? ← parseOptionalAlias
      let colAliases ← parseColAliasList
      pure (.tableFunc lateral false "GRAPH_TABLE" [] false alias? colAliases)
    else if ← eatSym "@" then
      -- Snowflake stage reference `@stage/path/file.parquet` or `@"mystage"`
      let mut parts : List String := ["@"]
      while (← peek).kind != .eof do
        let tk ← peek
        if tk.kind == .word || tk.kind == .qident || tk.kind == .intLit || tk.kind == .realLit ||
           (tk.kind == .sym && ["/", ".", "-", "=", "~", "%", ":"].contains tk.text) then
          if tk.kind == .word && ["AS", "WHERE", "JOIN", "INNER", "LEFT", "RIGHT", "FULL", "CROSS",
              "GROUP", "ORDER", "LIMIT", "UNION", "INTERSECT", "EXCEPT", "ON", "USING", "AT", "BEFORE"].contains tk.text.toUpper then
            break
          let _ ← advance
          parts := parts ++ [tk.text]
        else break
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      let alias? ← parseOptionalAlias
      pure (.table (String.join parts) alias? [])
    else if ← eatKw "VALUES" then
      let mut rows : List (List Expr) := []
      repeat
        if ← eatSym "(" then
          let mut row : List Expr := []
          if !(← isSym ")") then
            repeat
              row := row ++ [← ParseCtx.expr]
              let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
              if !(← eatSym ",") then break
          expectSym ")"
          rows := rows ++ [row]
        else
          rows := rows ++ [[← ParseCtx.expr]]
        if !(← eatSym ",") then break
      let alias? ← parseOptionalAlias
      let colAliases ← parseColAliasList
      pure (.derived lateral (.values rows) alias? colAliases)
    else if ← eatSym "(" then
      if (← isKw "SELECT") || (← isKw "WITH") || (← isKw "FROM") then
        let q ← ParseCtx.query
        expectSym ")"
        let alias? ← parseOptionalAlias
        let colAliases ← parseColAliasList
        pure (.derived lateral q alias? colAliases)
      else if (← isKw "PIVOT") || (← isKw "UNPIVOT") then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        let alias? ← parseOptionalAlias
        let colAliases ← parseColAliasList
        pure (.derived lateral (.values []) alias? colAliases)
      else
        let savedSt ← get
        let tryRel : Except String (Relation × PState) :=
          (do
            let inner ← ParseCtx.relation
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
          let q ← ParseCtx.query
          expectSym ")"
          let alias? ← parseOptionalAlias
          let colAliases ← parseColAliasList
          pure (.derived lateral q alias? colAliases)
    else if (← peek).kind == .str then
      -- Polars / DuckDB file path or Snowflake `'@external/location' (FILE_FORMAT => ...)`
      let s ← advance
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      let alias? ← parseOptionalAlias
      pure (.table s.text alias? [])
    else if (← isKw "ROWS") && (← isKw "FROM" 1) then
      -- Postgres `ROWS FROM (FUNC1(...) AS a(...), ...) [WITH ORDINALITY]`
      let _ ← advance; let _ ← advance
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      if (← isKw "WITH") && (← isKw "ORDINALITY" 1) then do let _ ← advance; let _ ← advance
      let alias? ← parseOptionalAlias
      let colAliases ← parseColAliasList
      pure (.tableFunc lateral false "ROWS_FROM" [] false alias? colAliases)
    else if ← eatKw "UNPIVOT" then
      -- Redshift `FROM c, UNPIVOT c.c_orders[0] [AS val AT attr]`
      let _ ← ParseCtx.expr
      let alias? ← parseOptionalAlias
      if ← eatKw "AT" then let _ ← parseIdent
      pure (.table "UNPIVOT" alias? [])
    else if (← isSym "#") && ((← peek 1).kind == .word || (← peek 1).kind == .qident) then
      -- Redshift temp table `FROM #x`
      let _ ← advance
      let n ← parseIdent
      let alias? ← parseOptionalAlias
      pure (.table ("#" ++ n) alias? [])
    else if (← isSym "$") && (← isSym "{" 1) then
      -- Databricks `FROM ${y}`
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "{" then depth := depth + 1
        else if tk.kind == .sym && tk.text == "}" then depth := depth - 1
      let alias? ← parseOptionalAlias
      pure (.table "${var}" alias? [])
    else if ← eatSym "{" then
      -- ClickHouse query param table `{table: Identifier}`
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "{" then depth := depth + 1
        else if tk.kind == .sym && tk.text == "}" then depth := depth - 1
      let alias? ← parseOptionalAlias
      pure (.table "{param}" alias? [])
    else if ((← peek).kind == .word || (← peek).kind == .qident) && (← isSym ":" 1) then
      -- DuckDB colon-alias `FROM r: range(10), v: (VALUES (42)), s: (FROM range(10))`
      let _ ← advance; let _ ← advance
      parsePrimaryRelation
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
                    let q ← ParseCtx.query; expectSym ")"; pure (.subquery q)
                  else
                    let tbl ← parseDottedIdent; expectSym ")"; pure (.col none tbl)
                else
                  let tbl ← parseDottedIdent
                  if ← eatSym "(" then
                    let mut depth : Nat := 1
                    while depth > 0 && (← peek).kind != .eof do
                      let tk ← advance
                      if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                      else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
                  pure (.col none tbl)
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
              else if (← isKw "SELECT") || (← isKw "WITH") then
                .subquery <$> ParseCtx.query
              else
                ParseCtx.expr)
            args := args ++ [arg]
            if !(← eatSym ",") then break
        expectSym ")"
        let withOrd ← if ← eatKw "WITH" then do expectKw "ORDINALITY"; pure true else pure false
        let alias? ← if (← isKw "AS") && (← isSym "(" 1) then do let _ ← advance; pure none else parseOptionalAlias
        let colAliases ← parseColAliasList
        pure (.tableFunc lateral false name args withOrd alias? colAliases)
      else
        let mut tblName := name
        -- BigQuery hyphenated/wildcard/numeric table names: `bigquery-public-data.samples.shakespeare`, `x.*`, `x.y*`, `foo.bar.25x`
        while ((← isSym "-") && ((← peek 1).kind == .word || (← peek 1).kind == .intLit)) ||
              ((← isSym ".") && ((← peek 1).kind == .word || (← peek 1).kind == .qident || (← peek 1).kind == .intLit || (← isSym "*" 1))) ||
              ((← peek).kind == .realLit && (← peek).text.startsWith ".") ||
              (← isSym "*") do
          let tk ← advance
          tblName := tblName ++ tk.text
          if tk.text == "-" || tk.text == "." then
            let nxt ← advance
            tblName := tblName ++ nxt.text
          else if tk.kind == .realLit && (← peek).kind == .word && (← peek).pos == tk.pos + tk.text.length then
            let nxt ← advance
            tblName := tblName ++ nxt.text
        -- Optional Snowflake `CHANGES (INFORMATION => ...)` / `AT (...)` / `BEFORE (...)` / `END (...)`
        repeat
          if (← eatKw "CHANGES") || (← eatKw "AT") || (← eatKw "BEFORE") || (← eatKw "END") then
            if ← eatSym "(" then
              let mut depth : Nat := 1
              while depth > 0 && (← peek).kind != .eof do
                let tk ← advance
                if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
          else break
        if (← isKw "FOR") && ((← isKw "SYSTEM" 1) || (← isKw "VERSION" 1) || (← isKw "TIMESTAMP" 1)) then
          let _ ← advance; let _ ← advance
          let _ ← eatKw "TIME"
          let _ ← eatKw "AS"; let _ ← eatKw "OF"
          let _ ← ParseCtx.expr
        else if ((← isKw "VERSION") || (← isKw "TIMESTAMP")) && (← isKw "AS" 1) then
          let _ ← advance; let _ ← advance; let _ ← eatKw "OF"
          let _ ← ParseCtx.expr
        -- DuckDB `FROM foo: bar` colon-alias
        if ← eatSym ":" then
          let _ ← parseDottedIdent
        let hints ← collectHints
        let alias? ← parseOptionalAlias
        let _ ← parseColAliasList
        -- GoogleSQL implicit UNNEST `FROM t, t.arr elem WITH OFFSET [off]`
        if (← isKw "WITH") && (← isKw "OFFSET" 1) then
          let _ ← advance; let _ ← advance
          let _ ← parseOptionalAlias
        -- DuckDB / Snowflake `AT (...)` or Redshift `AT index` after table alias
        repeat
          if (← eatKw "AT") || (← eatKw "BEFORE") || (← eatKw "CHANGES") then
            if ← eatSym "(" then
              let mut depth : Nat := 1
              while depth > 0 && (← peek).kind != .eof do
                let tk ← advance
                if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
            else if (← peek).kind == .word || (← peek).kind == .qident then
              let _ ← advance
          else break
        pure (.table tblName alias? hints))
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
          args := args ++ [← ParseCtx.expr]
          if !(← eatSym ",") then break
      expectSym ")"
      let tblAlias? ← if ← isKw "AS" then pure none else parseOptionalAlias
      let mut colAliases : List String := []
      if ← eatKw "AS" then
        repeat
          colAliases := colAliases ++ [← parseIdent]
          if !(← eatSym ",") then break
      let tf := Relation.tableFunc true isOuter fnName args false tblAlias? colAliases
      rel := .join (if isOuter then .left else .cross) rel tf none []
    else if (← eatKw "PIVOT") || (← eatKw "UNPIVOT") || (← eatKw "TABLESAMPLE") || (← eatKw "ALIGN") then
      let _ := (← eatKw "INCLUDE") || (← eatKw "EXCLUDE")
      let _ ← eatKw "NULLS"
      let _ := (← eatKw "BERNOULLI") || (← eatKw "SYSTEM") || (← eatKw "ROW") || (← eatKw "BLOCK") || (← eatKw "RESERVOIR")
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      if (← eatKw "REPEATABLE") || (← eatKw "SEED") then
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      if (← isKw "WITH") && (← isKw "WEIGHT" 1) then
        let _ ← advance; let _ ← advance
        let _ ← parseOptionalAlias
      let _ ← parseOptionalAlias
      let _ ← parseColAliasList
    else if (← isKw "SAMPLE") || ((← isKw "USING") && (← isKw "SAMPLE" 1)) then
      let _ ← eatKw "USING"
      let _ ← eatKw "SAMPLE"
      let _ := (← eatKw "RESERVOIR") || (← eatKw "BERNOULLI") || (← eatKw "SYSTEM")
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      else
        let _ ← ParseCtx.additive
        while ← eatSym "," do let _ ← ParseCtx.additive
        let _ := (← eatSym "%") || (← eatKw "PERCENT") || (← eatKw "ROWS") || (← eatKw "ROW")
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        if ← eatKw "OFFSET" then let _ ← ParseCtx.additive
      if (← eatKw "REPEATABLE") || (← eatKw "SEED") then
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if (← isKw "FORCE") || (← isKw "USE") || (← isKw "IGNORE") then
      if (← isKw "INDEX" 1) || (← isKw "KEY" 1) then
        let _ ← advance; let _ ← advance
        let _ := (← eatKw "FOR") && ((← eatKw "JOIN") || (← eatKw "ORDER") || (← eatKw "GROUP"))
        let _ ← eatKw "BY"
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      else break
    else if (← isKw "INDEXED") && (← isKw "BY" 1) then
      let _ ← advance; let _ ← advance; let _ ← parseDottedIdent
    else if (← isKw "NOT") && (← isKw "INDEXED" 1) then
      let _ ← advance; let _ ← advance
    else if (← isKw "PARTITION") && (← isSym "(" 1) then
      -- MySQL `FROM t1 PARTITION(p0)`
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if (← eatKw "FINAL") || (← eatKw "ALL") then
      pure ()
    else if (← isKw "APPLY") && (← isSym "(" 1) then
      -- ClickHouse `COLUMNS('.*field') APPLY(toUInt64)`
      let _ ← advance
      expectSym "("
      let _ ← ParseCtx.expr
      expectSym ")"
    else if (← eatKw "UESCAPE") then
      let _ ← advance
    else if (← isKw "AGAINST") && (← isSym "(" 1) then
      -- MySQL `MATCH(...) AGAINST('abc' IN BOOLEAN MODE)`
      let _ ← advance; let _ ← advance
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if (← eatKw "COLLATE") then
      -- GoogleSQL / Postgres `expr COLLATE "binary"` or `COLLATE @collation_name`
      let _ ← eatSym "@"
      let _ ← advance
    else if (← eatKw "WATERMARK") then
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← ParseCtx.expr
    else
      break
  pure rel

@[nospecialize, noinline] private partial def parseRelationImpl : P Relation := do
  let mut lhs ← parsePrimaryRelation
  -- Standalone `FROM tbl [AS a] FOR SYSTEM_TIME AS OF <expr> [AS a]` (leave JOIN rhs FOR SYSTEM_TIME to temporalJoin below)
  if (← isKw "FOR") && (← isKw "SYSTEM_TIME" 1) then
    let _ ← advance; let _ ← advance; let _ ← eatKw "AS"; let _ ← eatKw "OF"
    let _ ← ParseCtx.expr
    let _ ← parseOptionalAlias
  repeat
    -- ClickHouse `[LEFT|INNER] ARRAY JOIN expr [AS alias], ...`
    if ((← isKw "ARRAY") && (← isKw "JOIN" 1)) ||
       (((← isKw "LEFT") || (← isKw "INNER")) && (← isKw "ARRAY" 1) && (← isKw "JOIN" 2)) then
      let _ := (← eatKw "LEFT") || (← eatKw "INNER")
      expectKw "ARRAY"
      expectKw "JOIN"
      repeat
        let _ ← ParseCtx.expr
        let _ ← parseOptionalAlias
        if !(← eatSym ",") then break
      continue
    let savedJoinIdx := (← get).idx
    let joinKind? : Option JoinKind ← (do
      -- Do not consume LEFT/RIGHT/FULL/INNER when followed by a set operation (GoogleSQL `FULL EXCEPT ALL`)
      if ((← isKw "LEFT") || (← isKw "RIGHT") || (← isKw "FULL") || (← isKw "INNER")) &&
         ((← isKw "UNION" 1) || (← isKw "INTERSECT" 1) || (← isKw "EXCEPT" 1) || (← isKw "OUTER" 1) && ((← isKw "UNION" 2) || (← isKw "INTERSECT" 2) || (← isKw "EXCEPT" 2))) then
        return none
      let _ ← eatKw "NATURAL"
      let _ ← eatKw "GLOBAL"
      let _ := (← eatKw "ANY") || (← eatKw "ALL") || (← eatKw "ASOF") || (← eatKw "SEMI") || (← eatKw "ANTI") || (← eatKw "POSITIONAL")
      if ← eatKw "JOIN" then
        -- DuckDB `JOIN BY (TYPE left/inner/MARK)`
        if (← isKw "BY") && (← isSym "(" 1) then
          let _ ← advance; let _ ← advance
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        pure (some .inner)
      else if ← eatKw "INNER" then do let _ ← eatKw "DIRECTED"; expectKw "JOIN"; pure (some .inner)
      else if ← eatKw "CROSS" then do
        if ← eatKw "APPLY" then pure (some .cross)
        else do let _ ← eatKw "DIRECTED"; expectKw "JOIN"; pure (some .cross)
      else if (← isKw "OUTER") && (← isKw "APPLY" 1) then do
        let _ ← advance; let _ ← advance; pure (some .left)
      else if ← eatKw "LEFT" then
        if ← eatKw "SEMI" then do expectKw "JOIN"; pure (some .leftSemi)
        else if ← eatKw "ANTI" then do expectKw "JOIN"; pure (some .leftAnti)
        else do
          let _ := (← eatKw "OUTER") || (← eatKw "ANY") || (← eatKw "ALL") || (← eatKw "DIRECTED") || (← eatKw "ASOF")
          expectKw "JOIN"; pure (some .left)
      else if (← eatKw "PASTE") || (← eatKw "STRAIGHT_JOIN") then do
        let _ ← eatKw "JOIN"; pure (some .inner)
      else if ← eatKw "RIGHT" then
        if ← eatKw "SEMI" then do expectKw "JOIN"; pure (some .right)
        else if ← eatKw "ANTI" then do expectKw "JOIN"; pure (some .right)
        else do
          let _ := (← eatKw "OUTER") || (← eatKw "ANY") || (← eatKw "ALL") || (← eatKw "DIRECTED")
          expectKw "JOIN"; pure (some .right)
      else if ← eatKw "FULL" then do
        let _ := (← eatKw "OUTER") || (← eatKw "ANY") || (← eatKw "ALL") || (← eatKw "DIRECTED")
        expectKw "JOIN"; pure (some .full)
      else pure none)
    match joinKind? with
    | none =>
      modify fun st => { st with idx := savedJoinIdx }
      break
    | some jk =>
      let rhs ← parsePrimaryRelation
      -- Optional ksqlDB stream-stream join `WITHIN <n> <unit> | WITHIN (<n> <unit>, <m> <unit>) [GRACE PERIOD <n> <unit>]`
      if ← eatKw "WITHIN" then
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        else
          let _ ← advance; let _ ← advance
        if (← isKw "GRACE") && (← isKw "PERIOD" 1) then
          let _ ← advance; let _ ← advance; let _ ← advance; let _ ← advance
      -- Check for Flink temporal join: `FOR SYSTEM_TIME AS OF <expr>`
      if ← eatKw "FOR" then
        expectKw "SYSTEM_TIME"
        expectKw "AS"
        expectKw "OF"
        let asOf ← ParseCtx.expr
        -- Optional alias after `FOR SYSTEM_TIME AS OF` (some Flink queries put alias after)
        let extraAlias? ← parseOptionalAlias
        let on? ← if ← eatKw "ON" then some <$> ParseCtx.expr else pure none
        let (bTable, bAlias?) := match rhs with
          | .table n a _ => (n, a <|> extraAlias?)
          | _ => ("__build", extraAlias?)
        lhs := .temporalJoin jk lhs bTable bAlias? asOf on?
      else
        let (on?, usingCols) ← (do
          -- Snowflake / Feldera `ASOF JOIN u MATCH_CONDITION [(] t.ts >= u.ts [)]`
          if ← eatKw "MATCH_CONDITION" then
            let mc ← if ← eatSym "(" then do
                let e ← ParseCtx.expr
                expectSym ")"
                pure e
              else ParseCtx.expr
            if ← eatKw "ON" then
              let on2 ← ParseCtx.expr
              pure (some (.binOp "AND" mc on2), [])
            else if ← eatKw "USING" then
              expectSym "("
              let mut cols : List String := []
              repeat
                cols := cols ++ [← parseIdent]
                if !(← eatSym ",") then break
              expectSym ")"
              pure (some mc, cols)
            else pure (some mc, [])
          -- DuckDB `JOIN b [APPROX] NEAREST n BY DISTANCE expr`
          else if (← isKw "NEAREST") || ((← isKw "APPROX") && (← isKw "NEAREST" 1)) then
            let _ ← eatKw "APPROX"; let _ ← eatKw "NEAREST"
            let _ ← ParseCtx.expr
            if ← eatKw "BY" then
              let _ ← eatKw "DISTANCE"
              let _ ← ParseCtx.expr
            pure (none, [])
          else if ← eatKw "ON" then
            let mut cond ← ParseCtx.expr
            while ← eatKw "ON" do
              let c2 ← ParseCtx.expr
              cond := .binOp "AND" cond c2
            pure (some cond, [])
          else if ← eatKw "USING" then
            if ← eatSym "(" then
              let mut cols : List String := []
              repeat
                cols := cols ++ [← parseDottedIdent]
                if !(← eatSym ",") then break
              expectSym ")"
              pure (none, cols)
            else
              -- ClickHouse unparenthesized `JOIN bar USING id, name`
              let mut cols : List String := []
              repeat
                cols := cols ++ [← parseDottedIdent]
                if !(← eatSym ",") then break
              pure (none, cols)
          else
            pure (none, []))
        lhs := .join jk lhs rhs on? usingCols
  pure lhs

-- ### Query & SetOp Parser

@[nospecialize, noinline] private partial def parseSelectCore (ctes : List Cte) (recursive : Bool) : P Query := do
  expectKw "SELECT"
  let hints ← collectHints
  -- Optional GoogleSQL `SELECT WITH AGGREGATION_THRESHOLD / DIFFERENTIAL_PRIVACY / ANONYMIZATION [OPTIONS(...)]`
  if (← isKw "WITH") && ((← isKw "AGGREGATION_THRESHOLD" 1) || (← isKw "DIFFERENTIAL_PRIVACY" 1) || (← isKw "ANONYMIZATION" 1)) then
    let _ ← advance; let _ ← advance
    if ← eatKw "OPTIONS" then
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
  -- Optional GoogleSQL `SELECT AS STRUCT` / `SELECT AS VALUE` / `SELECT AS TypeName`
  if ← eatKw "AS" then
    let _ ← parseDottedIdent
  -- Optional Snowflake/SQL Server `SELECT TOP n` (backtrack if followed by `,` like `SELECT TOP(5), x`)
  if (← isKw "TOP") && ((← peek 1).kind == .intLit || ((← peek 1).kind == .sym && ((← peek 1).text == "(" || (← peek 1).text == "$"))) then
    let savedTopIdx := (← get).idx
    let _ ← advance
    let _ ← parsePrimary
    if ← isSym "," then
      modify fun st => { st with idx := savedTopIdx }
  -- Optional MySQL SELECT modifiers
  repeat
    if (← eatKw "HIGH_PRIORITY") || (← eatKw "STRAIGHT_JOIN") || (← eatKw "SQL_CALC_FOUND_ROWS") ||
       (← eatKw "SQL_SMALL_RESULT") || (← eatKw "SQL_BIG_RESULT") || (← eatKw "SQL_BUFFER_RESULT") ||
       (← eatKw "SQL_NO_CACHE") || (← eatKw "DISTINCTROW") then pure ()
    else break
  let mut distinct := false
  let mut distinctOn : List Expr := []
  if ← eatKw "DISTINCT" then
    distinct := true
    if ← eatKw "ON" then
      expectSym "("
      repeat
        distinctOn := distinctOn ++ [← ParseCtx.expr]
        if !(← eatSym ",") then break
      expectSym ")"
  else
    -- Only eat `ALL` quantifier when NOT followed by `,` (so `SELECT all, city` works!)
    if (← isKw "ALL") && !(← isSym "," 1) && !(← isKw "FROM" 1) then
      let _ ← advance
  -- Optional GoogleSQL `AS STRUCT` / `AS VALUE` / `AS TypeName` after `DISTINCT`/`ALL`
  if ← eatKw "AS" then
    let _ ← parseDottedIdent
  let mut items : List (Expr × Option String) := []
  repeat
    -- Allow trailing comma before FROM/WHERE/GROUP/ORDER/LIMIT/UNION/INTERSECT/EXCEPT/)/;/EOF
    if (← isKw "FROM") || (← isKw "WHERE") || (← isKw "GROUP") || (← isKw "HAVING") ||
       (← isKw "ORDER") || (← isKw "LIMIT") || (← isKw "UNION") || (← isKw "INTERSECT") ||
       (← isKw "EXCEPT") || (← isSym ")") || (← isSym ";") || (← peek).kind == .eof then
      break
    -- Optional DuckDB colon-alias: `SELECT e: 1 + 2, f: len('asdf'), s: (SELECT 42)`
    let (e, colonAlias?) ← (do
      if ((← peek).kind == .word || (← peek).kind == .qident) && (← isSym ":" 1) &&
         ((← peek 2).pos > (← peek 1).pos + 1 || (← isSym "(" 3) || !((← peek 2).kind == .word || (← peek 2).kind == .qident)) then
        let al ← parseIdent
        expectSym ":"
        let ex ← ParseCtx.expr
        pure (ex, some al)
      else
        pure (← ParseCtx.expr, none))
    -- Optional Snowflake/BigQuery/DuckDB/ClickHouse `* EXCEPT/EXCLUDE/REPLACE/RENAME/APPLY (...)`
    repeat
      if ((← isKw "EXCEPT") && ((← isSym "(" 1) || ((← peek 1).kind == .word && !((← isKw "SELECT" 1) || (← isKw "WITH" 1) || (← isKw "ALL" 1) || (← isKw "DISTINCT" 1) || (← isKw "FROM" 1))))) ||
         ((← isKw "APPLY") && (← isSym "(" 1)) ||
         ((← isKw "EXCLUDE") && ((← isSym "(" 1) || ((← peek 1).kind == .word && !(← isKw "FROM" 1)))) ||
         (← isKw "REPLACE") || (← isKw "RENAME") then
        let _ ← advance
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        else
          let _ ← parseIdent
      else break
    let alias? ← match colonAlias? with
      | some a => pure (some a)
      | none =>
        if (← isKw "AS") && (← isSym "(" 1) then
          -- Spark `SELECT POSEXPLODE(x) AS (a, b)`
          let _ ← advance; let _ ← parseColAliasList; pure none
        else if (← isKw "OFFSET") && ((← peek 1).kind == .eof || (← isSym "," 1) || (← isSym ";" 1) || (← isKw "FROM" 1)) then
          let _ ← advance; pure (some "offset")
        else parseOptionalAlias
    -- Redshift `SELECT *, 4 AS col4 EXCLUDE (col2, col3)`
    if ← eatKw "EXCLUDE" then
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      else let _ ← parseIdent
    items := items ++ [(e, alias?)]
    if !(← eatSym ",") then break
  -- Postgres/T-SQL `SELECT * INTO [TEMPORARY|TEMP|UNLOGGED] tbl FROM ...`
  if ← eatKw "INTO" then
    let _ := (← eatKw "TEMPORARY") || (← eatKw "TEMP") || (← eatKw "UNLOGGED")
    let _ ← parseDottedIdent
  let mut froms : List Relation := []
  if ← eatKw "FROM" then
    repeat
      if (← isKw "WHERE") || (← isKw "GROUP") || (← isKw "ORDER") || (← isKw "LIMIT") ||
         (← isKw "HAVING") || (← isSym ";") || (← isSym ")") || (← peek).kind == .eof then
        break
      froms := froms ++ [← ParseCtx.relation]
      if !(← eatSym ",") then break
  -- ksqlDB `WINDOW [name] TUMBLING|HOPPING|SESSION (...)` right after FROM
  if (← isKw "WINDOW") &&
     ((← isKw "TUMBLING" 1) || (← isKw "HOPPING" 1) || (← isKw "SESSION" 1) ||
      (← isKw "TUMBLING" 2) || (← isKw "HOPPING" 2) || (← isKw "SESSION" 2)) then
    let _ ← advance
    if !((← isKw "TUMBLING") || (← isKw "HOPPING") || (← isKw "SESSION")) then
      let _ ← advance
    let winKw := (← advance).text.toUpper
    expectSym "("
    let parseKsqlDur : P IntervalLit := do
      let nTok ← advance
      let uTok ← advance
      let n := nTok.text.toNat?.getD 1
      let u := IntervalUnit.ofString? uTok.text |>.getD .second
      pure { amount := n, unit := u }
    let mut sizeIv : IntervalLit := { amount := 1, unit := .minute }
    let mut advIv : IntervalLit := { amount := 1, unit := .minute }
    if winKw == "SESSION" then
      sizeIv ← parseKsqlDur
    else
      repeat
        if ← eatKw "SIZE" then sizeIv ← parseKsqlDur
        else if ← eatKw "ADVANCE" then
          let _ ← eatKw "BY"
          advIv ← parseKsqlDur
        else if ← eatKw "RETENTION" then
          let _ ← parseKsqlDur
        else if ← eatKw "GRACE" then
          let _ ← eatKw "PERIOD"
          let _ ← parseKsqlDur
        else break
        if !(← eatSym ",") then break
    while ← eatSym "," do
      if ← eatKw "RETENTION" then let _ ← parseKsqlDur
      else if ← eatKw "GRACE" then do let _ ← eatKw "PERIOD"; let _ ← parseKsqlDur
      else break
    expectSym ")"
    let wKind : WindowTvfKind := match winKw with
      | "HOPPING" => .hop advIv sizeIv
      | "SESSION" => .session sizeIv
      | _ => .tumble sizeIv
    match froms.reverse with
    | lastRel :: rest => froms := rest.reverse ++ [.windowTvf wKind lastRel "ROWTIME" [] none]
    | [] => pure ()
  -- ClickHouse `PREWHERE` (preserve and combine with `WHERE` so nothing is dropped)
  let prewhere? ← if ← eatKw "PREWHERE" then some <$> ParseCtx.expr else pure none
  let whereRaw? ← if ← eatKw "WHERE" then some <$> ParseCtx.expr else pure none
  let where? := match prewhere?, whereRaw? with
    | some pw, some w => some (.binOp "AND" pw w)
    | some pw, none => some pw
    | none, w? => w?
  -- Snowflake/Oracle hierarchical `START WITH ... CONNECT BY [PRIOR] ...`
  if (← isKw "START") && (← isKw "WITH" 1) then
    let _ ← advance; let _ ← advance; let _ ← ParseCtx.expr
  if (← isKw "CONNECT") && (← isKw "BY" 1) then
    let _ ← advance; let _ ← advance
    let _ ← eatKw "NOCYCLE"
    let _ ← eatKw "PRIOR"
    let _ ← ParseCtx.expr
    if (← isKw "START") && (← isKw "WITH" 1) then
      let _ ← advance; let _ ← advance; let _ ← ParseCtx.expr
  let mut groupBy : List Expr := []
  if ← eatKw "GROUP" then
    expectKw "BY"
    if ((← isKw "DISTINCT") || (← isKw "ALL")) &&
       !((← peek 1).kind == .eof || (← isKw "LIMIT" 1) || (← isKw "ORDER" 1) || (← isKw "HAVING" 1) ||
         (← isKw "QUALIFY" 1) || (← isKw "WINDOW" 1) || (← isSym ";" 1) || (← isSym ")" 1) || (← isKw "UNION" 1)) then
      let _ ← advance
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
                  nested := nested ++ [← ParseCtx.expr]
                  if !(← eatSym ",") then break
              expectSym ")"
              sets := sets ++ [.fn "GROUPING SETS" false nested none [] none]
            else
              sets := sets ++ [← ParseCtx.expr]
            if !(← eatSym ",") then break
        expectSym ")"
        groupBy := groupBy ++ [.fn "GROUPING SETS" false sets none [] none]
      else
        groupBy := groupBy ++ [← ParseCtx.expr]
      if !(← eatSym ",") then
        if !((← isKw "GROUPING") && (← isKw "SETS" 1)) then break
    -- Spark `GROUP BY a, b WITH CUBE` / `WITH ROLLUP` / ClickHouse `WITH TOTALS` (NOT Redshift `WITH NO SCHEMA BINDING`!)
    if (← isKw "WITH") && ((← isKw "CUBE" 1) || (← isKw "ROLLUP" 1) || (← isKw "TOTALS" 1)) then
      let _ ← advance
      if ← eatKw "CUBE" then
        groupBy := [.fn "CUBE" false groupBy none [] none]
      else if ← eatKw "ROLLUP" then
        groupBy := [.fn "ROLLUP" false groupBy none [] none]
      else if ← eatKw "TOTALS" then
        pure ()
  let having? ← if ← eatKw "HAVING" then some <$> ParseCtx.expr else pure none
  let mut windows : List NamedWindow := []
  if ← eatKw "WINDOW" then
    repeat
      let wName ← parseIdent
      expectKw "AS"
      let spec ← parseWindowOver
      windows := windows ++ [{ name := wName, spec }]
      if !(← eatSym ",") then break
  let qualify? ← if ← eatKw "QUALIFY" then some <$> ParseCtx.expr else pure none
  if ← eatKw "WINDOW" then
    repeat
      let wName ← parseIdent
      expectKw "AS"
      let spec ← parseWindowOver
      windows := windows ++ [{ name := wName, spec }]
      if !(← eatSym ",") then break
  let mut orderBy : List OrderItem := []
  if ← eatKw "ORDER" then
    expectKw "BY"
    orderBy ← parseOrderList
    -- ClickHouse `ORDER BY col WITH FILL [FROM ...] [TO ...] [STEP ...]`
    if (← isKw "WITH") && (← isKw "FILL" 1) then
      let _ ← advance; let _ ← advance
      repeat
        if (← eatKw "FROM") || (← eatKw "TO") || (← eatKw "STEP") || (← eatKw "STALENESS") then
          let _ ← ParseCtx.expr
        else break
  -- Spark `DISTRIBUTE BY` / `CLUSTER BY` / `SORT BY`
  repeat
    if (← eatKw "SORT") || (← eatKw "DISTRIBUTE") || (← eatKw "CLUSTER") then
      expectKw "BY"
      let extra ← parseOrderList
      if orderBy.isEmpty then orderBy := extra
    else break
  let mut limit? : Option Expr := none
  if ← eatKw "LIMIT" then
    if (← peek).kind != .eof && !(← isSym ";") && !(← isSym ")") then
      limit? := some (← ParseCtx.expr)
      let _ := (← eatKw "PERCENT") || (← eatSym "%")
      -- ClickHouse/MySQL `LIMIT offset, count`
      if ← eatSym "," then
        limit? := some (← ParseCtx.expr)
    -- ClickHouse `LIMIT n [OFFSET m] BY a, b`
    if ← eatKw "BY" then
      repeat
        let _ ← ParseCtx.expr
        if !(← eatSym ",") then break
  let mut offset? : Option Expr := none
  if ← eatKw "OFFSET" then
    let e ← ParseCtx.expr
    let _ := (← eatKw "ROWS") || (← eatKw "ROW")
    offset? := some e
    -- ClickHouse `LIMIT 2 OFFSET 1 BY a, b`
    if ← eatKw "BY" then
      repeat
        let _ ← ParseCtx.expr
        if !(← eatSym ",") then break
  if ← eatKw "FETCH" then
    let _ := (← eatKw "FIRST") || (← eatKw "NEXT")
    let n ← ParseCtx.expr
    let _ := (← eatKw "ROWS") || (← eatKw "ROW")
    let _ ← eatKw "ONLY"
    if (← isKw "WITH") && (← isKw "TIES" 1) then
      let _ ← advance; let _ ← advance
    limit? := some n
  if offset?.isNone && (← eatKw "OFFSET") then
    let e ← ParseCtx.expr
    let _ := (← eatKw "ROWS") || (← eatKw "ROW")
    offset? := some e
  if (← isKw "USING") && (← isKw "SAMPLE" 1) then
    let _ ← advance; let _ ← advance
    let _ := (← eatKw "RESERVOIR") || (← eatKw "BERNOULLI") || (← eatKw "SYSTEM")
    if ← eatSym "(" then
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else
      let _ ← ParseCtx.expr
      let _ := (← eatSym "%") || (← eatKw "PERCENT") || (← eatKw "ROWS") || (← eatKw "ROW")
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
  if ← eatKw "SETTINGS" then
    repeat
      let _ ← parseIdent
      if ← eatSym "=" then let _ ← ParseCtx.expr
      if !(← eatSym ",") then break
  if ← eatKw "FORMAT" then
    let _ ← parseIdent
  -- ksqlDB `PARTITION BY expr1, expr2, ...` and `EMIT CHANGES|FINAL`
  if (← isKw "PARTITION") && (← isKw "BY" 1) then
    let _ ← advance; let _ ← advance
    repeat
      let _ ← ParseCtx.expr
      if !(← eatSym ",") then break
  if ← eatKw "EMIT" then
    let _ := (← eatKw "CHANGES") || (← eatKw "FINAL")
  -- MySQL / Postgres `LOCK IN SHARE MODE` / `FOR UPDATE|SHARE`
  if (← isKw "LOCK") && (← isKw "IN" 1) then
    let _ ← advance; let _ ← advance; let _ ← eatKw "SHARE"; let _ ← eatKw "MODE"
  if (← isKw "FOR") && ((← isKw "UPDATE" 1) || (← isKw "SHARE" 1) || (← isKw "NO" 1) || (← isKw "KEY" 1)) then
    while !(← isSym ";") && !(← isSym ")") && (← peek).kind != .eof do let _ ← advance
  pure (.select ctes recursive hints distinct distinctOn items froms
                where? groupBy having? qualify? windows orderBy limit? offset?)

@[nospecialize, noinline] private partial def parseQueryImpl : P Query := do
  let mut ctes : List Cte := []
  let mut recursive := false
  if ← eatKw "WITH" then
    -- Trino `WITH FUNCTION f(...) RETURNS ...` (NOT `WITH function AS (...)` or `WITH function(x) AS (...)`!)
    if (← isKw "FUNCTION") && !(← isKw "AS" 1) && !(← isSym "(" 1) then
      while ← eatKw "FUNCTION" do
        let _ ← parseDottedIdent
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        while !(← isKw "RETURN") && !(← isKw "BEGIN") && (← peek).kind != .eof do
          let _ ← advance
        if ← eatKw "BEGIN" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .word && ["BEGIN", "CASE", "IF", "LOOP", "WHILE", "REPEAT"].contains tk.text.toUpper then
              depth := depth + 1
            else if tk.kind == .word && tk.text.toUpper == "END" then
              depth := depth - 1
              let _ := (← eatKw "IF") || (← eatKw "LOOP") || (← eatKw "WHILE") || (← eatKw "REPEAT") || (← eatKw "CASE")
        else if ← eatKw "RETURN" then
          let _ ← ParseCtx.expr
        let _ ← eatSym ";"
        let _ ← eatSym ","
      let _ ← eatKw "WITH"
    if !((← isKw "SELECT") || (← isKw "VALUES") || (← isKw "FROM") || (← isKw "TABLE") || (← isSym "(")) then
      recursive ← eatKw "RECURSIVE"
      repeat
        -- Handle ClickHouse `WITH expr AS alias`, GoogleSQL `WITH group_rows() AS GROUP ROWS`,
        -- and standard `WITH name [(cols)] AS [MATERIALIZED] (query | PIVOT ...)`
      let savedCteSt ← get
      let isStdCte : Bool :=
        match (show P Bool from do
          let tk ← peek
          if tk.kind == .word || tk.kind == .qident || tk.kind == .str then
            let _ ← advance
            -- Only parse col alias list when `(` is NOT `(SELECT/WITH/VALUES/FROM/PIVOT/UNPIVOT ...)`
            if (← isSym "(") && !((← isKw "SELECT" 1) || (← isKw "WITH" 1) || (← isKw "VALUES" 1) || (← isKw "FROM" 1) || (← isKw "PIVOT" 1) || (← isKw "UNPIVOT" 1)) then
              let _ ← parseColAliasList
            -- DuckDB `WITH RECURSIVE tbl(a, b) USING KEY (a) AS (...)`
            if (← isKw "USING") && (← isKw "KEY" 1) then
              let _ ← advance; let _ ← advance; let _ ← parseColAliasList
            let hasAs ← eatKw "AS"
            let _ ← eatKw "NOT"
            let _ ← eatKw "MATERIALIZED"
            let hasParen ← isSym "("
            pure (hasParen && (hasAs || (← isKw "SELECT" 1) || (← isKw "WITH" 1) || (← isKw "VALUES" 1)))
          else pure false).run savedCteSt with
        | .ok (b, _) => b
        | .error _ => false
      set savedCteSt
      if isStdCte then
        let name ← if (← peek).kind == .str then do let s ← advance; pure s.text else parseIdent
        let colNames ← if (← isSym "(") && !((← isKw "SELECT" 1) || (← isKw "WITH" 1) || (← isKw "VALUES" 1) || (← isKw "FROM" 1) || (← isKw "PIVOT" 1) || (← isKw "UNPIVOT" 1)) then
            parseColAliasList
          else pure []
        if (← isKw "USING") && (← isKw "KEY" 1) then
          let _ ← advance; let _ ← advance; let _ ← parseColAliasList
        let _ ← eatKw "AS"
        let _ ← eatKw "NOT"
        let _ ← eatKw "MATERIALIZED"
        expectSym "("
        let q ← if (← isKw "PIVOT") || (← isKw "UNPIVOT") then do
            let mut depth : Nat := 1
            while depth > 0 && (← peek).kind != .eof do
              let tk ← advance
              if tk.kind == .sym && tk.text == "(" then depth := depth + 1
              else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
            pure (.values [])
          else do
            let q' ← ParseCtx.query
            expectSym ")"
            pure q'
        -- GoogleSQL `WITH DEPTH AS depth` / Postgres `SEARCH ...` / `CYCLE ...`
        if (← isKw "WITH") && (← isKw "DEPTH" 1) then
          let _ ← advance; let _ ← advance
          if ← eatKw "AS" then let _ ← parseIdent
          if ← eatKw "BETWEEN" then do let _ ← ParseCtx.additive; expectKw "AND"; let _ ← ParseCtx.additive
        if (← isKw "SEARCH") || (← isKw "CYCLE") then
          while !(← isSym ",") && !(← isKw "SELECT") && !(← isKw "INSERT") && !(← isKw "UPDATE") && !(← isKw "DELETE") && (← peek).kind != .eof do
            let _ ← advance
        ctes := ctes ++ [{ name, colNames, query := q }]
      else
        -- Expression CTE (`WITH arrayJoin(...) AS arr`) or `WITH group_rows() AS GROUP ROWS`
        let _ ← ParseCtx.expr
        let _ ← eatKw "AS"
        if (← isKw "GROUP") && (← isKw "ROWS" 1) then
          let _ ← advance; let _ ← advance
        else
          let _ ← parseIdent
      if !(← eatSym ",") then break
  let lhs0 ← (do
    if ← eatKw "VALUES" then
      let mut rows : List (List Expr) := []
      repeat
        if ← eatSym "(" then
          let mut row : List Expr := []
          if !(← isSym ")") then
            repeat
              row := row ++ [← ParseCtx.expr]
              let _ ← if ← eatKw "AS" then do let _ ← parseIdent; pure true else pure false
              if !(← eatSym ",") then break
          expectSym ")"
          rows := rows ++ [row]
        else
          rows := rows ++ [[← ParseCtx.expr]]
        if !(← eatSym ",") then break
      if ← eatKw "AS" then
        let _ ← if ← isSym "(" then pure none else some <$> parseIdent
        let _ ← parseColAliasList
      else
        let _ ← parseOptionalAlias
      let _ ← parseColAliasList
        let _ ← parseColAliasList
      pure (.values rows)
    else if ← eatKw "FROM" then
      -- Spark / Hive `FROM rel SELECT ...` or `FROM rel MAP/REDUCE ...` syntax
      -- Postgres/T-SQL `SELECT * INTO [TEMPORARY|TEMP|UNLOGGED] tbl FROM ...`
  if ← eatKw "INTO" then
    let _ := (← eatKw "TEMPORARY") || (← eatKw "TEMP") || (← eatKw "UNLOGGED")
    let _ ← parseDottedIdent
  let mut froms : List Relation := []
      repeat
        froms := froms ++ [← ParseCtx.relation]
        if !(← eatSym ",") then break
      if (← isKw "MAP") || (← isKw "REDUCE") then
        let mut depth : Nat := 0
        while (← peek).kind != .eof do
          if depth == 0 && ((← isSym ";") || (← isSym ")")) then break
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
        pure (.select ctes recursive [] false [] [(.star none, none)] froms none [] none none [] [] none none)
      else if ← isKw "INSERT" then
        -- Spark/Hive multi-insert `FROM src INSERT OVERWRITE/INTO ... SELECT ... INSERT INTO ...`
        while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
        pure (.select ctes recursive [] false [] [(.star none, none)] froms none [] none none [] [] none none)
      else if ← isKw "SELECT" then
        let q ← parseSelectCore ctes recursive
        match q with
        | .select c r h d do_ its _ w gb hv ql ws ob lm of_ =>
          pure (.select c r h d do_ its froms w gb hv ql ws ob lm of_)
        | other => pure other
      else
        -- DuckDB / BigQuery standalone `FROM tbl [WHERE ...] [GROUP BY ...] [HAVING ...] [ORDER BY ...] [LIMIT ...]` or `FROM tbl |> ...`
        let where? ← if ← eatKw "WHERE" then some <$> ParseCtx.expr else pure none
        let mut gb : List Expr := []
        if ← eatKw "GROUP" then
          expectKw "BY"
          repeat
            gb := gb ++ [← ParseCtx.expr]
            if !(← eatSym ",") then break
        let hv? ← if ← eatKw "HAVING" then some <$> ParseCtx.expr else pure none
        let mut ob : List OrderItem := []
        if ← eatKw "ORDER" then do expectKw "BY"; ob ← parseOrderList
        let lim? ← if ← eatKw "LIMIT" then some <$> ParseCtx.expr else pure none
        while (← isSym "|") && (← isSym ">" 1) do
          let _ ← advance; let _ ← advance
          let mut depth : Nat := 0
          while (← peek).kind != .eof do
            if depth == 0 && (((← isSym "|") && (← isSym ">" 1)) || (← isSym ";") || (← isSym ")")) then break
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
        pure (.select ctes recursive [] false [] [(.star none, none)] froms where? gb hv? none [] ob lim? none)
    else if (← isKw "PIVOT") || (← isKw "UNPIVOT") then
      -- DuckDB `WITH ... PIVOT ...` / `UNPIVOT ...`
      let mut depth : Nat := 0
      while (← peek).kind != .eof do
        if depth == 0 && ((← isSym ";") || (← isSym ")")) then break
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
      pure (.values [])
    else if ← eatKw "TABLE" then
      let tbl ← parseDottedIdent
      pure (.select ctes recursive [] false [] [(.star none, none)] [.table tbl none []] none [] none none [] [] none none)
    else if ← eatSym "(" then
      let inner ← ParseCtx.query
      expectSym ")"
      if !(← isKw "COMMENT") then
        let _ ← parseOptionalAlias
      pure inner
    else
      parseSelectCore ctes recursive)
  let mut lhs := lhs0
  repeat
    let savedSetIdx := (← get).idx
    let setOp? : Option SetOp ← (do
      -- Optional GoogleSQL outer set-op modifier: `LEFT|RIGHT|FULL|INNER [OUTER] UNION/INTERSECT/EXCEPT`
      if (← isKw "LEFT") || (← isKw "RIGHT") || (← isKw "FULL") || (← isKw "INNER") then
        let _ ← advance
        let _ ← eatKw "OUTER"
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
    | none =>
      modify fun st => { st with idx := savedSetIdx }
      break
    | some op =>
      -- Optional GoogleSQL `CORRESPONDING [BY (col1, col2)]` / BigQuery & DuckDB `BY NAME`
      let _ ← eatKw "STRICT"
      if ← eatKw "CORRESPONDING" then
        if ← eatKw "BY" then
          expectSym "("
          repeat
            let _ ← parseIdent
            if !(← eatSym ",") then break
          expectSym ")"
      else if (← isKw "BY") && (← isKw "NAME" 1) then
        let _ ← advance; let _ ← advance
      let rhs ← (do
        if ← eatSym "(" then
          let inner ← ParseCtx.query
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
                  row := row ++ [← ParseCtx.expr]
                  if !(← eatSym ",") then break
              expectSym ")"
              rows := rows ++ [row]
            else
              rows := rows ++ [[← ParseCtx.expr]]
            if !(← eatSym ",") then break
          pure (.values rows)
        else if ← eatKw "FROM" then
          -- DuckDB `FROM t1 UNION FROM t2`
          let mut fs : List Relation := []
          repeat
            fs := fs ++ [← ParseCtx.relation]
            if !(← eatSym ",") then break
          pure (.select [] false [] false [] [(.star none, none)] fs none [] none none [] [] none none)
        else
          parseSelectCore [] false)
      lhs := .setOp op lhs rhs [] none none
  -- Trailing ORDER BY / LIMIT / OFFSET / GoogleSQL pipe `|>` / ClickHouse `SETTINGS`
  let orderBy ← if ← eatKw "ORDER" then do expectKw "BY"; parseOrderList else pure []
  let limit? ← if ← eatKw "LIMIT" then some <$> ParseCtx.expr else pure none
  let offset? ← if ← eatKw "OFFSET" then do
      let e ← ParseCtx.expr
      let _ := (← eatKw "ROWS") || (← eatKw "ROW")
      pure (some e)
    else pure none
  if ← eatKw "FETCH" then
    let _ := (← eatKw "FIRST") || (← eatKw "NEXT")
    let _ ← ParseCtx.expr
    let _ := (← eatKw "ROWS") || (← eatKw "ROW")
    let _ ← eatKw "ONLY"
    if (← isKw "WITH") && (← isKw "TIES" 1) then do let _ ← advance; let _ ← advance
  while (← isSym "|") && (← isSym ">" 1) do
    let _ ← advance; let _ ← advance
    let mut depth : Nat := 0
    while (← peek).kind != .eof do
      if depth == 0 && (((← isSym "|") && (← isSym ">" 1)) || (← isSym ";") || (← isSym ")")) then break
      let tk ← advance
      if tk.kind == .sym && tk.text == "(" then depth := depth + 1
      else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
  if ← eatKw "SETTINGS" then
    repeat
      let _ ← parseIdent; expectSym "="; let _ ← ParseCtx.expr
      if !(← eatSym ",") then break
  if ← eatKw "FORMAT" then
    let _ ← parseIdent
  match lhs with
  | .setOp op l r [] none none =>
    if !orderBy.isEmpty || limit?.isSome || offset?.isSome then
      pure (.setOp op l r orderBy limit? offset?)
    else pure lhs
  | _ => pure lhs

end WithParse

mutual
private partial def parseExpr : P Expr :=
  letI : ParseCtx := ⟨parseExpr, parseQuery, parseRelation, parseAdditive⟩
  parseExprImpl
private partial def parseQuery : P Query :=
  letI : ParseCtx := ⟨parseExpr, parseQuery, parseRelation, parseAdditive⟩
  parseQueryImpl
private partial def parseRelation : P Relation :=
  letI : ParseCtx := ⟨parseExpr, parseQuery, parseRelation, parseAdditive⟩
  parseRelationImpl
private partial def parseAdditive : P Expr :=
  letI : ParseCtx := ⟨parseExpr, parseQuery, parseRelation, parseAdditive⟩
  parseAdditiveImpl
end

/-! ## DDL & Multi-Statement Script Parser -/

private def parseKeyValOptions : P (List (String × String)) := do
  expectSym "("
  let mut opts : List (String × String) := []
  if !(← isSym ")") then
    repeat
      let k ← if (← peek).kind == .str then do let t ← advance; pure t.text else parseDottedIdent
      let _ ← eatSym "="
      let vExpr ← parseExpr
      let v := match vExpr with | .lit (.string s) => s | .col _ s => s | _ => ""
      opts := opts ++ [(k, v)]
      if !(← eatSym ",") then break
  expectSym ")"
  pure opts

private def parseCreateTable (temporary orReplace : Bool) : P Stmt := do
  let ifNotExists ← if ← eatKw "IF" then do expectKw "NOT"; expectKw "EXISTS"; pure true else pure false
  let name ← parseDottedIdent
  -- ClickHouse `UUID '...'` and `ON CLUSTER <name>` before column list
  if ← eatKw "UUID" then let _ ← advance
  if (← isKw "ON") && (← isKw "CLUSTER" 1) then
    let _ ← advance; let _ ← advance; let _ ← advance
  -- Teradata table options before `(`: `CREATE TABLE a, NO FALLBACK, BLOCKCOMPRESSION=AUTOTEMP(c1 INT) (a INT)`
  while ← eatSym "," do
    let mut depth : Nat := 0
    while (← peek).kind != .eof do
      if depth == 0 && ((← isSym ",") || (← isSym "(") || (← isSym ";") || (← isKw "AS")) then break
      let tk ← advance
      if tk.kind == .sym && tk.text == "(" then depth := depth + 1
      else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
      -- Handle `AUTOTEMP(c1 INT)` immediately after `=`
      if depth == 0 && (← isSym "(") && (tk.kind == .word && tk.text.toUpper == "AUTOTEMP") then
        let _ ← advance; depth := 1
  -- Postgres `CREATE TABLE child PARTITION OF parent DEFAULT | FOR VALUES ...`
  if (← isKw "PARTITION") && (← isKw "OF" 1) then
    while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
    return .createTable { temporary, orReplace, ifNotExists, name, columns := [] }
  let mut columns : List ColumnDef := []
  let mut watermark? : Option WatermarkDef := none
  let mut primaryKey : List String := []
  let mut pkNotEnforced := false
  let mut uniqueKeys : List (List String) := []
  let mut foreignKeys : List ForeignKeyDef := []
  let mut checkExprs : List Expr := []
  if (← isSym "(") && ((← isKw "SELECT" 1) || (← isKw "WITH" 1)) then
    -- Databricks `CREATE TABLE x (SELECT 1)`
    let _ ← advance
    let q ← parseQuery
    expectSym ")"
    return .createTable { temporary, orReplace, ifNotExists, name, columns := [], asQuery? := some q }
  if ← eatSym "(" then
    if !(← isSym ")") then
      repeat
        let st ← get
        if st.isKw "WATERMARK" && (st.isKw "FOR" 1 || st.isKw "DELAY" 2) then
          let _ ← advance
          if ← eatKw "FOR" then
            let col ← parseIdent
            let expr ← if ← eatKw "AS" then parseExpr else pure (.col none col)
            watermark? := some { column := col, expr }
          else
            -- Spark 3.5+ Structured Streaming SQL: `WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
            let col ← parseIdent
            expectKw "DELAY"
            expectKw "OF"
            let delay ← parseExpr
            watermark? := some { column := col, expr := .binOp "-" (.col none col) delay }
        else if st.isKw "PRIMARY" then
          let _ ← advance
          expectKw "KEY"
          if !(← isSym "(") && !(← isKw "USING") then let _ ← parseIdent
          if ← eatKw "USING" then let _ ← advance
          expectSym "("
          repeat
            primaryKey := primaryKey ++ [← parseIdent]
            if ← eatSym "(" then do let _ ← advance; expectSym ")"
            let _ ← eatAnyKw ["TIMESERIES", "ASC", "DESC"]
            if !(← eatSym ",") then break
          expectSym ")"
          repeat
            let st' ← get
            if st'.isKw "USING" then let _ ← advance; let _ ← advance
            else if st'.isKw "INCLUDE" then
              let _ ← advance
              if ← eatSym "(" then skipBalancedParens
            else if st'.isKw "COMMENT" then let _ ← advance; let _ ← advance
            else if st'.isAnyKw ["VISIBLE", "INVISIBLE"] then let _ ← advance
            else if st'.isKw "KEY_BLOCK_SIZE" then do let _ ← advance; let _ ← eatSym "="; let _ ← advance
            else if st'.isKw "NOT" && st'.isKw "ENFORCED" 1 then do
              let _ ← advance; let _ ← advance; pkNotEnforced := true
            else break
        else if st.isKw "UNIQUE" then
          let _ ← advance
          let _ ← eatAnyKw ["KEY", "INDEX"]
          if ← eatKw "NULLS" then do let _ ← eatKw "NOT"; let _ ← eatKw "DISTINCT"
          if !(← isSym "(") && !(← isKw "USING") then let _ ← parseIdent
          if ← eatKw "USING" then let _ ← advance
          expectSym "("
          let mut ucols : List String := []
          repeat
            ucols := ucols ++ [← parseIdent]
            if ← eatSym "(" then do let _ ← advance; expectSym ")"
            let _ ← eatAnyKw ["ASC", "DESC"]
            if !(← eatSym ",") then break
          expectSym ")"
          repeat
            let st' ← get
            if st'.isKw "USING" then let _ ← advance; let _ ← advance
            else if st'.isKw "COMMENT" then let _ ← advance; let _ ← advance
            else if st'.isAnyKw ["VISIBLE", "INVISIBLE"] then let _ ← advance
            else if st'.isKw "KEY_BLOCK_SIZE" then do let _ ← advance; let _ ← eatSym "="; let _ ← advance
            else if st'.isKw "NOT" && st'.isKw "ENFORCED" 1 then do let _ ← advance; let _ ← advance
            else break
          uniqueKeys := uniqueKeys ++ [ucols]
        else if st.isKw "FOREIGN" then
          let _ ← advance
          expectKw "KEY"
          if !(← isSym "(") then let _ ← parseIdent
          expectSym "("
          let mut fcols : List String := []
          repeat
            fcols := fcols ++ [← parseIdent]
            if !(← eatSym ",") then break
          expectSym ")"
          if ← eatKw "REFERENCES" then
            let refTable ← parseDottedIdent
            let mut rcols : List String := []
            if ← eatSym "(" then
              repeat
                rcols := rcols ++ [← parseIdent]
                if !(← eatSym ",") then break
              expectSym ")"
            if ← eatKw "MATCH" then let _ ← advance
            let mut fkNe := false
            if ← eatKw "NOT" then
              let _ ← eatKw "ENFORCED"
              fkNe := true
            -- Skip optional ON DELETE / ON UPDATE actions
            while ← eatKw "ON" do
              let _ ← advance
              let _ ← advance
              let _ ← eatAnyKw ["NULL", "ACTION", "DEFAULT"]
            foreignKeys := foreignKeys ++ [{ cols := fcols, refTable, refCols := rcols, notEnforced := fkNe }]
          else
            while ← eatKw "ON" do
              let _ ← advance; let _ ← advance
              let _ ← eatAnyKw ["NULL", "ACTION", "DEFAULT"]
        else if st.isKw "CHECK" && st.isSym "(" 1 then
          let _ ← advance
          expectSym "("
          let ce ← parseExpr
          expectSym ")"
          checkExprs := checkExprs ++ [ce]
        else if st.isKw "CONSTRAINT" then
          let _ ← advance
          if !(← isAnyKw ["PRIMARY", "UNIQUE", "FOREIGN", "CHECK", "ASSUME", "EXCLUDE"]) then
            let _ ← parseIdent
          let st' ← get
          if st'.isKw "PRIMARY" then
            let _ ← advance
            expectKw "KEY"
            expectSym "("
            repeat
              primaryKey := primaryKey ++ [← parseIdent]
              let _ ← eatAnyKw ["TIMESERIES", "ASC", "DESC"]
              if !(← eatSym ",") then break
            expectSym ")"
            if ← eatKw "NOT" then
              expectKw "ENFORCED"
              pkNotEnforced := true
          else if st'.isKw "UNIQUE" then
            let _ ← advance
            expectSym "("
            let mut ucols : List String := []
            repeat
              ucols := ucols ++ [← parseIdent]
              if !(← eatSym ",") then break
            expectSym ")"
            if ← eatKw "NOT" then let _ ← eatKw "ENFORCED"
            uniqueKeys := uniqueKeys ++ [ucols]
          else if st'.isKw "FOREIGN" then
            let _ ← advance
            expectKw "KEY"
            expectSym "("
            let mut fcols : List String := []
            repeat
              fcols := fcols ++ [← parseIdent]
              if !(← eatSym ",") then break
            expectSym ")"
            if ← eatKw "REFERENCES" then
              let refTable ← parseDottedIdent
              let mut rcols : List String := []
              if ← eatSym "(" then
                repeat
                  rcols := rcols ++ [← parseIdent]
                  if !(← eatSym ",") then break
                expectSym ")"
              if ← eatKw "MATCH" then let _ ← advance
              let mut fkNe := false
              if ← eatKw "NOT" then
                let _ ← eatKw "ENFORCED"
                fkNe := true
              while ← eatKw "ON" do
                let _ ← advance
                let _ ← advance
                let _ ← eatAnyKw ["NULL", "ACTION", "DEFAULT"]
              foreignKeys := foreignKeys ++ [{ cols := fcols, refTable, refCols := rcols, notEnforced := fkNe }]
          else if st'.isAnyKw ["CHECK", "ASSUME"] then
            let _ ← advance
            let ce ← if ← eatSym "(" then do
                let e ← if ← isAnyKw ["SELECT", "WITH"] then .subquery <$> parseQuery else parseExpr
                expectSym ")"
                pure e
              else parseExpr
            checkExprs := checkExprs ++ [ce]
          else if st'.isKw "EXCLUDE" then
            let _ ← advance
            let mut depth : Nat := 0
            while (← peek).kind != .eof do
              let st2 ← get
              if depth == 0 && st2.isAnySym [",", ")"] then break
              let tk ← advance
              if tk.kind == .sym && tk.text == "(" then depth := depth + 1
              else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
          else
            fail "expected PRIMARY KEY, UNIQUE, FOREIGN KEY, or CHECK after CONSTRAINT"
        else if st.isAnyKw ["INDEX", "PROJECTION", "EXCLUDE", "LIKE", "KEY"] then
          let _ ← advance
          -- ClickHouse `INDEX ...`, Postgres `EXCLUDE USING gist(...)` / `LIKE B INCLUDING ...`, MySQL `KEY idx (...)`
          let mut depth : Nat := 0
          while (← peek).kind != .eof do
            let st2 ← get
            if depth == 0 && st2.isAnySym [",", ")"] then break
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
        else
          let colName ← parseIdent
          if ← eatKw "AS" then
            let expr ← parseExpr
            let _ ← eatAnyKw ["STORED", "VIRTUAL"]
            let st2 ← get
            if st2.isKw "NOT" && st2.isKw "NULL" 1 then do let _ ← advance; let _ ← advance
            else let _ ← eatKw "NULL"
            columns := columns ++ [.computed colName expr]
          else if ← isAnySym [",", ")"] then
            -- Snowflake `CREATE DYNAMIC TABLE product (a, b, c) AS SELECT ...`
            columns := columns ++ [.physical colName (.raw "ANY") false]
          else
            let isChNullable := (← peek).text.toUpper == "NULLABLE"
            let ty ← parseSqlType
            let mut notNull := false
            let mut isMeta := false
            if ← eatKw "METADATA" then
              let fromKey? ← if ← eatKw "FROM" then
                let s ← advance; pure (some s.text)
              else pure none
              let isVirtual ← eatKw "VIRTUAL"
              if ← eatKw "PRIMARY" then
                expectKw "KEY"
                primaryKey := primaryKey ++ [colName]
              columns := columns ++ [.metadata colName ty fromKey? isVirtual]
              isMeta := true
            if !isMeta then
              repeat
                let st2 ← get
                let tk0 := st2.peek 0
                if st2.isKw "NOT" && st2.isKw "NULL" 1 then
                  let _ ← advance; let _ ← advance
                  notNull := true
                else if st2.isKw "NULL" then
                  let _ ← advance
                  notNull := false
                else if st2.isKw "LATENESS" then
                  let _ ← advance
                  let _ ← parseExpr
                else if st2.isKw "PRIMARY" then
                  let _ ← advance
                  expectKw "KEY"
                  let _ ← eatAnyKw ["ASC", "DESC"]
                  primaryKey := primaryKey ++ [colName]
                  notNull := true
                  if ← eatKw "NOT" then
                    expectKw "ENFORCED"
                    pkNotEnforced := true
                else if st2.isKw "CONSTRAINT" then
                  let _ ← advance
                  -- Inline column constraint name (optional in MySQL `a INT CONSTRAINT CHECK (a > 0)`)
                  if !(← isAnyKw ["PRIMARY", "UNIQUE", "CHECK", "NOT", "NULL", "REFERENCES"]) then
                    let _ ← parseIdent
                else if st2.isAnyKw ["INVISIBLE", "VISIBLE", "HEADERS"] then
                  let _ ← advance
                else if st2.isKw "UNIQUE" then
                  let _ ← advance
                  uniqueKeys := uniqueKeys ++ [[colName]]
                  if ← eatKw "NULLS" then
                    let _ ← eatKw "NOT"; let _ ← eatKw "DISTINCT"
                  if ← eatKw "NOT" then let _ ← eatKw "ENFORCED"
                else if st2.isKw "KEY" then
                  let _ ← advance
                  primaryKey := primaryKey ++ [colName]
                else if st2.isKw "HEADER" then
                  let _ ← advance
                  if ← eatSym "(" then
                    let _ ← advance; expectSym ")"
                else if st2.isKw "REFERENCES" || (st2.isKw "FOREIGN" && st2.isKw "KEY" 1) then
                  if ← eatKw "FOREIGN" then do expectKw "KEY"; expectKw "REFERENCES"
                  else let _ ← advance
                  let refTable ← parseDottedIdent
                  let mut rcols : List String := []
                  if ← eatSym "(" then
                    repeat
                      rcols := rcols ++ [← parseIdent]
                      if !(← eatSym ",") then break
                    expectSym ")"
                  let mut fkNe := false
                  if ← eatKw "NOT" then
                    let _ ← eatKw "ENFORCED"
                    fkNe := true
                  while ← eatKw "ON" do
                    let _ ← advance
                    let _ ← advance
                    let _ ← eatAnyKw ["NULL", "ACTION", "DEFAULT"]
                  foreignKeys := foreignKeys ++ [{ cols := [colName], refTable, refCols := rcols, notEnforced := fkNe }]
                else if st2.isKw "CHECK" then
                  let _ ← advance
                  expectSym "("
                  let ce ← parseExpr
                  expectSym ")"
                  checkExprs := checkExprs ++ [ce]
                else if st2.isKw "DEFAULT" then
                  let _ ← advance
                  let _ ← parseExpr
                else if st2.isKw "ON" && st2.isKw "UPDATE" 1 then
                  let _ ← advance; let _ ← advance; let _ ← parseExpr
                else if st2.isKw "COLLATE" then
                  let _ ← advance
                  let _ ← parseDottedIdent
                else if st2.isKw "OPTIONS" then
                  let _ ← advance
                  expectSym "("
                  skipBalancedParens
                else if st2.isAnyKw ["AUTOINCREMENT", "AUTO_INCREMENT", "IDENTITY"] then
                  let _ ← advance
                  if ← eatSym "(" then skipBalancedParens
                  repeat
                    let st3 ← get
                    if st3.isKw "START" then
                      let _ ← advance; let _ ← eatKw "WITH"; let _ ← parseExpr
                    else if st3.isKw "INCREMENT" then
                      let _ ← advance; let _ ← eatKw "BY"; let _ ← parseExpr
                    else if st3.isAnyKw ["ORDER", "NOORDER"] then let _ ← advance
                    else break
                else if st2.isKw "GENERATED" then
                  let _ ← advance
                  if ← eatKw "ALWAYS" then pure ()
                  else if ← eatKw "BY" then let _ ← eatKw "DEFAULT"
                  let _ ← eatKw "AS"
                  if ← eatKw "IDENTITY" then
                    if ← eatSym "(" then skipBalancedParens
                  else
                    let _ ← parseExpr
                    let _ ← eatAnyKw ["STORED", "VIRTUAL"]
                else if st2.isKw "AS" then
                  let _ ← advance
                  -- Snowflake/SQLite generated column `col1 date as (expr) [STORED|VIRTUAL]`
                  let _ ← parseExpr
                  let _ ← eatAnyKw ["STORED", "VIRTUAL"]
                else if st2.isAnyKw ["FORMAT", "TITLE", "ENCODE", "COMMENT"] then
                  let _ ← advance; let _ ← advance
                else if st2.isKw "COMPRESS" then
                  let _ ← advance
                  if ← eatSym "(" then skipBalancedParens
                  else if (← peek).kind == .str || (← peek).kind == .intLit then
                    let _ ← advance
                else if st2.isAnyKw ["CASESPECIFIC", "NOT"] then
                  let _ ← advance
                  let _ ← eatKw "CASESPECIFIC"
                else if st2.isKw "CHARACTER" && st2.isKw "SET" 1 then
                  let _ ← advance; let _ ← advance; let _ ← advance
                else if st2.isKw "CODEC" then
                  let _ ← advance
                  if ← eatSym "(" then skipBalancedParens
                else if st2.isAnyKw ["ALIAS", "MATERIALIZED", "EPHEMERAL", "TTL"] then
                  let _ ← advance
                  let st3 ← get
                  if !st3.isAnySym [",", ")"] && !st3.isAnyKw ["CODEC", "COMMENT", "TTL"] then
                    let _ ← parseExpr
                else if tk0.kind == .word &&
                        ["HLL_UNION", "BITMAP_UNION", "SUM", "MAX", "MIN", "REPLACE", "REPLACE_IF_NOT_NULL", "GENERIC"].contains tk0.text.toUpper then
                  let _ ← advance
                else
                  break
              let _ := isChNullable
              columns := columns ++ [.physical colName ty notNull]
        if !(← eatSym ",") then break
        if ← isSym ")" then break
    expectSym ")"
  let mut usingFormat? : Option String := none
  let mut partitionBy : List String := []
  let mut clusterBy : List String := []
  let mut engine? : Option String := none
  let mut withOptions : List (String × String) := []
  let mut tblProperties : List (String × String) := []
  let mut asQuery? : Option Query := none
  repeat
    let st ← get
    let tk0 := st.peek 0
    if st.isKw "USING" then
      let _ ← advance
      usingFormat? := some (← parseDottedIdent)
    else if st.isKw "ENGINE" then
      let _ ← advance
      let _ ← eatSym "="
      let eng ← parseIdent
      if ← eatSym "(" then skipBalancedParens
      engine? := some eng
    else if st.isKw "ORDER" then
      let _ ← advance
      expectKw "BY"
      if ← eatSym "(" then
        if !(← isSym ")") then
          repeat
            let e ← parseExpr
            if let .col _ c := e then clusterBy := clusterBy ++ [c]
            if !(← eatSym ",") then break
        expectSym ")"
      else
        let e ← parseExpr
        if let .col _ c := e then clusterBy := clusterBy ++ [c]
    else if st.isKw "PRIMARY" && st.isKw "KEY" 1 then
      let _ ← advance; let _ ← advance
      if ← eatSym "(" then
        repeat
          let e ← parseExpr
          if let .col _ c := e then primaryKey := primaryKey ++ [c]
          if !(← eatSym ",") then break
        expectSym ")"
      else
        let e ← parseExpr
        if let .col _ c := e then primaryKey := primaryKey ++ [c]
    else if st.isKw "CLUSTER" then
      let _ ← advance
      expectKw "BY"
      if ← eatSym "(" then
        repeat
          let e ← parseExpr
          if let .col _ c := e then clusterBy := clusterBy ++ [c]
          if !(← eatSym ",") then break
        expectSym ")"
      else
        repeat
          let e ← parseExpr
          if let .col _ c := e then clusterBy := clusterBy ++ [c]
          if !(← eatSym ",") then break
    else if st.isKw "PARTITION" then
      let _ ← advance
      expectKw "BY"
      if ← eatSym "(" then
        repeat
          let e ← parseExpr
          match e with
          | .col _ c => partitionBy := partitionBy ++ [c]
          | .fn _ _ [.col _ c] _ _ _ => partitionBy := partitionBy ++ [c]
          | _ => pure ()
          if !(← eatSym ",") then break
        expectSym ")"
      else if ← eatAnyKw ["RANGE", "LIST", "HASH"] then
        expectSym "("
        repeat
          let e ← parseExpr
          if let .col _ c := e then partitionBy := partitionBy ++ [c]
          if !(← eatSym ",") then break
        expectSym ")"
      else
        -- BigQuery/StarRocks `PARTITION BY DATE(ts)` or `PARTITION BY FROM_UNIXTIME(...), col1`
        repeat
          let e ← parseExpr
          match e with
          | .col _ c => partitionBy := partitionBy ++ [c]
          | .fn _ _ [.col _ c] _ _ _ => partitionBy := partitionBy ++ [c]
          | _ => pure ()
          if !(← eatSym ",") then break
      -- MySQL / StarRocks / Doris partition list `(PARTITION p0 VALUES LESS THAN (...), ...)` (handles half-open `[lo, hi)`)
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && (tk.text == "(" || tk.text == "[") then depth := depth + 1
          else if tk.kind == .sym && (tk.text == ")" || tk.text == "]") then depth := depth - 1
    else if st.isKw "TTL" then
      let _ ← advance
      -- ClickHouse `TTL expr [DELETE|TO VOLUME ...] [WHERE ...]`
      while !(← isSym ";") && !(← isAnyKw ["SETTINGS", "AS"]) && (← peek).kind != .eof do
        let _ ← advance
    else if st.isKw "STORED" then
      let _ ← advance
      expectKw "AS"
      if ← eatKw "INPUTFORMAT" then
        let _ ← advance
        if ← eatKw "OUTPUTFORMAT" then let _ ← advance
      else
        let _ ← parseIdent
    else if st.isKw "ROW" && st.isKw "FORMAT" 1 then
      let _ ← advance; let _ ← advance
      if ← eatKw "SERDE" then let _ ← advance
      else if ← eatKw "DELIMITED" then
        while !(← isSym ";") && !(← isAnyKw ["STORED", "LOCATION", "TBLPROPERTIES", "AS"]) && (← peek).kind != .eof do
          let _ ← advance
    else if st.isSym "," then
      let _ ← advance
      -- MySQL allows commas between table options (`ENGINE=InnoDB, COMMENT='c'`)
      pure ()
    else if tk0.kind == .word &&
            ["COPY", "CLONE", "ON", "TARGET_LAG", "WAREHOUSE", "STORAGE", "BASE_LOCATION",
             "EXTERNAL_VOLUME", "CATALOG", "CHANGE_TRACKING", "TAG", "DEFAULT", "ROW", "EMPTY",
             "SAMPLE", "AUTO_REFRESH", "FILE_FORMAT", "PATTERN", "INTEGRATION", "REFRESH_ON_CREATE",
             "WITHOUT", "DISTRIBUTED", "ROLLUP", "UNIQUE", "DUPLICATE", "AGGREGATE",
             "PROPERTIES", "PRIMARY", "INDEX", "ENGINE", "AUTO_INCREMENT", "CHARSET", "CHARACTER",
             "COLLATE", "DISTSTYLE", "DISTKEY", "SORTKEY", "COMPOUND", "INTERLEAVED", "BACKUP",
             "STRICT", "SHALLOW", "DEEP", "INHERITS", "KEY_BLOCK_SIZE", "MAX_ROWS", "MIN_ROWS",
             "ROW_FORMAT", "PACK_KEYS", "STATS_PERSISTENT", "COMPRESSION", "ENCRYPTION"].contains tk0.text.toUpper then
      let _ ← advance
      -- Track paren depth so `CLONE tbl AT (TIMESTAMP => CAST(... AS TIMESTAMPTZ))` doesn't stop at inner `AS`!
      let mut depth : Nat := 0
      while (← peek).kind != .eof do
        let st2 ← get
        if depth == 0 && (st2.isSym ";" || (st2.isKw "AS" && !st2.isKw "OF" 1) || st2.isAnyKw ["CLUSTER", "WITH"]) then break
        let tk ← advance
        if tk.kind == .sym && tk.text == "(" then depth := depth + 1
        else if tk.kind == .sym && tk.text == ")" && depth > 0 then depth := depth - 1
    else if st.isKw "SETTINGS" then
      let _ ← advance
      repeat
        let _ ← parseIdent
        expectSym "="
        let _ ← parseExpr
        if !(← eatSym ",") then break
    else if st.isKw "OPTIONS" then
      let _ ← advance
      expectSym "("
      skipBalancedParens
    else if st.isKw "CLUSTERED" then
      let _ ← advance
      expectKw "BY"
      expectSym "("
      skipBalancedParens
      if ← eatKw "SORTED" then
        expectKw "BY"
        expectSym "("
        skipBalancedParens
      if ← eatKw "INTO" then
        let _ ← advance
        let _ ← eatKw "BUCKETS"
    else if st.isKw "LIKE" then
      let _ ← advance
      let _ ← parseDottedIdent
    else if st.isKw "PARTITIONED" then
      let _ ← advance
      expectKw "BY"
      expectSym "("
      repeat
        let e ← parseExpr
        if !(← isAnySym [",", ")"]) then
          let _ ← parseSqlType
        if let .col _ c := e then partitionBy := partitionBy ++ [c]
        if !(← eatSym ",") then break
      expectSym ")"
    else if st.isKw "WITH" then
      let _ ← advance
      if ← isSym "(" then
        withOptions ← parseKeyValOptions
      else
        -- BigQuery `WITH CONNECTION c` / Snowflake `WITH ROW ACCESS POLICY ...`
        while !(← isSym ";") && !(← isKw "AS") && (← peek).kind != .eof do let _ ← advance
    else if st.isKw "TBLPROPERTIES" then
      let _ ← advance
      tblProperties ← parseKeyValOptions
    else if st.isKw "COMMENT" then
      let _ ← advance
      let _ ← eatSym "="
      let _ ← advance
    else if st.isKw "LOCATION" then
      let _ ← advance
      let _ ← eatSym "="
      while !(← isSym ";") && !(← isAnyKw ["AUTO_REFRESH", "FILE_FORMAT", "PATTERN", "PARTITION", "AS", "WITH", "TBLPROPERTIES", "COMMENT"]) && (← peek).kind != .eof do
        let _ ← advance
    else if st.isKw "AS" then
      let _ ← advance
      let _ ← eatKw "MATERIALIZED"
      let st2 ← get
      if st2.isKw "USING" && st2.isKw "EXTERNAL" 1 then
        -- Athena `CREATE TABLE t ... AS USING EXTERNAL FUNCTION ... SELECT ...`
        while !(← isAnyKw ["SELECT", "WITH"]) && !(← isSym ";") && (← peek).kind != .eof do
          let _ ← advance
      asQuery? := some (← parseQuery)
    else if st.isKw "APPLY" && st.isSym "(" 1 then
      -- ClickHouse `COLUMNS('.*field') APPLY(toUInt64)`
      let _ ← advance
      expectSym "("
      let _ ← parseExpr
      expectSym ")"
    else if st.isKw "UESCAPE" then
      let _ ← advance; let _ ← advance
    else if st.isKw "AGAINST" && st.isSym "(" 1 then
      -- MySQL `MATCH(...) AGAINST('abc' IN BOOLEAN MODE)`
      let _ ← advance; let _ ← advance
      skipBalancedParens
    else if st.isKw "COLLATE" then
      let _ ← advance
      -- GoogleSQL / Postgres `expr COLLATE "binary"` or `COLLATE @collation_name`
      let _ ← eatSym "@"
      let _ ← advance
    else if st.isKw "WATERMARK" then
      let _ ← advance
      -- Spark 3.5+ Structured Streaming SQL: `FROM tbl WATERMARK ts DELAY OF INTERVAL 5 SECONDS`
      let _ ← parseIdent
      expectKw "DELAY"
      expectKw "OF"
      let _ ← parseExpr
    else
      break
  pure (.createTable {
    temporary, orReplace, ifNotExists, name, columns, watermark?,
    primaryKey, pkNotEnforced, uniqueKeys, foreignKeys, checkExprs,
    partitionBy, clusterBy, engine?, usingFormat?, withOptions, tblProperties, asQuery?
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
            if (← isKw "NOT") && (← isKw "NULL" 1) then let _ ← advance; let _ ← advance
            if ← eatKw "COMMENT" then let _ ← advance
        colNames := colNames ++ [c]
        if !(← eatSym ",") then break
    expectSym ")"
  repeat
    if ← eatKw "WITH" then
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
      else
        while !(← isSym ";") && !(← isKw "AS") && (← peek).kind != .eof do let _ ← advance
    else if ← eatKw "COPY" then
      let _ ← eatKw "GRANTS"
      let _ ← parseColAliasList
    else if ← eatKw "CHANGE_TRACKING" then
      let _ ← eatSym "="; let _ ← parseExpr
      let _ ← parseColAliasList
    else if ← eatKw "ROW" then
      while !(← isSym ";") && !(← isKw "AS") && (← peek).kind != .eof do let _ ← advance
    else if (← isKw "SQL") && (← isKw "SECURITY" 1) then
      let _ ← advance; let _ ← advance; let _ ← advance
    else if ← eatKw "SECURITY" then
      let _ ← advance
    else if ← eatKw "OPTIONS" then
      if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    else if ← eatKw "TBLPROPERTIES" then
      let _ ← parseKeyValOptions
    else if ← eatKw "COMMENT" then
      let _ ← eatSym "="
      let _ ← advance
    else break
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
    if ← eatKw "LOCKING" then
      while !(← isKw "SELECT") && !(← isKw "WITH") && !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
    let query ← parseQuery
    if (← isKw "WITH") && ((← isKw "NO" 1) || (← isKw "CHECK" 1) || (← isKw "CASCADED" 1) || (← isKw "LOCAL" 1)) then
      while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
    pure (.createView { temporary, orReplace, ifNotExists, name, colNames, query })

private partial def parseStmt : P Stmt :=
  letI : ParseCtx := ⟨parseExpr, parseQuery, parseRelation, parseAdditive⟩
  do
  let _ ← collectHints
  if ← eatKw "SET" then
    let _ := (← eatKw "VARIABLE") || (← eatKw "VAR") || (← eatKw "SESSION") || (← eatKw "GLOBAL") || (← eatKw "LOCAL") || (← eatKw "PERSIST") || (← eatKw "PERSIST_ONLY")
    if (← isKw "NAMES") || (← isKw "TRANSACTION") || ((← isKw "CHARACTER") && (← isKw "SET" 1)) then
      while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
      return .setOption "SET" ""
    if (← isKw "TIME") && (← isKw "ZONE" 1) then
      let _ ← advance; let _ ← advance
      let mut valParts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let vt ← advance
        valParts := valParts ++ [vt.text]
      return .setOption "TIME ZONE" (String.intercalate " " valParts)
    let key ← if (← peek).kind == .str then do let t ← advance; pure t.text
      else if ← eatSym "(" then
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        pure "(vars)"
      else
        let pfx ← if ← eatSym "@@" then pure "@@" else if ← eatSym "@" then pure "@" else pure ""
        let mut k := pfx ++ (← parseDottedIdent)
        if ← eatSym ":" then
          k := k ++ ":" ++ (← parseDottedIdent)
        pure k
    let val ← if (← eatSym "=") || (← eatSym ":=") || (← eatKw "TO") then
      let mut valParts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let vt ← advance
        valParts := valParts ++ [vt.text]
      pure (String.intercalate " " valParts)
    else pure ""
    pure (.setOption key val)
  else if ← eatKw "CREATE" then
    let orReplace ← if ← eatKw "OR" then do
        let _ := (← eatKw "REPLACE") || (← eatKw "REFRESH")
        pure true
      else pure false
    let mut temporary := false
    let mut isMaterialized := false
    repeat
      if (← eatKw "TEMPORARY") || (← eatKw "TEMP") then temporary := true
      else if ← eatKw "MATERIALIZED" then isMaterialized := true
      else if (← eatKw "GLOBAL") || (← eatKw "LOCAL") || (← eatKw "TRANSIENT") ||
              (← eatKw "EXTERNAL") || (← eatKw "SNAPSHOT") || (← eatKw "INTERACTIVE") ||
              (← eatKw "DYNAMIC") || (← eatKw "ICEBERG") || (← eatKw "HYBRID") ||
              (← eatKw "SECURE") || (← eatKw "RECURSIVE") || (← eatKw "VOLATILE") ||
              (← eatKw "UNIQUE") || (← eatKw "LIVE") || (← eatKw "MULTISET") || (← eatKw "SET") ||
              (← eatKw "UNLOGGED") || (← eatKw "STREAMING") then
        pure ()
      else break
    if ((← isKw "TABLE") || (← isKw "STREAM")) && !(← isKw "FUNCTION" 1) then
      let _ ← advance
      parseCreateTable temporary orReplace
    else if ← eatKw "VIEW" then
      if isMaterialized then
        -- Materialized view (ClickHouse/BigQuery/Snowflake/Postgres) may have ON CLUSTER / ENGINE / ORDER BY
        let savedMv := (← get).idx
        let tryView : Except String (Stmt × PState) := (parseCreateView temporary orReplace).run (← get)
        match tryView with
        | .ok (st, ps) => set ps; pure st
        | .error _ =>
          modify fun s => { s with idx := savedMv }
          let mut parts : List String := []
          while !(← isSym ";") && (← peek).kind != .eof do
            let tk ← advance
            parts := parts ++ [tk.text]
          pure (.comment ("CREATE MATERIALIZED VIEW " ++ String.intercalate " " parts))
      else
        parseCreateView temporary orReplace
    else
      -- CREATE MACRO / DICTIONARY / STAGE / DATABASE / SCHEMA / FUNCTION / SEQUENCE / TYPE / SECRET / INDEX / POLICY / ...
      let mut parts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let tk ← advance
        parts := parts ++ [tk.text]
      pure (.comment ("CREATE " ++ String.intercalate " " parts))
  else if ← eatKw "INSERT" then
    if (← isKw "ALL") || (← isKw "FIRST") || ((← isKw "OVERWRITE") && ((← isKw "ALL" 1) || (← isKw "FIRST" 1))) then
      -- Snowflake multi-table `INSERT [OVERWRITE] ALL/FIRST INTO ...`
      let mut parts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let tk ← advance; parts := parts ++ [tk.text]
      pure (.comment ("INSERT " ++ String.intercalate " " parts))
    else
      let _ ← eatKw "OR"
      let _ := (← eatKw "IGNORE") || (← eatKw "REPLACE") || (← eatKw "UPDATE") || (← eatKw "ABORT") || (← eatKw "FAIL") || (← eatKw "ROLLBACK")
      let overwrite ← if ← eatKw "OVERWRITE" then pure true
        else do let _ ← eatKw "INTO"; pure false
      let _ ← eatKw "TABLE"
      if ← eatKw "FUNCTION" then
        -- ClickHouse `INSERT INTO TABLE FUNCTION remote(...) VALUES (...)`
        let mut parts : List String := []
        while !(← isSym ";") && (← peek).kind != .eof do
          let tk ← advance; parts := parts ++ [tk.text]
        pure (.comment ("INSERT INTO TABLE FUNCTION " ++ String.intercalate " " parts))
      else
        let target ← parseDottedIdent
        if ← eatKw "AS" then let _ ← parseIdent
        -- Optional Polars/Iceberg `FOR VERSION AS OF '...'`
        if (← isKw "FOR") && (← isKw "VERSION" 1) then
          let _ ← advance; let _ ← advance; let _ ← eatKw "AS"; let _ ← eatKw "OF"; let _ ← parseExpr
        let mut partSpec : List (String × Option Expr) := []
        if ← eatKw "PARTITION" then
          expectSym "("
          repeat
            let k ← parseIdent
            let v? ← if ← eatSym "=" then some <$> parseExpr else pure none
            partSpec := partSpec ++ [(k, v?)]
            if !(← eatSym ",") then break
          expectSym ")"
        let mut targetCols : List String := []
        if (← isSym "(") && !((← isKw "SELECT" 1) || (← isKw "WITH" 1) || (← isKw "VALUES" 1)) then
          let _ ← advance
          if !(← isSym ")") then
            repeat
              targetCols := targetCols ++ [← parseDottedIdent]
              if !(← eatSym ",") then break
          expectSym ")"
        -- DuckDB `INSERT INTO x BY NAME SELECT ...` / Databricks `REPLACE USING (...) | REPLACE WHERE ...` / ClickHouse `FORMAT Values(...)`
        if (← isKw "BY") && ((← isKw "NAME" 1) || (← isKw "POSITION" 1)) then
          let _ ← advance; let _ ← advance
        if ← eatKw "REPLACE" then
          if ← eatKw "USING" then
            if ← eatSym "(" then
              let mut depth : Nat := 1
              while depth > 0 && (← peek).kind != .eof do
                let tk ← advance
                if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
          else if ← eatKw "WHERE" then
            let _ ← parseExpr
        if ← eatKw "FORMAT" then
          while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
          return .insertInto { overwrite, target, partitionSpec := partSpec, targetCols, query := .values [], onConflict? := none }
        let query ← if (← isKw "DEFAULT") && (← isKw "VALUES" 1) then
            let _ ← advance; let _ ← advance; pure (.values [])
          else if ← eatKw "VALUE" then
            -- MySQL `INSERT INTO t VALUE (1)`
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
              else break
              if !(← eatSym ",") then break
            pure (.values rows)
          else if ← eatKw "SET" then
            -- MySQL `INSERT INTO t SET col1 = 1, col2 = DEFAULT [AS new]`
            repeat
              let _ ← parseDottedIdent; expectSym "="
              if ← eatKw "DEFAULT" then pure () else let _ ← parseExpr
              if !(← eatSym ",") then break
            if ← eatKw "AS" then let _ ← parseIdent
            pure (.values [])
          else parseQuery
        -- Flink 2.x FLIP-480: `ON CONFLICT DO ...` / DuckDB `RETURNING ...` / GoogleSQL `ASSERT_ROWS_MODIFIED` / `THEN RETURN`
        let mut onConflict? : Option String := none
        repeat
          if ← eatKw "ON" then
            if ← eatKw "CONFLICT" then
              if ← eatSym "(" then
                let mut depth : Nat := 1
                while depth > 0 && (← peek).kind != .eof do
                  let tk ← advance
                  if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                  else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
              else if (← isKw "ON") && (← isKw "CONSTRAINT" 1) then
                let _ ← advance; let _ ← advance; let _ ← parseIdent
              if ← eatKw "WHERE" then let _ ← parseExpr
              expectKw "DO"
              let act ← advance
              onConflict? := some act.text.toUpper
              if act.text.toUpper == "UPDATE" then
                while !(← isSym ";") && !(← isKw "RETURNING") && (← peek).kind != .eof do let _ ← advance
            else
              -- MySQL `ON DUPLICATE KEY UPDATE ...`
              while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
          else if (← isKw "THEN") && (← isKw "RETURN" 1) then
            while !(← isSym ";") && !(← isKw "ASSERT_ROWS_MODIFIED") && (← peek).kind != .eof do let _ ← advance
          else if ← eatKw "RETURNING" then
            while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
          else if ← eatKw "ASSERT_ROWS_MODIFIED" then
            let _ ← parseExpr
          else break
        pure (.insertInto { overwrite, target, partitionSpec := partSpec, targetCols, query, onConflict? })
  else if ← eatKw "UPDATE" then
    let _ ← collectHints
    let tbl ← parseDottedIdent
    while ← eatSym "," do
      let _ ← parseRelation
    if (← isKw "ON") && (← isKw "CLUSTER" 1) then
      let _ ← advance; let _ ← advance; let _ ← advance
    let alias? ← if ← eatKw "AS" then some <$> parseIdent
      else if !(← isKw "SET") && !(← isKw "INNER") && !(← isKw "LEFT") && !(← isKw "RIGHT") && !(← isKw "JOIN") && !(← isKw "FROM") && !(← isKw "WHERE") && !(← isKw "FOR") then
        some <$> parseIdent
      else pure none
    if (← isKw "FOR") && ((← isKw "VERSION" 1) || (← isKw "SYSTEM_TIME" 1)) then
      let _ ← advance; let _ ← advance; let _ ← eatKw "AS"; let _ ← eatKw "OF"; let _ ← parseExpr
    -- MySQL `UPDATE t [AS a] [INNER|LEFT|RIGHT] JOIN src ON cond SET ...` or Teradata `UPDATE t FROM a, b SET ...`
    let mut fromRel? : Option Relation := none
    let mut joinCond? : Option Expr := none
    if (← eatKw "INNER") || (← eatKw "LEFT") || (← eatKw "RIGHT") || (← isKw "JOIN") then
      let _ ← eatKw "OUTER"
      let _ ← eatKw "JOIN"
      let r ← parsePrimaryRelation
      fromRel? := some r
      if ← eatKw "ON" then
        joinCond? := some (← parseExpr)
    else if ← eatKw "FROM" then
      fromRel? := some (← parseRelation)
      while ← eatSym "," do
        let _ ← parseRelation
    expectKw "SET"
    let mut assigns : List (String × Expr) := []
    repeat
      if ← eatSym "(" then
        -- GoogleSQL nested DML: `UPDATE t SET (DELETE arr WHERE ...)` or tuple assignment `(a, b) = (1, 2)`
        let mut depth : Nat := 1
        while depth > 0 && (← peek).kind != .eof do
          let tk ← advance
          if tk.kind == .sym && tk.text == "(" then depth := depth + 1
          else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
        if ← eatSym "=" then
          let _ ← parseExpr
      else
        let colRef ← parseDottedIdent
        let colName := (colRef.splitOn ".").getLast!
        -- Optional GoogleSQL array element / field path / proto extension: `SET arr[OFFSET(0)] = 100` / `SET p.(pkg.ext) = 1`
        while (← isSym "[") || (← isSym ".") do
          if ← eatSym "[" then
            let mut depth : Nat := 1
            while depth > 0 && (← peek).kind != .eof do
              let tk ← advance
              if tk.kind == .sym && tk.text == "[" then depth := depth + 1
              else if tk.kind == .sym && tk.text == "]" then depth := depth - 1
          else if ← eatSym "." then
            if ← eatSym "(" then
              let mut depth : Nat := 1
              while depth > 0 && (← peek).kind != .eof do
                let tk ← advance
                if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
            else
              let _ ← parseIdent
        expectSym "="
        let val ← parseExpr
        assigns := assigns ++ [(colName, val)]
      if !(← eatSym ",") then break
    if ← eatKw "FROM" then
      fromRel? := some (← parseRelation)
      while ← eatSym "," do
        let _ ← parseRelation
    let where? ← if ← eatKw "WHERE" then some <$> parseExpr else pure none
    if ← eatKw "ORDER" then do expectKw "BY"; let _ ← parseOrderList
    if ← eatKw "LIMIT" then let _ ← parseExpr
    if ← eatKw "RETURNING" then
      while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
    if ← eatKw "SETTINGS" then
      repeat
        let _ ← parseIdent; expectSym "="; let _ ← parseExpr
        if !(← eatSym ",") then break
    -- GoogleSQL `THEN RETURN ...` / `ASSERT_ROWS_MODIFIED ...`
    if (← isKw "THEN") && (← isKw "RETURN" 1) then
      while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
    if ← eatKw "ASSERT_ROWS_MODIFIED" then
      let _ ← parseExpr
    let combinedWhere := match joinCond?, where? with
      | some jc, some w => some (.binOp "AND" jc w)
      | some jc, none => some jc
      | none, w => w
    pure (.updateStmt { table := tbl, alias?, assignments := assigns, fromRel?, where? := combinedWhere })
  else if ← eatKw "DELETE" then
    let _ ← collectHints
    -- Handle `DELETE FROM t ...`, BigQuery `DELETE t WHERE ...`, and MySQL `DELETE t1, t2 FROM t1 INNER JOIN t2 ...`
    let mut targetAlias? : Option String := none
    let tbl ← if ← eatKw "FROM" then
        let t ← parseDottedIdent
        while ← eatSym "," do let _ ← parseDottedIdent
        pure t
      else
        let first ← parseDottedIdent
        while ← eatSym "," do let _ ← parseDottedIdent
        if ← eatKw "FROM" then
          targetAlias? := some first
          parseDottedIdent
        else
          pure first
    if (← isKw "ON") && (← isKw "CLUSTER" 1) then
      let _ ← advance; let _ ← advance; let _ ← advance
    if (← isKw "FOR") && ((← isKw "VERSION" 1) || (← isKw "SYSTEM_TIME" 1)) then
      let _ ← advance; let _ ← advance; let _ ← eatKw "AS"; let _ ← eatKw "OF"; let _ ← parseExpr
    else if (← isKw "VERSION") && (← isKw "AS" 1) then
      let _ ← advance; let _ ← advance; let _ ← eatKw "OF"; let _ ← parseExpr
    let alias? ← if ← eatKw "AS" then some <$> parseIdent
      else if !(← isKw "USING") && !(← isKw "WHERE") && !(← isKw "INNER") && !(← isKw "JOIN") && !(← isKw "SETTINGS") &&
              !(← isKw "FORCE") && !(← isKw "USE") && !(← isKw "IGNORE") && !(← isKw "ORDER") && !(← isKw "LIMIT") &&
              !(← isSym ";") && (← peek).kind != .eof then
        some <$> parseIdent
      else pure targetAlias?
    if (← isKw "FORCE") || (← isKw "USE") || (← isKw "IGNORE") then
      if (← isKw "INDEX" 1) || (← isKw "KEY" 1) then
        let _ ← advance; let _ ← advance
        if ← eatSym "(" then
          let mut depth : Nat := 1
          while depth > 0 && (← peek).kind != .eof do
            let tk ← advance
            if tk.kind == .sym && tk.text == "(" then depth := depth + 1
            else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
    let mut usingRel? : Option Relation := none
    let mut joinCond? : Option Expr := none
    if ← eatKw "USING" then
      usingRel? := some (← parseRelation)
      while ← eatSym "," do
        let _ ← parseRelation
    else if (← isKw "INNER") || (← isKw "LEFT") || (← isKw "RIGHT") || (← isKw "JOIN") then
      -- MySQL `DELETE t1, t2 FROM t1 INNER JOIN t2 INNER JOIN t3 WHERE ...`
      while (← isKw "INNER") || (← isKw "LEFT") || (← isKw "RIGHT") || (← isKw "JOIN") do
        let _ := (← eatKw "INNER") || (← eatKw "LEFT") || (← eatKw "RIGHT")
        let _ ← eatKw "OUTER"
        let _ ← eatKw "JOIN"
        usingRel? := some (← parsePrimaryRelation)
        if ← eatKw "ON" then
          joinCond? := some (← parseExpr)
    let where? ← if ← eatKw "WHERE" then some <$> parseExpr else pure none
    if ← eatKw "ORDER" then do expectKw "BY"; let _ ← parseOrderList
    if ← eatKw "LIMIT" then let _ ← parseExpr
    if ← eatKw "RETURNING" then
      while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
    if ← eatKw "SETTINGS" then
      repeat
        let _ ← parseIdent; expectSym "="; let _ ← parseExpr
        if !(← eatSym ",") then break
    -- GoogleSQL `THEN RETURN ...` / `ASSERT_ROWS_MODIFIED ...`
    if (← isKw "THEN") && (← isKw "RETURN" 1) then
      while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
    if ← eatKw "ASSERT_ROWS_MODIFIED" then
      let _ ← parseExpr
    let combinedWhere := match joinCond?, where? with
      | some jc, some w => some (.binOp "AND" jc w)
      | some jc, none => some jc
      | none, w => w
    pure (.deleteStmt { table := tbl, alias?, usingRel?, where? := combinedWhere })
  else if ← eatKw "MERGE" then
    let _ ← eatKw "INTO"
    let tbl ← parseDottedIdent
    let alias? ← if ← eatKw "AS" then some <$> parseIdent
      else if !(← isKw "USING") then some <$> parseIdent
      else pure none
    expectKw "USING"
    let srcRel ← parsePrimaryRelation
    let onCond ← if ← eatKw "ON" then parseExpr
      else if ← eatKw "USING" then do
        expectSym "("
        let _ ← parseIdent
        while ← eatSym "," do let _ ← parseIdent
        expectSym ")"
        pure (.lit (.bool true))
      else pure (.lit (.bool true))
    -- Parse `WHEN [NOT] MATCHED THEN UPDATE SET ...` or `UPDATE ALL BY NAME` or `DELETE` or `INSERT`
    if ← eatKw "WHEN" then
      let isNot ← eatKw "NOT"
      expectKw "MATCHED"
      if ← eatKw "BY" then
        let _ := (← eatKw "TARGET") || (← eatKw "SOURCE")
      let _ ← if ← eatKw "AND" then some <$> parseExpr else pure none
      expectKw "THEN"
      if !isNot && (← eatKw "UPDATE") then
        if ← eatKw "SET" then
    let _ ← eatKw "VARIABLE"
          let mut assigns : List (String × Expr) := []
          repeat
            let colRef ← parseDottedIdent
            let colName := (colRef.splitOn ".").getLast!
            expectSym "="
            let val ← parseExpr
            assigns := assigns ++ [(colName, val)]
            if !(← eatSym ",") then break
          while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
          pure (.updateStmt { table := tbl, alias?, assignments := assigns, fromRel? := some srcRel, where? := some onCond })
        else
          -- Snowflake `WHEN MATCHED THEN UPDATE ALL BY NAME ...`
          while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
          pure (.comment s!"MERGE INTO {tbl}")
      else if ← eatKw "DELETE" then
        while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
        pure (.deleteStmt { table := tbl, alias?, usingRel? := some srcRel, where? := some onCond })
      else
        while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
        pure (.comment s!"MERGE INTO {tbl}")
    else
      while !(← isSym ";") && (← peek).kind != .eof do let _ ← advance
      pure (.comment s!"MERGE INTO {tbl}")
  else if ← isKw "ALTER" then
    -- ClickHouse mutations: `ALTER TABLE tbl UPDATE col = expr WHERE ...` / `ALTER TABLE tbl DELETE WHERE ...`
    let savedIdx := (← get).idx
    let _ ← eatKw "ALTER"
    if ← eatKw "TABLE" then
      let tbl ← parseDottedIdent
      if ← eatKw "UPDATE" then
        let mut assigns : List (String × Expr) := []
        repeat
          let colName ← parseIdent
          expectSym "="
          let val ← parseExpr
          assigns := assigns ++ [(colName, val)]
          if !(← eatSym ",") then break
        let where? ← if ← eatKw "WHERE" then some <$> parseExpr else pure none
        pure (.updateStmt { table := tbl, assignments := assigns, where? })
      else if ← eatKw "DELETE" then
        let where? ← if ← eatKw "WHERE" then some <$> parseExpr else pure none
        pure (.deleteStmt { table := tbl, where? })
      else
        modify fun st => { st with idx := savedIdx }
        let mut parts : List String := []
        while !(← isSym ";") && (← peek).kind != .eof do
          let tk ← advance
          parts := parts ++ [tk.text]
        pure (.comment (String.intercalate " " parts))
    else
      modify fun st => { st with idx := savedIdx }
      let mut parts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let tk ← advance
        parts := parts ++ [tk.text]
      pure (.comment (String.intercalate " " parts))
  else if (← peek).kind == .word &&
          ["DROP", "SHOW", "DESCRIBE", "DESC", "EXPLAIN", "USE", "RESET", "CACHE", "UNCACHE",
           "ANALYZE", "REFRESH", "TRUNCATE", "LOAD", "ADD", "MSCK", "CLEAR", "COMMENT",
           "REPLACE", "REPAIR", "MAP", "REDUCE", "UNDROP", "OPTIMIZE", "ATTACH", "DETACH",
           "INSTALL", "GRANT", "REVOKE", "REMOVE", "PUT", "GET", "COPY", "CALL", "DECLARE",
           "BEGIN", "PIVOT", "UNPIVOT", "PRAGMA", "VACUUM", "RENAME", "EXCHANGE", "EXPORT",
           "IMPORT", "SYSTEM", "KILL", "CHECK", "ASSERT", "EXEC", "EXECUTE", "LIST", "COMMIT",
           "ROLLBACK", "START", "RM", "LS", "FOR", "LOOP", "WHILE", "REPEAT", "FORCE",
           "SUMMARIZE", "CHECKPOINT", "PIVOT_WIDER", "RUN", "PRINT", "TERMINATE", "PAUSE",
           "RESUME", "DEFINE", "UNSET", "UNLOAD", "LOCKING", "USING", "COLLECT", "HELP", "SEL", "REINDEX", "INS", "END", "LOCK", "UNLOCK", "LATENESS"].contains (← peek).text.toUpper then
    -- For `BEGIN ... END`, consume through matching `END` (may contain inner `;`)
    if ← eatKw "BEGIN" then
      let mut parts : List String := ["BEGIN"]
      let mut depth : Nat := 1
      while depth > 0 && (← peek).kind != .eof do
        let tk ← advance
        if tk.kind == .word && tk.text.toUpper == "BEGIN" then depth := depth + 1
        else if tk.kind == .word && tk.text.toUpper == "END" then depth := depth - 1
        parts := parts ++ [tk.text]
      pure (.comment (String.intercalate " " parts))
    else
      let mut parts : List String := []
      while !(← isSym ";") && (← peek).kind != .eof do
        let tk ← advance
        parts := parts ++ [tk.text]
      pure (.comment (String.intercalate " " parts))
  else if ← isKw "WITH" then
    -- Probe for `WITH cte AS (...) INSERT/UPDATE/DELETE ...`; fall back cleanly to `parseQuery` for all other WITH forms
    let savedSt ← get
    let tryWithDml : Except String (Stmt × PState) :=
      (show P Stmt from do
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
            else do let _ ← eatKw "INTO"; pure false
          let _ ← eatKw "TABLE"
          let target ← parseDottedIdent
          if ← eatKw "AS" then let _ ← parseIdent
          if (← isKw "FOR") && (← isKw "VERSION" 1) then
            let _ ← advance; let _ ← advance; let _ ← eatKw "AS"; let _ ← eatKw "OF"; let _ ← parseExpr
          let targetCols ← parseColAliasList
          if ← eatKw "REPLACE" then
            if ← eatKw "USING" then
              if ← eatSym "(" then
                let mut depth : Nat := 1
                while depth > 0 && (← peek).kind != .eof do
                  let tk ← advance
                  if tk.kind == .sym && tk.text == "(" then depth := depth + 1
                  else if tk.kind == .sym && tk.text == ")" then depth := depth - 1
            else if ← eatKw "WHERE" then
              let _ ← parseExpr
          let q ← parseQuery
          let qWithCtes := match q with
            | .select _ _ h d do_ its fs w gb hv ql ws ob lm of_ =>
              Query.select ctes rec h d do_ its fs w gb hv ql ws ob lm of_
            | other => other
          pure (.insertInto { overwrite, target, targetCols, query := qWithCtes })
        else if (← isKw "UPDATE") || (← isKw "DELETE") then
          parseStmt
        else
          fail "not WITH-DML").run savedSt
    match tryWithDml with
    | .ok (st, st') =>
      set st'
      pure st
    | .error _ =>
      set savedSt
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
  let toks ← tokenize src dialect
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
  let toks ← tokenize src dialect
  let (q, st) ← parseQuery.run { toks, idx := 0, dialect }
  let next := st.toks.getD st.idx { kind := .eof, text := "", pos := 0 }
  if next.kind != .eof && !(next.kind == .sym && next.text == ";") then
    throw s!"unexpected trailing token '{next.text}' at pos {next.pos}"
  pure q

end CypherLean.StreamSql.Parser
