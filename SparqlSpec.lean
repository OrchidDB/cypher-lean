import CypherLean.Sparql.Wire

/-! `sparql-spec`: the SPARQL 1.1 reference evaluator as a line-oriented server. -/

open CypherLean.Sparql

def main (_args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    unless line.trim.isEmpty do
      stdout.putStrLn (Wire.handle line.trim)
      stdout.flush
  return 0
