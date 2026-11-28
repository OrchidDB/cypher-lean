import CypherLean

open Lean CypherLean

/-- Reads one JSON `Request` from stdin and prints the compiled query. -/
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut input := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    input := input ++ line
  match Json.parse input >>= decode >>= compileResponse with
  | .ok result =>
    IO.println result.compress
    pure 0
  | .error error =>
    IO.eprintln error
    pure 1
