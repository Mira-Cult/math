import PRALogic.Compact
open Aperture.PRA.Object.Certificates.Compact

/-- Routine portable direct replay. The declared target/root is checked
inside the table; callers needing an independently given judgment use
certify in the library. No abstract tree or legacy integer is built. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let contents ← IO.FS.readFile path
    match parseText contents with
    | none => IO.eprintln "Rejected: malformed text tokens"; pure 1
    | some tokens =>
      match decodeTokens tokens with
      | none => IO.eprintln "Rejected: malformed compact table"; pure 1
      | some t =>
        if t.check then
          IO.println s!"Accepted: {t.rows.length} rows, root {t.root}, context {t.targetContext}, formula {t.targetFormula}, {contents.utf8ByteSize} bytes"
          pure 0
        else
          IO.eprintln "Rejected: invalid syntax, local rule, premise, or root judgment"
          pure 1
  | _=>IO.eprintln "Usage: lean --run CheckCompact.lean <proof-table.txt>";pure 2
