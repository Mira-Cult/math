import BeeperPA

/-- Compare the actual bytes published with the two Lean literal tables and
the single marked-transition file. No normalization of whitespace or line
endings is done by `readBinFile`. -/
private def checkBytes (path : System.FilePath) (expected : String) : IO Unit := do
  let actual ← IO.FS.readBinFile path
  unless actual.data == expected.toUTF8.data do
    throw (IO.userError s!"byte mismatch: {path}")
  IO.println s!"[check] {path}: exact Lean literal bytes"

def main : IO Unit := do
  checkBytes "../machines/M27/machine.tm" BeeperPA.Machine27Marked.machine27Tm
  checkBytes "../machines/M27/events.tsv" BeeperPA.Machine27Marked.events27Tsv
  checkBytes "../machines/M28/machine.tm" BeeperPA.Machine28State.machine28Tm
