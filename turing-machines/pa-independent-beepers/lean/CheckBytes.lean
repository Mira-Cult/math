import BeeperPA

/-- Compare the actual bytes published with the Lean literal tables and
the marked-transition files. No normalization of whitespace or line
endings is done by `readBinFile`. -/
private def checkBytes (path : System.FilePath) (expected : String) : IO Unit := do
  let actual ← IO.FS.readBinFile path
  unless actual.data == expected.toUTF8.data do
    throw (IO.userError s!"byte mismatch: {path}")
  IO.println s!"[check] {path}: exact Lean literal bytes"

def main : IO Unit := do
  checkBytes "../machines/M26/machine.tm" BeeperPA.Stair26.PublicTable.machineTm
  checkBytes "../machines/M26/events.tsv" "state\tread\tlabel\n11\t0\tbeep\n"
  checkBytes "../machines/M27/machine.tm" BeeperPA.Machine27Marked.machine27Tm
  checkBytes "../machines/M27/events.tsv" BeeperPA.Machine27Marked.events27Tsv
  checkBytes "../machines/M28/machine.tm" BeeperPA.Machine28State.machine28Tm
  checkBytes "../machines/M27StairState/machine.tm" BeeperPA.Machine27StairState.machineTm
