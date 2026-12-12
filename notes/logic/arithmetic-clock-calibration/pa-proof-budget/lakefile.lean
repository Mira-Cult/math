import Lake
open Lake DSL

package «pa-proof-budget»

/- No default target, no pre-build hook, no automatic network access.
   These are named replay targets, not installed libraries or core dependencies. -/
private def replay (dir : System.FilePath) (mode : String)
    (planOnly := false) : FetchM (Job Unit) := do
  let args := #["-B", (dir / "check.py").toString, mode]
  let args := if planOnly then args.push "--plan" else args
  Job.async do
    proc { cmd := "python3", args := args }

target plan pkg : Unit := replay pkg.dir "clock" true
target source pkg : Unit := replay pkg.dir "source"
target clock pkg : Unit := replay pkg.dir "clock"
