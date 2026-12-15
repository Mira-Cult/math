import Lake
open Lake DSL

package «published-bm4-book»

/-- Check the isolated CommonBook proof. See check.py --help for options. -/
script verify (args) do
  let file := (← getRootPackage).dir / "check.py"
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["-B", file.toString] ++ args.toArray
  }
  child.wait
