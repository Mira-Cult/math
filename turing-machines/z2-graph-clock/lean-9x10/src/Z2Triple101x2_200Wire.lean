import Z2Triple101x2_200
open TMLib.Sparse
private def rowText (e : Entry) : String :=
  let move := match e.arm.dir with | .left => "-1" | .right => "1"
  let next := match e.arm.next with | .work q => toString q | .halt => "halt"
  let event := match e.arm.pre with
    | none => "-"
    | some 0 => "PRE"
    | some n => "PRE" ++ toString n
  String.intercalate " " [toString e.state,toString e.read,toString e.arm.write,move,next,event]
def main (args : List String) : IO Unit := do
  let rows ← match args with
    | ["new"] => pure Z2Triple101x2_200.rows
    | ["source"] => pure Z2EightInk92Bridge.targetRows
    | _ => throw (IO.userError "choose new or source")
  for e in rows do
    IO.println (rowText e)
