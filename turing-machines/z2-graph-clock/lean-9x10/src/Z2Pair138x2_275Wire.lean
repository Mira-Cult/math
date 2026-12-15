import Z2Pair138x2_275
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
    | ["new"] => pure Z2Pair138x2_275.rows
    | ["source"] => pure Z2Pair51x3_152.rows
    | ["original"] => pure Z2NineInk83Bridge.targetRows
    | _ => throw (IO.userError "choose new, source or original")
  for e in rows do
    IO.println (rowText e)
