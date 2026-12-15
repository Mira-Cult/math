import Stair28.Literal

open Stair28 TMLib.Generic

def require (b : Bool) (why : String) : IO Unit :=
  if b then pure () else throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let (table, event) ← match args with
  | [a,b] => pure (a,b)
  | _ => throw (IO.userError "usage: replay MACHINE EVENTS")
  require ((← IO.FS.readFile table) == tableText) "literal byte mismatch"
  require ((← IO.FS.readFile event) == eventText) "event byte mismatch"
  require parsedMatches "generic parser and role table differ"
  let ticks := 64289
  let report := machine.execute ticks
  require (report.clock == ticks && report.moved == ticks && report.firstStop.isNone)
    "expected every tick defined and no stop"
  require (report.config.state == some FETCH && report.config.head == -279 &&
    report.config.tape.size == 281) "wrong final cut"
  require (report.eventsRev.reverse == [1,12]) "wrong event times"
  for (t,h) in ([(1,1),(12,2)] : List (Nat × Int)) do
    let c := (machine.execute t).config
    require (c.head == h && c.state == some SHELF && c.read G c.head == G) "bad actual marked read"
  IO.println s!"literal 7×7; 28/21; single (1,0); moves {ticks}; guard -279; footprint 281; marks {report.eventsRev.reverse}"
