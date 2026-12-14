import Stair28.SeededUnaryEntry

open TMLib.Generic Geometry Stair28 SeededUnaryEntry TwoProtectorReturn

local instance : DecidableEq Descriptor := inferInstance
local instance : DecidableEq (Option Descriptor) := inferInstance
local instance : DecidableEq (List (Option Descriptor)) := inferInstance
local instance : DecidableEq (List (List (Option Descriptor))) := inferInstance

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one literal machine table path")
  let raw ← IO.FS.readFile path
  let .ok parsed := Parse.load Geometry.line Parse.lineMove guard.startHead 0 raw "state\tread\tlabel\n"
    | throw (IO.userError s!"parse failed: {path}")
  unless decide (summary parsed.machine = summary guard) &&
    ((slots guard).flatten.filter Option.isSome).length == 30 do
    throw (IO.userError "all-slot, starting configuration, palette or halt mismatch")
  IO.println "Exact original guard matches every slot, including all holes and the sole moving halt."
