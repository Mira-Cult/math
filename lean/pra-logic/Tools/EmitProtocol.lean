import PRALogic.CompactProtocolFixture
open Aperture.PRA.Object.Certificates.Compact

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let t:=ProtocolFixture.table
    unless t.check do throw (IO.userError "Protocol fixture failed direct checker")
    IO.FS.writeFile path (text t)
    pure 0
  | _=>pure 2
