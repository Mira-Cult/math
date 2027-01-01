import PRALogic.CompactProofCodec
import PRALogic.CompactTests

set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact
open Tests

def diamond (depth : Nat) : PackedTable :=
  ⟨simpleSyntax,⟨.refl 0 0,[]⟩::(List.range depth).map
    (fun i=>⟨.trans 0 0 0 0,[i,i]⟩),depth,0,0⟩

example : (diamond 30).check=true := by decide
example : tokenCheck (encodePacked (chain 30))=true := by
  unfold tokenCheck;rw [decodeEncode];decide
example : tokenCheck (encodePacked (diamond 30))=true := by
  unfold tokenCheck;rw [decodeEncode];decide

structure Stats where
  programNodes : Nat
  termNodes : Nat
  formulaNodes : Nat
  contextRows : Nat
  proofNodes : Nat
  proofEdges : Nat
  rootDepth : Nat
  tokenCount : Nat
  textBytes : Nat
  deriving Repr

def depths (rows : List PackedRow) : Array Nat :=
  rows.foldl (fun prior r=>prior.push
    (1+r.refs.foldl (fun n i=>max n (prior[i]?.getD 0)) 0)) #[]

def stats (t : PackedTable) : Stats :=
  ⟨t.syntaxTables.programs.length,t.syntaxTables.terms.length,
    t.syntaxTables.forms.length,t.syntaxTables.contexts.length,
    t.rows.length,t.rows.foldl (fun n r=>n+r.refs.length) 0,
    (depths t.rows)[t.root]?.getD 0,(encodePacked t).length,(text t).utf8ByteSize⟩

def bench (label : String) (t : PackedTable) (repeats : Nat) : IO Unit := do
  let data := text t
  IO.println s!"{label}: {repr (stats t)}"
  let start ← IO.monoNanosNow
  let mut accepted:=0
  for _ in [:repeats] do
    if textCheck data then accepted:=accepted+1
  let stop ← IO.monoNanosNow
  IO.println s!"  {accepted}/{repeats} accepted; elapsed ns={stop-start}"

end Aperture.PRA.Object.Certificates.Compact

open Aperture.PRA.Object.Certificates.Compact in
def main : IO Unit := do
  unless textCheck (text (Tests.chain 30)) && textCheck (text (diamond 30)) &&
      !(textCheck (text Tests.shared++" 0")) && !(textCheck "not-a-proof") do
    throw (IO.userError "Compact text codec regression failed")
  bench "symmetry chain depth 30" (Tests.chain 30) 1000
  bench "shared binary chain depth 30" (diamond 30) 1000
  bench "shared binary chain depth 1000" (diamond 1000) 100
