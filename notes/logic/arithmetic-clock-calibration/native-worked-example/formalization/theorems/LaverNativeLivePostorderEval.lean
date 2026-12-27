import LaverNativeLivePostorderInit
import LaverNativeNestedEigenSource
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def nestedPostorderEval : Option (List (List Nat×Nat×Nat×Nat×Nat) × Nat × Nat × Bool) := do
  let z ← compileRawRoot nestedEigenCtx nestedEigenSource
  match hb : z.origins.find? (fun o=>o.sourcePath=[0,0]), ha : z.origins.find? (fun o=>o.sourcePath=[]) with
  | some b,some a=>
    let xs ← initLiveBank (c:=nestedEigenCtx) (p:=nestedEigenSource) (C:=translate nestedEigenCtx nestedEigenSeq)
      [⟨b,List.mem_of_find?_eq_some hb⟩,⟨a,List.mem_of_find?_eq_some ha⟩]
    let (receipts,out) ← runLivePostorder 2 z.tree xs 0
    pure (receipts.map (fun R=>(R.owner.sourcePath,cutRecords R.current,cutRecords R.replacement,R.commands,R.quote)),
      cutRecords out,targetCuts out,out.check 2 (translate nestedEigenCtx nestedEigenSeq))
  | _,_=>none

end LaverNestedTheoryKernel
open LaverNestedTheoryKernel

def main : IO Unit := do
  IO.println s!"generic postorder nested source: {repr nestedPostorderEval}"
