import LaverNativeNestedEigenSource
import LaverNativeLiveEigenCompile
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def nestedEigenEval : Option (List Nat × List Nat × List Nat) := do
  let z ← compileRawRoot nestedEigenCtx nestedEigenSource
  match hb : z.origins.find? (fun o=>o.sourcePath=[0,0]), _ha : z.origins.find? (fun o=>o.sourcePath=[]) with
  | some b,some a=>
    let S ← compileSymbolicSite (c:=nestedEigenCtx) (p:=nestedEigenSource) (C:=translate nestedEigenCtx nestedEigenSeq) b (List.mem_of_find?_eq_some hb)
    let mid ← patchCut z.tree b.targetPath S.replacement
    let live ← getCut mid a.targetPath
    let view : RawOrigin := {a with target:=live}
    let z' : RawBuilt := ⟨mid,[view]⟩
    let T ← compileSymbolicSite (c:=nestedEigenCtx) (p:=nestedEigenSource) (C:=translate nestedEigenCtx nestedEigenSeq) (z:=z') view List.mem_cons_self
    let out ← patchCut mid a.targetPath T.replacement
    pure (a.targetPath,b.targetPath,
      [z.origins.length,cutRecords z.tree,targetCuts z.tree,
      cutRecords S.replacement,S.commands,cutRecords mid,targetCuts mid,
      cutRecords a.target,cutRecords live,(if a.target=live then 0 else 1),
      cutRecords T.replacement,T.commands,cutRecords out,targetCuts out,
      (if out.check nestedEigenCtx.length (translate nestedEigenCtx nestedEigenSeq) then 1 else 0)])
  | _,_=>none

end LaverNestedTheoryKernel
open LaverNestedTheoryKernel

def main : IO Unit := do
  IO.println s!"nested eigen result: {repr nestedEigenEval}"
