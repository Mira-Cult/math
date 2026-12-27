import LaverNativeLivePostorderInit
import LaverNativeNestedEigenSource
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- Disjoint duplicate *syntax* still has distinct source applications.
   Use only existing actual source constructors and the verified generic
   antichain compiler/payment runner, with explicit original site paths. -/
def antichainStatement : Fm := .all (.set .nat) (.imp nestedEigenExists nestedEigenExists)
def antichainSource : Pf := .andR nestedEigenSource nestedEigenSource
def antichainSeq : Z3Source.Seq := ⟨[],[.and antichainStatement antichainStatement]⟩
theorem antichainAccepted : infer nestedEigenCtx antichainSource=some antichainSeq := by decide

def antichainFrame := translate nestedEigenCtx antichainSeq

def antichainEval : Option (List (List Nat×List Nat×Nat×Nat) × List Nat × Bool) := do
  let z ← compileRawRoot nestedEigenCtx antichainSource
  match h0 : z.origins.find? (fun o=>o.sourcePath=[0,0,0]), h1 : z.origins.find? (fun o=>o.sourcePath=[1,0,0]) with
  | some a,some b=>
    let picked : List (ActualOrigin z) := [⟨a,List.mem_of_find?_eq_some h0⟩,⟨b,List.mem_of_find?_eq_some h1⟩]
    let sites ← prepareSymbolicSites (c:=nestedEigenCtx) (p:=antichainSource) (C:=antichainFrame) picked
    let credit := symbolicPlanQuote (cutRecords z.tree) sites
    let out ← theoryRun antichainSource 2 antichainFrame ⟨z.tree,0,credit⟩ (symbolicTickets 0 sites)
    pure (sites.map (fun S=>(S.o.sourcePath,S.o.targetPath,S.commands,cutRecords S.replacement)),
      [z.origins.length,cutRecords z.tree,targetCuts z.tree,credit,symbolicSiteCommands sites,out.epoch,out.credit,cutRecords out.root,targetCuts out.root],
      out.root.check 2 antichainFrame)
  | _,_=>none

/-- Concrete stale old-target negative control at the actual second
   post-descendant epoch; run the real TheoryEdit preflight for both the
   stale ticket and the accepted rebound ticket. -/
def nestedStaleEval : Option (List Nat × Bool × Bool) := do
  let z ← compileRawRoot nestedEigenCtx nestedEigenSource
  match hb : z.origins.find? (fun o=>o.sourcePath=[0,0]), ha : z.origins.find? (fun o=>o.sourcePath=[]) with
  | some b,some a=>
    let picked : List (ActualOrigin z) := [⟨b,List.mem_of_find?_eq_some hb⟩,⟨a,List.mem_of_find?_eq_some ha⟩]
    let bank ← initLiveBank (c:=nestedEigenCtx) (p:=nestedEigenSource) (C:=translate nestedEigenCtx nestedEigenSeq) picked
    match bank with
    | S::xs=>
      let R ← liveStep S xs
      let first ← theoryEdit nestedEigenSource 2 (translate nestedEigenCtx nestedEigenSeq) ⟨z.tree,0,R.recordQuote⟩ (R.site.ticket 0)
      match R.later with
      | T::ts=>
        let U ← liveStep T ts
        let stale : TheoryTicket := {U.site.ticket 1 with old:=a.target}
        let current := U.site.ticket 1
        let staleResult := theoryEdit nestedEigenSource 2 (translate nestedEigenCtx nestedEigenSeq) ⟨first.root,1,U.recordQuote⟩ stale
        let final ← theoryEdit nestedEigenSource 2 (translate nestedEigenCtx nestedEigenSeq) ⟨first.root,1,U.recordQuote⟩ current
        pure ([R.price,U.price,first.epoch,first.credit,final.epoch,final.credit,cutRecords final.root,targetCuts final.root],
          staleResult.isNone, final.root.check 2 (translate nestedEigenCtx nestedEigenSeq))
      | []=>none
    | []=>none
  | _,_=>none

#print axioms antichainAccepted
end LaverNestedTheoryKernel
open LaverNestedTheoryKernel

def main : IO Unit := do
  IO.println s!"antichain actual original source: {repr antichainEval}"
  IO.println s!"nested stale actual second epoch: {repr nestedStaleEval}"
