import LaverNativeFiniteAcceptanceEval
import LaverNativeRawCutCountPatch
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
open LaverNativeFixedInduction LaverNativeDirectJob
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem antichainSourceCount : sourceCuts antichainSource=2 := by decide

theorem antichainInnerSites :
    getSource antichainSource [0,0,0]=some nestedEigenInner ∧
    getSource antichainSource [1,0,0]=some nestedEigenInner := by decide

/-- Actual original 19-node duplicated-syntax source supplies two distinct
   executable selected sites, verified by the already-general finite
   antichain theorem. No concrete numeric receipt equality is asserted. -/
theorem antichainCase_checked {z : RawBuilt} (h : compileRawRoot nestedEigenCtx antichainSource=some z) :
    ∃ (os : List (ActualOrigin z)), ∃ xs,
      os.map (fun o=>o.val.sourcePath)=[[0,0,0],[1,0,0]] ∧
      prepareSymbolicSites (c:=nestedEigenCtx) (p:=antichainSource) (C:=antichainFrame) os=some xs ∧
      xs.map (fun S=>S.o.sourcePath)=[[0,0,0],[1,0,0]] ∧
      ∃ out, ∃ hA : CutTree.audit 2 antichainFrame out=true,
        theoryRun antichainSource 2 antichainFrame ⟨z.tree,0,symbolicPlanQuote (cutRecords z.tree) xs⟩ (symbolicTickets 0 xs)=
          some ⟨out,(symbolicTickets 0 xs).length,0⟩ ∧ (trace (launch hA)).build.audit 2 antichainFrame=true := by
  obtain ⟨a,ha,hap,has,_,_⟩ := rawOriginAt h antichainAccepted [0,0,0] (by decide)
  obtain ⟨b,hb,hbp,hbs,_,_⟩ := rawOriginAt h antichainAccepted [1,0,0] (by decide)
  have hA := (Option.some.inj (antichainInnerSites.1.symm.trans has)).symm
  have hB := (Option.some.inj (antichainInnerSites.2.symm.trans hbs)).symm
  let os : List (ActualOrigin z) := [⟨a,ha⟩,⟨b,hb⟩]
  have he : ∀ o∈os, EigenSource o.val.source := by
    intro o ho
    rcases (by simpa [os] using ho : o=⟨a,ha⟩ ∨ o=⟨b,hb⟩) with rfl|rfl
    · change EigenSource a.source; rw [hA]; trivial
    · change EigenSource b.source; rw [hB]; trivial
  have hp : os.Pairwise (fun x y=>Separate x.val.sourcePath y.val.sourcePath) := by
    simp [os,List.pairwise_cons]
    rw [hap,hbp]
    exact .here (by decide)
  obtain ⟨xs,hxs,hm,out,hout,_,_,_,_,_,_,_,_,_,hrun,hcf⟩ := prepareRawSymbolicPaid
    (by decide : 1<nestedEigenCtx.length) h antichainAccepted os he hp
  have hpaths : xs.map (fun S=>S.o.sourcePath)=[[0,0,0],[1,0,0]] := by
    have hh := congrArg (List.map RawOrigin.sourcePath) hm
    simpa [os,List.map_map,Function.comp_def,hap,hbp] using hh
  exact ⟨os,xs,by simp [os,hap,hbp],hxs,hpaths,out,hout,hrun,hcf⟩

#print axioms antichainCase_checked
end LaverNestedTheoryKernel
