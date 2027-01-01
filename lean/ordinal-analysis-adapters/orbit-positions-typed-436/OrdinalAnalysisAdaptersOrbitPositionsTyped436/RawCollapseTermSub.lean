import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseFoldSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLiftSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed

theorem rawCollapseHighSub (g : Nat) (c : Term) (s : Nat→Term) :
    (rawCollapseHigh g c).sub s = rawCollapseHigh g (c.sub s) := by
  unfold rawCollapseHigh rawWAbstract
  simp only [rawHighBodyExact,Term.sub,rawHighAtSub,highPackTemplateRaw,rawPackCoordinateSub]
  have h : (lexShift (((c.ren (·+1)).ren (·+1)).ren (·+1))).sub
      (Term.upSub (fun i=>((Term.upSub (Term.upSub (Term.upSub s)) i).tyRen (·+1)).tyRen (·+1))) =
      lexShift ((((c.sub s).ren (·+1)).ren (·+1)).ren (·+1)) := by
    unfold lexShift
    rw [termSubLift,←termTyRenSub,←termTyRenSub,termSubLift,termSubLift,termSubLift]
  rw [h]
  rfl

theorem rawCollapseFoldSub (g : Nat) (a c : Term) (s : Nat→Term) :
    (rawCollapseFold g a c).sub s=rawCollapseFold g (a.sub s) (c.sub s) := by
  unfold rawCollapseFold
  rw [←collapseZeroRaw g,←collapseSuccRaw g,←collapseNumRaw g]
  simp only [appsSub,Term.sub,List.map_cons,List.map_nil,closedTmSub,rawCollapseHighSub]

#print axioms rawCollapseHighSub
#print axioms rawCollapseFoldSub
end NativeLongAsk.IterativeCollapseTerms
