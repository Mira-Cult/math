import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawHighInputPack
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFoldRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawCollapseHigh (g : Nat) (cmp : Term) : Term := .lam CN (.lam HighF (.lam CN (rawWAbstract
  (rawHighBody g (lexShift (((cmp.ren (·+1)).ren (·+1)).ren (·+1)))))))

theorem collapseHighTerm (cmp : Tm g Δ Γ CTy) : (collapseHigh cmp).term=rawCollapseHigh g cmp.term := by
  unfold collapseHigh rawCollapseHigh rawHighBody highRetain highRetainBody highDiagonal highDiagonalBody rawWAbstract wAbstract wPackage wPackageTerm intoWBody
  rw [highPackTemplateRaw]
  simp only [Tm.gen,Tm.lam,Tm.app,Tm.var,package_vec_raw,package_num_raw,package_extract_raw,package_high_raw,Tm.weakType,Tm.weak,Tm.rename,Term.ren,Term.tyRen,wApply,rawWApplyAt,rawExtractAt,Tm.spec,castTerm,cnIterTerm,weakenPrefix,termRen_comp,rawPackCoordinateTerm,lexShift]
  all_goals rfl

#print axioms collapseHighTerm
end NativeLongAsk.IterativeCollapseTerms
