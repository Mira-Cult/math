import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawHighInputPack
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFoldRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem collapseNumGenericTerm : (collapseNum (g:=g) (Δ:=Δ) (Γ:=Γ)).term=.lam (.arr CN CollapseR) (.lam CN (rawWAbstract (rawNumBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))) := by
  unfold collapseNum wPackage wPackageTerm wAbstract rawWAbstract rawNumBody rawNumBranch intoWBody
  simp only [Tm.gen,Tm.lam,Tm.app,Tm.var,package_vec_raw,package_num_raw,package_extract_raw,Tm.weakType,Tm.weak,Tm.rename,Term.ren,Term.tyRen,wApply,rawWApplyAt,rawExtractAt,Tm.spec,castTerm]


#print axioms collapseNumGenericTerm
end NativeLongAsk.IterativeCollapseTerms
