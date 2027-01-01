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

theorem collapseSuccGenericTerm : (collapseSucc (g:=g) (Δ:=Δ) (Γ:=Γ)).term=.lam CollapseR (.lam CN (rawWAbstract (rawSuccBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))) := by
  unfold collapseSucc wPackage wPackageTerm wAbstract rawWAbstract rawSuccBody rawSuccBranch rawCollapseRepeatAt rawCollapseRepeatStep intoWBody
  simp only [Tm.gen,Tm.lam,Tm.app,Tm.var,package_vec_raw,package_num_raw,package_extract_raw,package_add_raw,package_zero_raw,Tm.weakType,Tm.weak,Tm.rename,Term.ren,Term.tyRen,wApply,rawWApplyAt,rawExtractAt,Tm.spec,castTerm,cnIterTerm,cnSuccTerm,weakenPrefix,termRen_comp]
  all_goals rfl


#print axioms collapseSuccGenericTerm
end NativeLongAsk.IterativeCollapseTerms
