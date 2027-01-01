import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawHighInputPack
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFoldRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem collapseZeroGenericTerm : (collapseZero (g:=g) (Δ:=Δ) (Γ:=Γ)).term=.lam CN (rawWAbstract (rawZeroBody (.var 1))) := by
  unfold collapseZero wPackage wPackageTerm wAbstract rawWAbstract rawZeroBody intoWBody
  simp only [Tm.lam,Tm.gen,Tm.app,Tm.var,Tm.weakType,Tm.weak,Tm.rename,Term.ren,Term.tyRen,package_vec_raw,package_seed_raw]


#print axioms collapseZeroGenericTerm
end NativeLongAsk.IterativeCollapseTerms
