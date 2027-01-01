import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseZeroGeneric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseNumGeneric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseSuccGeneric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseHighGeneric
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

def rawCollapseFold (g : Nat) (a c : Term) : Term := apps (.spec a CollapseR)
  [.lam CN (rawWAbstract (rawZeroBody (.var 1))),
   .lam CollapseR (.lam CN (rawWAbstract (rawSuccBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))),
   .lam (.arr CN CollapseR) (.lam CN (rawWAbstract (rawNumBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))),
   rawCollapseHigh g c]

theorem collapseFoldTerm (a : Tm g Δ Γ L) (c : Tm g Δ Γ CTy) : (collapseFold a c).term=rawCollapseFold g a.term c.term := by
  unfold collapseFold rawCollapseFold
  rw [lFoldTerm]
  simp only [Values.terms,collapseZeroGenericTerm,collapseSuccGenericTerm,collapseNumGenericTerm,collapseHighTerm]

#print axioms collapseHighTerm
#print axioms collapseFoldTerm
end NativeLongAsk.IterativeCollapseTerms
