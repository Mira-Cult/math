import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawNodeFoldSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLocalizeHighTerm
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem rawNodeFoldTerm (child : Tm g Δ Γ (.arr CN U)) : (nodeFold child).term=rawNodeFold child.term := by
  unfold nodeFold rawNodeFold rawNodeHighWrap localFoldArgs lams
  simp only [Tm.gen,Tm.lam,lFoldTerm,Values.terms,Tm.spec,castTerm,Tm.app,Tm.var,Tm.weak,Tm.rename,Tm.weakType,weakenPrefix,termRen_comp,rawLocalizeHighTerm]
  rfl


#print axioms rawNodeFoldTerm
end NativeLongAsk.IterativeCollapseTerms
