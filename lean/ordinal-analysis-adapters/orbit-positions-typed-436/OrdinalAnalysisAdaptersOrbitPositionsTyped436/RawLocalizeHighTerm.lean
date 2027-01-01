import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLocalizeHigh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {R : Ty}
theorem rawLocalizeHighTerm (u : Tm g Δ Γ U) (b : Tm g Δ Γ CN) (f : Tm g Δ Γ (.arr W R)) (hr : Graded g Δ R .star) :
    (localizeHigh u b f hr).term=rawLocalizeHigh R u.term b.term f.term := by
  unfold localizeHigh rawLocalizeHigh rawLocalizeBody rawWAbstract
  simp only [uUnpack,receiverAbs,Tm.gen,Tm.lam,Tm.app,Tm.spec,castTerm,rawPackCoordinateTerm,
    underHidden,wApply,plBank,rawProjectTerm,Abstract.rawBank,Tm.weak,Tm.rename,Tm.weakType,Tm.var,lexShift]
  rfl


#print axioms rawLocalizeHighTerm
end NativeLongAsk.IterativeCollapseTerms
