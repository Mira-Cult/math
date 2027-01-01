import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DummyChildSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

theorem generatedLeafHandlerSub (s : Nat→Term)
    (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (v' : Tm g Δ Γ' ValidTy) (c' : Tm g Δ Γ' BeforeTy)
    (hv : v.term.sub s=v'.term) (hc : c.term.sub s=c'.term) :
    (generatedLeafHandler v c).term.sub s=(generatedLeafHandler v' c').term := by
  unfold generatedLeafHandler
  simp only [Tm.lam,Term.sub]
  apply congrArg (Term.lam CN)
  apply nodePackageNaturality
  · simp only [Tm.weak,Tm.rename,termSubLift,hv]
  · simp only [Tm.weak,Tm.rename,termSubLift,hc]
  · rfl
  · simp only [rawJLeafTerm,Tm.var,Term.sub,Term.upSub,rawJLeafSub]
  · simp only [rawLSuccTerm,rawLSuccSub,rawLZeroTerm,rawLZeroSub]
  · exact dummyChildSub _


end NativeLongAsk.IterativeCollapseTerms
