import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedLimitSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

theorem generatedPackageSub (s : Nat→Term) (t : Tm g Δ Γ J) (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (t' : Tm g Δ Γ' J) (v' : Tm g Δ Γ' ValidTy) (c' : Tm g Δ Γ' BeforeTy)
    (ht : t.term.sub s=t'.term) (hv : v.term.sub s=v'.term) (hc : c.term.sub s=c'.term) :
    (generatedPackage t v c).term.sub s=(generatedPackage t' v' c').term := by
  simp only [generatedPackageHandlers,appsSub,Term.sub,List.map_cons,List.map_nil,ht,
    generatedLeafHandlerSub s v c v' c' hv hc,generatedSuccHandlerSub s v c v' c' hv hc,
    generatedLimitHandlerSub s v c v' c' hv hc]

#print axioms generatedPackageSub
end NativeLongAsk.IterativeCollapseTerms
