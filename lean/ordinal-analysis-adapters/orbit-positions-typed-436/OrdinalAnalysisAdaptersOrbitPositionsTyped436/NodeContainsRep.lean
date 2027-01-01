import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeOrigin
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageContainsAnswer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
variable {g : Nat}

theorem NodeOrigin.containsRep {a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child : Term}
    (h : NodeOrigin g a P R m child) : MaskRep (containsValue P R a) (rawProject (MFields PL L) ValidTy 10 m) := by
  cases h with
  | intro valid before tag root seed child σ hv ht hp hr=>
    unfold nodePayload
    rw [nodeFieldsRaw,rawRecordSub]
    let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
    have e:=rawProjectEval (MFields PL L) ValidTy 10 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)
    change Silent _ ((nodeFields valid before tag root seed child).contains.term.sub σ) at e
    apply maskRepPrefix e
    rw [nodeContainsTerm,rawContainsFnSub]
    exact rawContainsFnRep _ _ _ P R a hp hr ht

#print axioms NodeOrigin.containsRep
end NativeLongAsk.IterativeCollapseTerms
