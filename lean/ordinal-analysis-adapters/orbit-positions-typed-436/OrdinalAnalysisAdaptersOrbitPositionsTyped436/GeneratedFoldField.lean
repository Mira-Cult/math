import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualOccurrenceRoster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem nodeFoldField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) (foldType PL L) 4 (nodePayload valid before tag root seed child σ)) ((nodeFold child).term.sub σ) := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  exact rawProjectEval (MFields PL L) (foldType PL L) 4 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)

theorem NodeOrigin.foldField {a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child : Term}
    (h : NodeOrigin g a P R m child) : ∃ (Δ : List Kind) (Γ : List Ty) (f : Tm g Δ Γ ChildTy) (σ : Nat→Term), f.term.sub σ=child ∧
      Silent (rawProject (MFields PL L) (foldType PL L) 4 m) ((nodeFold f).term.sub σ) := by
  cases h with
  | intro v c a r s f σ hv ht hp hr=>exact ⟨_,_,f,σ,rfl,nodeFoldField v c a r s f σ hv⟩

#print axioms NodeOrigin.foldField
end NativeLongAsk.IterativeCollapseTerms
