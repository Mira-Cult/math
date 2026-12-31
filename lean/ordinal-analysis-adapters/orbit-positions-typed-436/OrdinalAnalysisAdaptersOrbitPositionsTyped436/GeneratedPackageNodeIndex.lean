import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def nodePayload (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) : Term := ((nodeFields valid before tag root seed child).pack (PLG _ _) (LG _ _)).term.sub σ

theorem nodePayloadIndex (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) (.arr CN J) 9 (nodePayload valid before tag root seed child σ))
      (rawIndexFn (valid.term.sub σ) (before.term.sub σ) (tag.term.sub σ) (root.term.sub σ) (child.term.sub σ)) := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have rr := rawProjectEval (MFields PL L) (.arr CN J) 9 xs xs rfl (by decide)
    (nodeFieldsEvaluated valid before tag root seed child σ hv)
  have rr' : Silent (rawProject (MFields PL L) (.arr CN J) 9 (rawRecord (MFields PL L) xs))
    ((nodeFields valid before tag root seed child).index.term.sub σ) := rr
  rw [nodeIndexTerm,rawIndexFnSub] at rr'
  exact rr'

theorem nodePayloadIndexRun (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ))
    (P : Nat→Nat) (R : Nat→Nat→Nat) (i j : Nat) (k : Term)
    (hp : MaskRep P (valid.term.sub σ)) (hr : CmpRep R (before.term.sub σ))
    (ha : NumRep i (tag.term.sub σ)) (hk : NumRep j k) :
    ∃ u,NumRep j u ∧ Value u ∧
      Silent (rawChildIndex (rawUPack (nodePayload valid before tag root seed child σ)) k)
        (if containsValue P R i j=0 then rawJLeaf (numeral 0) else if j=i then root.term.sub σ
          else rawChildIndex (.app (child.term.sub σ) u) u) := by
  obtain ⟨u,e,hu⟩:=hk
  refine ⟨u,⟨u,.refl _,hu⟩,hu.1,?_⟩
  refine silentTrans (rawChildIndexRead _ _ (nodeRawValue valid before tag root seed child σ)) ?_
  refine silentTrans (silentAppL (nodePayloadIndex valid before tag root seed child σ hv) k) ?_
  refine silentTrans (silentAppR e (.lam _ _)) ?_
  refine silentTrans (rawIndexFnApply _ _ _ _ _ u hu.1) ?_
  exact rawIndexAtRun _ _ _ _ _ u P R i j hp hr ha ⟨u,.refl _,hu⟩

#print axioms nodePayloadIndexRun
end NativeLongAsk.IterativeCollapseTerms
