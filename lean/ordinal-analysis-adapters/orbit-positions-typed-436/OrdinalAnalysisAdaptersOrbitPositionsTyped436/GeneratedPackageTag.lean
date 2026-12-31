import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageEvaluation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PackageFieldReductions
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedCoherence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- A concrete package record with its actual tag projection. Each
stored callback is already a value when the record receives its tag. -/
def TaggedPackage (a : Nat) (t : Term) : Prop := ∃ m,Value m ∧ Silent t (rawUPack m) ∧
    NumRep a (rawProject (MFields PL L) CN 11 m)

theorem TaggedPackage.prefix {a : Nat} {t u : Term} (h : Silent t u) (r : TaggedPackage a u) : TaggedPackage a t := by
  obtain ⟨m,hm,e,hr⟩:=r
  exact ⟨m,hm,silentTrans h e,hr⟩

theorem TaggedPackage.packed {a : Nat} {t : Term} (r : TaggedPackage a t) : PackedEvaluation t := by
  obtain ⟨m,hm,e,_⟩:=r
  exact ⟨m,hm,e⟩

theorem nodeFieldsRaw (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    ((nodeFields valid before tag root seed child).pack (PLG _ _) (LG _ _)).term =
      rawRecord (MFields PL L) ((nodeFields valid before tag root seed child).values.terms) :=
  rawRecordTerm _ _

theorem nodeFieldsEvaluated (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (ht : Value (tag.term.sub σ)) :
    EvalFields (((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ))
      (((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)) := by
  refine .cons (.refl _) ht (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.gen _ _)
    (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.gen _ _)
    (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.lam _ _) (.cons (.refl _) (.lam _ _) .nil)))))))))))

theorem nodePackageTaggedSub (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (a : Nat) (ht : NumRep a (tag.term.sub σ)) (hv : Value (tag.term.sub σ)) :
    TaggedPackage a ((nodePackage valid before tag root seed child).term.sub σ) := by
  rw [nodePackageRaw,rawUPackSub,nodeFieldsRaw,rawRecordSub]
  refine ⟨_,.gen _ _,.refl _,?_⟩
  apply numRepPrefix _ ht
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have hr := rawProjectEval (MFields PL L) CN 11 xs xs rfl (by decide)
    (nodeFieldsEvaluated valid before tag root seed child σ hv)
  exact hr

#print axioms nodePackageTaggedSub
end NativeLongAsk.IterativeCollapseTerms
