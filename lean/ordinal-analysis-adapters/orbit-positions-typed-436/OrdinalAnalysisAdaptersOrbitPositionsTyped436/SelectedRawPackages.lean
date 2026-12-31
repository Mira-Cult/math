import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedExistentials
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DescriptorSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackage
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

/-- Raw existential package at the concrete hidden types. This is a
literal genotype of the original U introduction, not a semantic cast. -/
def rawUPack (m : Term) : Term := .gen .star (.lam (receiver (.var 0))
    (.app (.spec (.spec (.var 0) (PL.ren (·+1))) (L.ren (·+1))) ((m.tyRen (·+1)).ren (·+1))))

theorem rawUPackTerm {g : Nat} {Δ : List Kind} {Γ : List Ty} (m : Tm g Δ Γ (M PL L)) :
    (uPack m (PLG _ _) (LG _ _)).term=rawUPack m.term := uPackTerm _ _ _

theorem rawUPackValue (m : Term) : Value (rawUPack m) := .gen _ _

theorem rawUPackSub (m : Term) (σ : Nat→Term) : (rawUPack m).sub σ=rawUPack (m.sub σ) := by
  unfold rawUPack
  simp only [Term.sub,Term.upSub,termSubRen]
  rw [termTyRenSub,termRenSub]

/-- Exact selected elimination of a raw concrete U package. The record
is passed as the pending argument to the actual lexical receiver. -/
theorem rawUUnpackSilent (m k : Term) (R : Ty) (hk : Value k) :
    Silent (.app (.spec (rawUPack m) R) k) (.app (.spec (.spec k PL) L) m) := by
  unfold rawUPack
  refine silentTrans (silentAppL (silentTypeBeta .star _ R) k) ?_
  unfold Term.tyPlug
  simp only [Term.tySub,termTySubTermRen,termTySubRen,termTySubId]
  refine silentTrans (silentBeta _ _ hk) ?_
  unfold Term.plug
  simp only [Term.sub,termSubRen,termSubId]
  have hp := Ty.plug_lift PL R
  have ha := Ty.plug_lift L R
  unfold Ty.plug at hp ha
  rw [hp,ha]
  exact .refl _

theorem rawUReceiveSilent (m b : Term) (R : Ty) (hm : Value m) :
    Silent (.app (.spec (rawUPack m) R) (.gen .star (.gen .star (.lam (M (.var 1) (.var 0)) b))))
      (hiddenBody b PL L m) :=
  silentTrans (rawUUnpackSilent m _ R (.gen _ _)) (lexicalSilent b PL L m hm)

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem nodePackageRaw (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    (nodePackage valid before tag root seed child).term =
      rawUPack ((nodeFields valid before tag root seed child).pack (PLG _ _) (LG _ _)).term :=
  rawUPackTerm _

theorem nodeRawValue (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) : Value (((nodeFields valid before tag root seed child).pack (PLG _ _) (LG _ _)).term.sub σ) :=
  .gen _ _

/-- Every substituted lexical node introduction packs the concrete
actual 12-field record, before any of its callbacks are evaluated. -/
theorem nodePackageSub (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) : ∃ m,Value m ∧ (nodePackage valid before tag root seed child).term.sub σ=rawUPack m := by
  rw [nodePackageRaw,rawUPackSub]
  exact ⟨_,nodeRawValue valid before tag root seed child σ,rfl⟩

#print axioms nodePackageSub

#print axioms rawUReceiveSilent

#print axioms rawUPackTerm
#print axioms rawUPackSub
end NativeLongAsk.IterativeCollapseTerms
