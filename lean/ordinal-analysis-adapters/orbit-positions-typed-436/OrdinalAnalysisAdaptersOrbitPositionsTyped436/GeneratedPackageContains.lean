import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageTagRead
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericUtilitiesSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawContainsAt (v c a b : Term) : Term := rawChooseLazy CN (.app v b) (numeral 0)
    (rawChooseLazy CN (rawEqZero b a) (numeral 1) (.app (.app c b) a))
def rawContainsFn (v c a : Term) : Term := .lam CN (rawContainsAt (v.ren (·+1)) (c.ren (·+1)) (a.ren (·+1)) (.var 0))

theorem rawContainsAtSub (v c a b : Term) (σ : Nat→Term) : (rawContainsAt v c a b).sub σ=
    rawContainsAt (v.sub σ) (c.sub σ) (a.sub σ) (b.sub σ) := by
  unfold rawContainsAt
  simp only [rawChooseSub,rawEqZeroSub,Term.sub,canonicalNumeralSub]

theorem rawContainsFnSub (v c a : Term) (σ : Nat→Term) : (rawContainsFn v c a).sub σ=
    rawContainsFn (v.sub σ) (c.sub σ) (a.sub σ) := by
  unfold rawContainsFn
  simp only [Term.sub,rawContainsAtSub,termSubLift,Term.upSub]

theorem rawContainsFnApply (v c a b : Term) (hb : Value b) :
    Silent (.app (rawContainsFn v c a) b) (rawContainsAt v c a b) := by
  unfold rawContainsFn
  have e:=silentBeta CN (rawContainsAt (v.ren (·+1)) (c.ren (·+1)) (a.ren (·+1)) (.var 0)) hb
  unfold Term.plug at e
  simp only [rawContainsAtSub,termSubRen,termSubId,Term.sub] at e
  exact e

def containsValue (v : Nat→Nat) (c : Nat→Nat→Nat) (a b : Nat) : Nat :=
    if v b=0 then 0 else if b=a then 1 else c b a

theorem rawContainsAtRep (v c a b : Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (i j : Nat)
    (hv : MaskRep P v) (hc : CmpRep R c) (ha : NumRep i a) (hb : NumRep j b) :
    NumRep (containsValue P R i j) (rawContainsAt v c a b) := by
  unfold rawContainsAt containsValue
  apply numRepPrefix (rawChooseLazyRun CN _ _ _ (hv j b hb))
  by_cases h : P j=0
  · simp only [h,ite_true]; exact canonicalNumRep 0
  · simp only [h,ite_false]
    have eq:=rawEqZeroRep b a hb ha
    by_cases he : j=i
    · simp only [he,ite_true] at eq ⊢
      exact numRepPrefix (rawChooseLazyRun CN _ _ _ eq) (canonicalNumRep 1)
    · simp only [he,ite_false] at eq ⊢
      exact numRepPrefix (rawChooseLazyRun CN _ _ _ eq) (hc j i b a hb ha)

theorem rawContainsFnRep (v c a : Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (i : Nat)
    (hv : MaskRep P v) (hc : CmpRep R c) (ha : NumRep i a) :
    MaskRep (containsValue P R i) (rawContainsFn v c a) := by
  intro j b hb
  obtain ⟨w,e,hw⟩:=hb
  exact numRepPrefix (silentTrans (silentAppR e (.lam _ _)) (rawContainsFnApply v c a w hw.1))
    (rawContainsAtRep v c a w P R i j hv hc ha ⟨w,.refl _,hw⟩)

theorem nodeContainsTerm (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    (nodeFields valid before tag root seed child).contains.term = rawContainsFn valid.term before.term tag.term := rfl

#print axioms rawContainsFnRep
#print axioms nodeContainsTerm
end NativeLongAsk.IterativeCollapseTerms
