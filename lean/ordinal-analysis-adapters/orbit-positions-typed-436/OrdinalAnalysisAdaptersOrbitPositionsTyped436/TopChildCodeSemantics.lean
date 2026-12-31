import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchNumeric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PureCollapseIndex
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeTop
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code)
open OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawTowerStep (top : Term) : Term :=
  .lam CN (rawPrincipalTerm (top.ren (·+1)) (.var 0))
def rawTopChildCode (bottom top n : Term) : Term :=
  rawPrincipalTerm bottom (.app (.app (.spec n CN) (rawTowerStep top)) (NativeLongAsk.numeral 0))

theorem topChildCodeExact (bottom top n : Tm g Δ Γ CN) :
    (topChildCode bottom top n).term=rawTopChildCode bottom.term top.term n.term := by
  simp only [topChildCode,rawTopChildCode,rawPrincipalTypedExact,cnIterTerm,cnTerm,Tm.lam,rawTowerStep,Tm.var,Tm.weak,Tm.rename]

theorem rawTowerStepSub (top : Term) (f : Nat→Term) :
    (rawTowerStep top).sub f=rawTowerStep (top.sub f) := by
  simp only [rawTowerStep,Term.sub,rawPrincipalTermSub,termSubLift]
  rfl
theorem rawTopChildCodeSub (bottom top n : Term) (f : Nat→Term) :
    (rawTopChildCode bottom top n).sub f=rawTopChildCode (bottom.sub f) (top.sub f) (n.sub f) := by
  simp only [rawTopChildCode,rawPrincipalTermSub,Term.sub,rawTowerStepSub,canonicalNumeralSub]

theorem rawTowerStepApply (top v : Term) (hv : Value v) :
    Silent (.app (rawTowerStep top) v) (rawPrincipalTerm top v) := by
  have e:=silentBeta CN (rawPrincipalTerm (top.ren (·+1)) (.var 0)) hv
  unfold Term.plug at e
  simp only [rawPrincipalTermSub,termSubRen,termSubId,Term.sub] at e
  exact e

theorem rawTopChildCodeRep (I : Index) (bottom top n : Term) (k : Nat)
    (hb : NumRep I.bottom bottom) (ht : NumRep I.top top) (hn : NumRep k n) :
    NumRep (code (topChild I k)) (rawTopChildCode bottom top n) := by
  have iter : ∀ m,∃ v,ValueIteration (rawTowerStep top) m (NativeLongAsk.numeral 0) v ∧
      NumValue (code (tower I m)) v := by
    intro m
    induction m with
    | zero=>exact ⟨_,.zero _ (.gen _ _),canonicalNumValue 0⟩
    | succ m ih=>
      obtain ⟨u,hu,ru⟩:=ih
      obtain ⟨v,hv,rv⟩:=rawPrincipalRep top u I.top (tower I m) ht ⟨u,.refl _,ru⟩
      exact ⟨v,.succ hu (silentTrans (rawTowerStepApply top u ru.1) hv) rv.1,rv⟩
  obtain ⟨v,hv,rv⟩:=iter k
  have hi:NumRep (code (tower I k)) (.app (.app (.spec n CN) (rawTowerStep top)) (NativeLongAsk.numeral 0)):=
    ⟨v,numEliminate hn CN (.lam _ _) (.gen _ _) hv,rv⟩
  exact rawPrincipalRep bottom _ I.bottom (tower I k) hb hi

theorem topChildCodeRep (I : Index) (bottom top n : Tm g Δ Γ CN) (k : Nat)
    (hb : NumRep I.bottom bottom.term) (ht : NumRep I.top top.term) (hn : NumRep k n.term) :
    NumRep (code (topChild I k)) (topChildCode bottom top n).term := by
  rw [topChildCodeExact]
  exact rawTopChildCodeRep I _ _ _ _ hb ht hn

#print axioms topChildCodeRep
end NativeLongAsk.IterativeCollapseTerms
