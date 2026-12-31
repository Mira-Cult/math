import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PartialCourseTables
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeChurchBuilders (PairType)
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes

def rawCourseAt (A : Ty) (init step n : Term) : Term :=
  .app (pairSndTerm CN (.arr CN A) (.app (.app (.spec (rawSucc n) (PairType CN (.arr CN A)))
    (rawCourseStep A step)) (rawPair CN (.arr CN A) (NativeLongAsk.numeral 0)
      (.lam CN (init.ren (·+1)))))) n

theorem rawCourseAtExact {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}
    (init : Tm g Δ Γ A) (step : Tm g Δ Γ (arrows [CN,.arr CN A] A))
    (n : Tm g Δ Γ CN) (ha : Graded g Δ A .star) :
    (courseAt init step n ha).term=rawCourseAt A init.term step.term n.term :=
  courseAtTerm init step n ha

theorem rawCourseStepSub (A : Ty) (step : Term) (f : Nat→Term) :
    (rawCourseStep A step).sub f=rawCourseStep A (step.sub f) := by
  simp only [rawCourseStep,Term.sub,rawPairSub,rawSuccSub,pairFstSub,pairSndSub,
    rawCourseLookupSub,termSubLift]
  rfl

theorem rawCourseAtSub (A : Ty) (init step n : Term) (f : Nat→Term) :
    (rawCourseAt A init step n).sub f=rawCourseAt A (init.sub f) (step.sub f) (n.sub f) := by
  simp only [rawCourseAt,Term.sub,pairSndSub,rawSuccSub,rawCourseStepSub,rawPairSub,
    canonicalNumeralSub,termSubLift]

theorem rawCourseAtAdmissibleRep {X : Type} {R : X→Term→Prop} {valid : Nat→Prop} {f : Nat→X}
    (A : Ty) (init step n : Term) (k : Nat) (hn : NumRep k n) (vk : valid k)
    (hstep : ∀ i c old, valid i→NumRep i c→PartialLookupRep R valid f i old→AnswerRep R (f i) (.app (.app step c) old)) :
    AnswerRep R (f k) (rawCourseAt A init step n) := by
  obtain ⟨p,hp,h⟩:=partialCourseIteration A init step hstep (k+1)
  have e:=numEliminate (rawSuccRep n hn) (PairType CN (.arr CN A)) (.lam _ _) (.gen _ _) hp
  have ep : Silent (pairSndTerm CN (.arr CN A) _) (pairSndTerm CN (.arr CN A) p) :=
    silentAppL (silentSpec e _) _
  exact answerPrefix (silentAppL ep n) (h.2.2.2 k (by omega) vk n hn)

#print axioms rawCourseAtAdmissibleRep
end NativeLongAsk.IterativeCollapseTerms
