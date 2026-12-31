import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CourseTableSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeChurchBuilders (PairType)
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}

/-- Course-of-values correctness only at structurally admissible keys.
Suspended invalid entries need no answer representation, nor do they
execute during table construction. -/
def PartialLookupRep {X : Type} (R : X→Term→Prop) (valid : Nat→Prop)
    (f : Nat→X) (k : Nat) (t : Term) : Prop :=
  (∃ v,Silent t v ∧ Value v) ∧ ∀ i, i<k → valid i → ∀ x, NumRep i x → AnswerRep R (f i) (.app t x)

theorem partialLookupPrefix {X : Type} {R : X→Term→Prop} {valid : Nat→Prop}
    {f : Nat→X} {k : Nat} {t u : Term} (h : Silent t u) (r : PartialLookupRep R valid f k u) :
    PartialLookupRep R valid f k t := by
  obtain ⟨v,hv,vv⟩:=r.1
  refine ⟨⟨v,silentTrans h hv,vv⟩,?_⟩
  intro i hi vi x hx
  exact answerPrefix (silentAppL h x) (r.2 i hi vi x hx)

theorem answerAfter {X : Type} {R : X→Term→Prop} {x : X} {t u : Term}
    (h : Silent t u) (r : AnswerRep R x t) : AnswerRep R x u := by
  obtain ⟨v,hv,vv,hr⟩:=r
  exact ⟨v,silentCancel h hv vv,vv,hr⟩

theorem partialLookupAfter {X : Type} {R : X→Term→Prop} {valid : Nat→Prop}
    {f : Nat→X} {k : Nat} {t u : Term} (h : Silent t u) (r : PartialLookupRep R valid f k t) :
    PartialLookupRep R valid f k u := by
  obtain ⟨v,hv,vv⟩:=r.1
  refine ⟨⟨v,silentCancel h hv vv,vv⟩,?_⟩
  intro i hi vi x hx
  exact answerAfter (silentAppL h x) (r.2 i hi vi x hx)

theorem rawCourseLookupRunPartial {X : Type} {R : X→Term→Prop} {valid : Nat→Prop} {f : Nat→X}
    (A : Ty) (step n old : Term) (i : Nat) (ni : NumRep i n) (r : PartialLookupRep R valid f i old)
    (hn : valid i → AnswerRep R (f i) (.app (.app step n) old)) :
    PartialLookupRep R valid f (i+1) (rawCourseLookup A step n old) := by
  refine ⟨⟨_,.refl _,.lam _ _⟩,?_⟩
  intro j hj vj x hx
  obtain ⟨v,hv,vr⟩:=hx
  have ex : Silent (.app (rawCourseLookup A step n old) v)
      (rawChooseLazy A (rawEqZero v n) (.app (.app step n) old) (.app old v)) := by
    have e:=silentBeta CN (rawChooseLazy A (rawEqZero (.var 0) (n.ren (·+1)))
      (.app (.app (step.ren (·+1)) (n.ren (·+1))) (old.ren (·+1)))
      (.app (old.ren (·+1)) (.var 0))) vr.1
    unfold Term.plug at e
    simp only [rawChooseSub,rawEqZeroSub,Term.sub,termSubRen,termSubId] at e
    exact e
  have xv : NumRep j v := ⟨v,.refl _,vr⟩
  have hchoose:=rawChooseLazyRun A (rawEqZero v n) (.app (.app step n) old) (.app old v)
    (rawEqZeroRep v n xv ni)
  refine answerPrefix (silentAppR hv (.lam _ _)) (answerPrefix ex ?_)
  by_cases eq:j=i
  · subst j
    simp at hchoose
    exact answerPrefix hchoose (hn vj)
  · simp [eq] at hchoose
    exact answerPrefix hchoose (r.2 j (by omega) vj v xv)

def PartialCourseState {X : Type} (R : X→Term→Prop) (valid : Nat→Prop) (A : Ty)
    (i : Nat) (f : Nat→X) (p : Term) : Prop :=
  Value p ∧ NumRep i (pairFstTerm CN (.arr CN A) p) ∧ PartialLookupRep R valid f i (pairSndTerm CN (.arr CN A) p)

theorem partialCourseStateMk {X : Type} {R : X→Term→Prop} {valid : Nat→Prop} {f : Nat→X}
    (A : Ty) (n old : Term) (i : Nat) (hn : NumRep i n) (ho : PartialLookupRep R valid f i old)
    (vn : Value n) (vo : Value old) :
    PartialCourseState R valid A i f (rawPair CN (.arr CN A) n old) := by
  refine ⟨.gen _ _,?_,?_⟩
  · have h := rawPairUnroll CN (.arr CN A) n old CN
      (f:=.lam CN (.lam (.arr CN A) (.var 1))) (.lam _ _)
    exact numRepPrefix (silentTrans h (selectFst (.refl _) vn (.refl _) vo)) hn
  · have h := rawPairUnroll CN (.arr CN A) n old (.arr CN A)
      (f:=.lam CN (.lam (.arr CN A) (.var 0))) (.lam _ _)
    exact partialLookupPrefix (silentTrans h (selectSnd (.refl _) vn (.refl _) vo)) ho

theorem partialCourseIteration {X : Type} {R : X→Term→Prop} {valid : Nat→Prop} {f : Nat→X}
    (A : Ty) (init step : Term)
    (hstep : ∀ i n old, valid i → NumRep i n → PartialLookupRep R valid f i old →
      AnswerRep R (f i) (.app (.app step n) old)) :
    ∀ k, ∃ p, ValueIteration (rawCourseStep A step) k
      (rawPair CN (.arr CN A) (NativeLongAsk.numeral 0) (.lam CN (init.ren (·+1)))) p ∧
      PartialCourseState R valid A k f p := by
  intro k
  induction k with
  | zero=>
    refine ⟨_,.zero _ (.gen _ _),partialCourseStateMk A _ _ 0 (canonicalNumRep 0) ?_ (.gen _ _) (.lam _ _)⟩
    refine ⟨⟨_,.refl _,.lam _ _⟩,?_⟩
    intro i h
    omega
  | succ k ih=>
    obtain ⟨p,hp,h⟩:=ih
    let n:=pairFstTerm CN (.arr CN A) p
    let old:=pairSndTerm CN (.arr CN A) p
    let q:=rawPair CN (.arr CN A) (rawSucc n) (rawCourseLookup A step n old)
    refine ⟨q,.succ hp (rawCourseStepApply A step p h.1) (.gen _ _),?_⟩
    exact partialCourseStateMk A _ _ (k+1) (rawSuccRep n h.2.1)
      (rawCourseLookupRunPartial A step n old k h.2.1 h.2.2 (fun vk=>hstep k n old vk h.2.1 h.2.2)) (.gen _ _) (.lam _ _)

theorem courseAtAdmissibleRep {X : Type} {R : X→Term→Prop} {valid : Nat→Prop} {f : Nat→X}
    (init : Tm g Δ Γ A) (step : Tm g Δ Γ (arrows [CN,.arr CN A] A))
    (n : Tm g Δ Γ CN) (ha : Graded g Δ A .star) (k : Nat) (hn : NumRep k n.term) (vk : valid k)
    (hstep : ∀ i c old, valid i → NumRep i c → PartialLookupRep R valid f i old →
      AnswerRep R (f i) (.app (.app step.term c) old)) :
    AnswerRep R (f k) (courseAt init step n ha).term := by
  rw [courseAtTerm]
  obtain ⟨p,hp,h⟩:=partialCourseIteration A init.term step.term hstep (k+1)
  have e:=numEliminate (rawSuccRep n.term hn) (PairType CN (.arr CN A)) (.lam _ _) (.gen _ _) hp
  have ep : Silent (pairSndTerm CN (.arr CN A) _) (pairSndTerm CN (.arr CN A) p) :=
    silentAppL (silentSpec e _) _
  exact answerPrefix (silentAppL ep n.term) (h.2.2.2 k (by omega) vk n.term hn)

#print axioms courseAtAdmissibleRep
end NativeLongAsk.IterativeCollapseTerms
