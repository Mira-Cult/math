import OpenTraversalRelativeTrans

/-! Exponent word closure with the actual relative atom comparator,
rather than the original purely numerical address comparator. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinOrderConstructors
open FiniteOrderAnalysis.HenkinExponentOrder
noncomputable section
variable {B : Base}

theorem relLessSeen : BinaryVisible B RelLess := by
  intro Y a u v h tu tv
  exact (same (termPRA2 (relativeComparePR bhComparePR) tu tv) (Term.fixed h Z)).neg

structure RelativeExponentFamily (B : Base) where
  valid : Q B → Prop
  validSeen : UnaryVisible B valid
  headValid : Q B → Prop
  headSeen : UnaryVisible B headValid
  shape : ∀ a, valid a → a=expNil ∨
    ∃ i t, a=expCons i t ∧ headValid i ∧ valid t ∧
      (t=expNil ∨ ∃ j u, t=expCons j u ∧ headValid j ∧ (j=i ∨ RelLess j i))

def RelativeExponentFamily.headOrder (E : RelativeExponentFamily B) (a b : Q B) :=
  E.headValid a ∧ E.headValid b ∧ RelLess a b
def RelativeExponentFamily.order (E : RelativeExponentFamily B) (a b : Q B) :=
  E.valid a ∧ E.valid b ∧ RelLess a b

theorem RelativeExponentFamily.headOrderSeen (E : RelativeExponentFamily B) : BinaryVisible B E.headOrder :=
  fun h ta tb=>Form.conj (E.headSeen h ta) (Form.conj (E.headSeen h tb) (relLessSeen h ta tb))

theorem RelativeExponentFamily.validCons (E : RelativeExponentFamily B) {i t : Q B} (h : E.valid (expCons i t)) :
    E.headValid i ∧ E.valid t ∧
      (t=expNil ∨ ∃ j u, t=expCons j u ∧ E.headValid j ∧ (j=i ∨ RelLess j i)) := by
  rcases E.shape _ h with e|⟨j,u,e,hj,hu,hr⟩
  · exact (expNilNotCons i t e.symm).elim
  obtain ⟨rfl,rfl⟩ := expConsInject e
  exact ⟨hj,hu,hr⟩

def RelativeExponentFamily.word (E : RelativeExponentFamily B) : WordSpec B E.headOrder where
  good w := E.valid (expCode w)
  before y x := E.valid (expCode y) ∧ E.valid (expCode x) ∧ RelLess (expCode y) (expCode x)
  goodSeen h tx := E.validSeen h (expCodeVisible h tx)
  beforeSeen h ty tx := Form.conj (E.validSeen h (expCodeVisible h ty))
    (Form.conj (E.validSeen h (expCodeVisible h tx))
      (relLessSeen h (expCodeVisible h ty) (expCodeVisible h tx)))
  empty y h := relativeExpNilRight _ ((E.shape _ h.1).imp id (fun ⟨i,t,e,_,_,_⟩=>⟨i,t,e⟩)) (by rw [expCodeEmpty] at h; exact h.2.2)
  cons i y j x h := by
    rw [expCodePush,expCodePush] at h
    obtain ⟨hi,hy,_⟩ := E.validCons h.1
    obtain ⟨hj,hx,_⟩ := E.validCons h.2.1
    rcases (expConsRelLex _ _ _ _).mp h.2.2 with lt|⟨eq,lt⟩
    · exact Or.inl ⟨hi,hj,lt⟩
    · exact Or.inr ⟨eq,hy,hx,lt⟩
  nonincreasing i w h := by
    rw [expCodePush] at h
    obtain ⟨hi,ht,hr⟩ := E.validCons h
    refine ⟨ht,?_⟩
    intro hn
    rcases Numerics.word w with rfl|⟨j,u,rfl⟩
    · exact (hn rfl).elim
    rw [expCodePush] at hr
    rw [head_push]
    rcases hr with e|⟨j',u',e,hj,h⟩
    · exact (expNilNotCons j (expCode u) e.symm).elim
    obtain ⟨rfl,_⟩ := expConsInject e
    exact h.imp id (fun lt=>⟨hj,hi,lt⟩)

theorem RelativeExponentFamily.reconstruct (E : RelativeExponentFamily B) (a : Q B) (h : E.valid a) :
    expWord a≠Aperture.PRA.Z ∧ expCode (Aperture.PRA.P (expWord a))=a := by
  have vis : Predicate B (fun a=>E.valid a → expWord a≠Aperture.PRA.Z ∧
      expCode (Aperture.PRA.P (expWord a))=a) := by
    let hr := root.next .nat
    let x := Term.here B base
    exact Form.arr (E.validSeen hr x)
      (Form.conj (same (termPRA1 expWordPR x) (Term.fixed hr Aperture.PRA.Z)).neg
        (same (expCodeVisible hr (mapExpWordVisible hr x)) x))
  revert h
  apply strongQ vis
  intro a ih ha
  rcases E.shape a ha with rfl|⟨i,t,rfl,hi,ht,_⟩
  · rw [expWordNil]
    constructor
    · exact Aperture.PRA.Equations.nz _
    · rw [show Aperture.PRA.P (Aperture.PRA.O:Q B)=Aperture.PRA.Z from Aperture.PRA.predS _,praZero,expCodeEmpty]
  · have hlt : t < expCons i t := by
      apply (praLtBridge _ _).mp
      simpa only [expConsTail] using (childBounds (expConsNZ i t)).2.2
    obtain ⟨nz,e⟩ := ih t hlt ht
    rw [expWordCons _ _ nz,Aperture.PRA.predS,pushBridge,expCodePush,e]
    exact ⟨Aperture.PRA.Equations.nz _,rfl⟩

theorem RelativeExponentFamily.noBad (E : RelativeExponentFamily B) (h : NoBad B E.headOrder)
    (trans : ∀ a b c,E.headOrder a b→E.headOrder b c→E.headOrder a c)
    (asym : ∀ a b,E.headOrder a b→E.headOrder b a→False) : NoBad B E.order := by
  have wf := exponentNoBad E.word E.headOrderSeen h trans asym
  apply noBadPullback (f:=fun a : Q B=>Aperture.PRA.P (expWord a)) mapExpWordVisible wf
  intro y x e
  have ey := (E.reconstruct y e.1).2
  have ex := (E.reconstruct x e.2.1).2
  exact ⟨by simpa only [RelativeExponentFamily.word,ey] using e.1,
    by simpa only [RelativeExponentFamily.word,ex] using e.2.1,trivial,trivial,
    by simpa only [RelativeExponentFamily.word,ey,ex,RelativeExponentFamily.order] using e⟩


#print axioms RelativeExponentFamily.reconstruct
#print axioms RelativeExponentFamily.noBad
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
