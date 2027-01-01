import OpenAggregateActualTrace
import FiniteOrderAnalysis.HenkinBHAccessibilityWeak

/-! Literal BH accessibility follows in each same-grade source model
from strict linearity of the actual comparator. The accessibility
argument uses the verified trace WOP, not host ordinal values. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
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
open FiniteOrderAnalysis.HenkinBHLinearity FiniteOrderAnalysis.HenkinBHAccessibilityWeak
noncomputable section
variable {B : Base}

def ActualLegal (g n : Nat) (a : Q B) := legalM g n a=O
def ActualOrder (g n : Nat) (a b : Q B) := ActualLegal g n a∧ActualLegal g n b∧lessM a b=O
def ActualSupport (a b : Q B) := ∃ i,i<ₚ Packed.Rows.width (argsM b)∧Packed.Rows.slot i (argsM b)=a

theorem actualLegalSeen (g n : Nat) : UnaryVisible B (ActualLegal g n) := by
  intro Y c a hr t
  exact same (termPRA1 (bhLegalPR g n) t) (Term.fixed hr O)

theorem actualLessSeen : BinaryVisible B (fun a b : Q B=>lessM a b=O) := by
  intro Y c a b hr ta tb
  exact same (termPRA2 bhComparePR ta tb) (Term.fixed hr O)

theorem actualOrderSeen (g n : Nat) : BinaryVisible B (ActualOrder g n) := by
  intro Y c a b hr ta tb
  exact Form.conj (actualLegalSeen g n hr ta) (Form.conj (actualLegalSeen g n hr tb) (actualLessSeen hr ta tb))

theorem argsVisible : VisibleMap B (argsM (M:=Q B)) := by
  intro Y c a hr t
  have h:=termPRA1 (nodeChildren (.proj 0)) t
  have e : (fun y=>at1 (nodeChildren (.proj 0)) (a y))=(fun y=>argsM (a y)) := funext fun y=>by rw [at1,argsEval,Equations.proj];rfl
  exact e ▸ h

theorem actualSupportSeen : BinaryVisible B ActualSupport := by
  intro Y c a b hr ta tb
  apply someQ
  have rich:=hr.next .nat
  let i:=Term.here B c
  let w:=argsVisible rich tb.old
  exact Form.conj ((seenLt i (widthVisible rich w)).iffOf fun _=>(praLtBridge _ _).symm) (same (slotVisible i w) ta.old)

theorem actualSupportLegal {g n : Nat} {a b : Q B} (h : ActualLegal g n a) (hs : ActualSupport b a) :
    ActualLegal g n b := by
  obtain ⟨i,hi,rfl⟩:=hs
  exact ((legalLocalModel g n a).mp h).2.2.2.2 i hi

theorem actualSupportSize {g n : Nat} {a b : Q B} (h : ActualLegal g n a) (hs : ActualSupport b a) : b<a := by
  obtain ⟨i,hi,rfl⟩:=hs
  exact (praLtBridge _ _).mp (nodeSlotLt ((legalLocalModel g n a).mp h).1 hi)

theorem actualTraceSeen : BinaryVisible B (fun a b : Q B=>traceCmpM a b=O) := by
  intro Y c a b hr ta tb
  -- This is the exact PR syntax of the published traceCmpM, not a new comparator.
  let pa := nodeLabel (.proj 0 : PR 2)
  let pb := nodeLabel (.proj 1 : PR 2)
  let wa := nodeChildren (.proj 0 : PR 2)
  let wb := nodeChildren (.proj 1 : PR 2)
  let four (p : PR 4) (a b c d : PR 2) : PR 2 := .comp p (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))))
  let ra := four (crossRankPR actualLessPR3) (one Packed.Rows.widthCode wa) wa wb .zero
  let rb := four (crossRankPR actualLessPR3) (one Packed.Rows.widthCode wb) wb wa .zero
  apply (same (termPRA2 (four flatLabelPairPR pa pb ra rb) ta tb) (Term.fixed hr O)).iffOf
  intro y
  unfold at2 four ra rb pa pb wa wb traceCmpM crossRanksM
  rw [fourCompModel,fourCompModel,fourCompModel]
  simp only [oneE,labelEval,argsEval,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Equations.zero]
  rfl

def actualGrammar (g n : Nat) (lin : Linear (fun a b : Q B=>lessM a b=O) (ActualLegal g n)) : Grammar B where
  legal:=ActualLegal g n
  order:=ActualOrder g n
  support:=ActualSupport
  traceBefore a b:=traceCmpM a b=O
  size a:=a
  legalSeen:=actualLegalSeen g n
  orderSeen:=actualOrderSeen g n
  supportSeen:=actualSupportSeen
  traceSeen:=actualTraceSeen
  sizeSeen := fun _ t=>t
  orderLegal h:=⟨h.1,h.2.1⟩
  supportLegal:=actualSupportLegal
  supportSize:=actualSupportSize
  compare := by
    intro a b h
    rcases (compareLocalModel a b).mp h.2.2 |>.2.2 with ⟨lt,all⟩|⟨i,hi,not⟩
    · apply Or.inl
      refine ⟨lt,?_⟩
      rintro y ⟨j,hj,rfl⟩
      exact ⟨actualSupportLegal h.1 ⟨j,hj,rfl⟩,h.2.1,all j hj⟩
    · apply Or.inr
      let y:=Packed.Rows.slot i (argsM b)
      have hy:ActualLegal g n y:=actualSupportLegal h.2.1 ⟨i,hi,rfl⟩
      refine ⟨y,⟨i,hi,rfl⟩,?_⟩
      rcases (lin.2.1 y a hy h.1).1 with lt|eq|lt
      · exact False.elim (not lt)
      · exact .inl eq.symm
      · exact .inr ⟨h.1,hy,lt⟩

theorem actualNoBad {g n : Nat} (M : Henkin (g+2))
    (lin : Linear (fun a b : Q (NativeQuery.GradeTypingBridge.modelBase M)=>lessM a b=O) (ActualLegal g n)) :
    NoBad (NativeQuery.GradeTypingBridge.modelBase M) (ActualOrder g n) := by
  let A (a : Q (NativeQuery.GradeTypingBridge.modelBase M)) := ActualLegal g n a∧FiniteOrderAnalysis.HenkinBHAccessibilityWeak.Good (ActualOrder g n) a
  have av : UnaryVisible _ A := fun h t=>Form.conj (actualLegalSeen g n h t) (goodVisible (actualOrderSeen g n) h t)
  have al : Linear (fun a b=>lessM a b=O) A := lin.mono (fun _ h=>h.1)
  have awf : NoBad _ (fun a b=>A a∧A b∧lessM a b=O) := by
    rintro ⟨C,⟨x,hx⟩,step⟩
    obtain ⟨y,hy,h⟩:=step x hx
    exact h.2.1.2 ⟨C,hx,fun a ha=>by
      obtain ⟨b,hb,hlt⟩:=step a ha
      exact ⟨b,hb,hlt.1.1,hlt.2.1.1,hlt.2.2⟩⟩
  apply (actualGrammar g n lin).noBadOfTrace
  apply NoBad.mono (actualTraceNoBad M A av al awf)
  rintro a b ⟨ha,hb,lt⟩
  exact ⟨⟨ha.1,fun i hi=>⟨actualSupportLegal ha.1 ⟨i,hi,rfl⟩,ha.2 _ ⟨i,hi,rfl⟩⟩⟩,
    ⟨hb.1,fun i hi=>⟨actualSupportLegal hb.1 ⟨i,hi,rfl⟩,hb.2 _ ⟨i,hi,rfl⟩⟩⟩,lt⟩

#print axioms actualNoBad
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
