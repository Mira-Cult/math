import OpenAggregatePrefixCanonical
import OpenAggregatePrefixLinear
import OpenTraversalBeforeBit
import OpenAggregateActualAccessibility

/-! Strict linearity of the actual numeric BH comparator, obtained
internally from the earlier-code order insertion theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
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
open FiniteOrderAnalysis.HenkinBHLinearity
noncomputable section
variable {B : Base}

theorem rootTraceIff {g n : Nat} {A : Q B→Prop} (h : Linear (fun a b : Q B=>lessM a b=O) A)
    {a b : Q B} (ha : GoodRoot g n A a) (hb : GoodRoot g n A b) :
    traceCmpM a b=O↔RelLess (traceValue a) (traceValue b) := by
  have aw:=rootRoster ha
  have bz:=rootRoster hb
  have p:=pairRanksExact (rootLocalOrder h aw bz) aw.1 bz.1
  have eqv:=flatPair p (rootFlat ha).1 (rootFlat hb).1 (rootFlat ha).2 (rootFlat hb).2
  unfold traceCmpM
  rw [flatPairModel,←beforeNonzero]
  exact eqv.2

def OldLegal (g n : Nat) (t a : Q B) := ActualLegal g n a∧a<t

theorem oldLegalSeen (g n : Nat) (t : Q B) : UnaryVisible B (OldLegal g n t) :=
  fun h a=>Form.conj (actualLegalSeen g n h a) (seenLt a (Term.fixed h t))

theorem goodOld {g n : Nat} {t a : Q B} (ha : ActualLegal g n a) (bound : a≤t) :
    GoodRoot g n (OldLegal g n t) a := by
  refine ⟨ha,fun i hi=>⟨actualSupportLegal ha ⟨i,hi,rfl⟩,?_⟩⟩
  exact lt_le_trans (actualSupportSize ha ⟨i,hi,rfl⟩) bound

theorem goodRootTrace {g n : Nat} {A : Q B→Prop} {a : Q B} (h : GoodRoot g n A a) :
    PrefixPoint A g n (traceValue a) :=
  flatPrefixPoint g n _ _ (rootFlat h).1 (rootRoster h) (rootFlat h).2

theorem actualTraceLocal (g n : Nat) (t : Q B) (ht : ActualLegal g n t)
    (old : Linear (fun a b : Q B=>lessM a b=O) (OldLegal g n t)) :
    (¬traceCmpM t t=O)∧
    (∀ a,ActualLegal g n a→a<t→(traceCmpM t a=O∨traceCmpM a t=O)∧¬(traceCmpM t a=O∧traceCmpM a t=O))∧
    ∀ a b,ActualLegal g n a→a<t→ActualLegal g n b→b<t→traceCmpM t a=O→traceCmpM a b=O→traceCmpM t b=O := by
  let gt := goodOld ht (le_refl _)
  have tl : Linear RelLess (PrefixPoint (OldLegal g n t) g n):=prefixLinear (oldLegalSeen g n t) old
  have tp:=goodRootTrace gt
  refine ⟨fun h=>tl.1 _ tp ((rootTraceIff old gt gt).mp h),?_,?_⟩
  · intro a ha lt
    have ga:=goodOld ha (lt_le lt)
    have ap:=goodRootTrace ga
    obtain ⟨tri,asymm⟩:=tl.2.1 _ _ tp ap
    refine ⟨?_,fun h=>asymm ⟨(rootTraceIff old gt ga).mp h.1,(rootTraceIff old ga gt).mp h.2⟩⟩
    rcases tri with h|e|h
    · exact .inl ((rootTraceIff old gt ga).mpr h)
    · exact False.elim ((not_le.mpr lt) (traceValueInject old gt ga e ▸ le_refl t))
    · exact .inr ((rootTraceIff old ga gt).mpr h)
  · intro a b ha la hb lb ta ab
    have ga:=goodOld ha (lt_le la)
    have gb:=goodOld hb (lt_le lb)
    exact (rootTraceIff old gt gb).mpr (tl.2.2 _ _ _ tp (goodRootTrace ga) (goodRootTrace gb)
      ((rootTraceIff old gt ga).mp ta) ((rootTraceIff old ga gb).mp ab))

def actualPresentation (g n : Nat) : Presentation B where
  legal := ActualLegal g n
  lt a b := lessM a b=O
  support := ActualSupport
  trace a b:=traceCmpM a b=O
  legalSeen:=actualLegalSeen g n
  ltSeen:=actualLessSeen
  supportLegal:=actualSupportLegal
  supportSize:=actualSupportSize
  compare := by
    intro a b ha hb
    have na:=((legalLocalModel g n a).mp ha).1
    have nb:=((legalLocalModel g n b).mp hb).1
    constructor
    · intro h
      rcases (compareLocalModel a b).mp h |>.2.2 with ⟨lt,all⟩|⟨i,hi,h⟩
      · exact .inl ⟨lt,fun _ ⟨j,hj,e⟩=>e ▸ all j hj⟩
      · exact .inr ⟨_,⟨i,hi,rfl⟩,h⟩
    · intro h
      apply (compareLocalModel a b).mpr
      refine ⟨na,nb,?_⟩
      rcases h with ⟨lt,all⟩|⟨y,⟨i,hi,rfl⟩,h⟩
      · exact .inl ⟨lt,fun i hi=>all _ ⟨i,hi,rfl⟩⟩
      · exact .inr ⟨i,hi,h⟩
  traceLocal:=actualTraceLocal g n

theorem actualLinear (g n : Nat) : Linear (fun a b : Q B=>lessM a b=O) (ActualLegal g n) :=
  (actualPresentation g n).linear

#print axioms actualLinear
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
