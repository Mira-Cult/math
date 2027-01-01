import OpenAggregatePrefixParity
import FiniteOrderAnalysis.HenkinBHLinearity
import FiniteOrderAnalysis.HenkinOrderConstructors

/-! The fixed-stage source WOP on the *actual* BH trace comparison,
conditionally on the supplied strict well-founded atom relation. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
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
local notation "L" => Aperture.PRA.lit
attribute [local irreducible] relabelAddressPR addressComparePR

def traceValue (a : Q B) := relabelM (addressM (labelM a)) (argsM a)

theorem flatPairModel (a b w z : Q B) :
    eval4M flatLabelPairPR a b w z=
      before (relabelM (addressM a) w) (relabelM (addressM b) z) := by
  unfold flatLabelPairPR eval4M before relabelM addressM
  simp only [twoE,oneE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,fE,gE,at2]
  rfl

theorem traceValueSeen : VisibleMap B traceValue := by
  intro Y a v h tv
  have lt := termPRA1 (nodeLabel (.proj 0)) tv
  have rt := termPRA1 (nodeChildren (.proj 0)) tv
  have e : (fun y=>at1 (nodeLabel (.proj 0)) (v y))=(fun y=>labelM (v y)) := funext fun y=>by rw [at1,labelEval,Equations.proj];rfl
  have f : (fun y=>at1 (nodeChildren (.proj 0)) (v y))=(fun y=>argsM (v y)) := funext fun y=>by rw [at1,argsEval,Equations.proj];rfl
  have tlabel := e ▸ lt
  have targs := f ▸ rt
  exact relabelVisible (termPRA1 first (termPRA1 second tlabel)) targs

def GoodRoot (g n : Nat) (A : Q B→Prop) (a : Q B) := legalM g n a=O∧
  ∀ i,i<ₚ Packed.Rows.width (argsM a)→A (Packed.Rows.slot i (argsM a))

theorem rootRoster {g n : Nat} {A : Q B→Prop} {a : Q B} (h : GoodRoot g n A a) : Roster A (argsM a) :=
  ⟨((legalLocalModel g n a).mp h.1).2.2.2.1,h.2⟩

theorem rootFlat {g n : Nat} {A : Q B→Prop} {a : Q B} (h : GoodRoot g n A a) :
    at1 (flatLabelPR g n) (labelM a)=O ∧ Packed.Rows.width (argsM a)=arityM (labelM a) :=
  ⟨((legalLocalModel g n a).mp h.1).2.1,((legalLocalModel g n a).mp h.1).2.2.1.symm⟩

theorem rootLocalOrder {A : Q B→Prop} (h : Linear (fun a b : Q B=>lessM a b=O) A)
    {w z : Q B} (hw : Roster A w) (hz : Roster A z) : LocalOrder w z := by
  have sub (a : Q B) : inUnion w z a→A a := by
    rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact hw.2 i hi
    · exact hz.2 i hi
  exact ⟨fun a ha=>h.1 a (sub a ha),fun a b c ha hb hc=>h.2.2 a b c (sub a ha) (sub b hb) (sub c hc),
    fun a b ha hb=>(h.2.1 a b (sub a ha) (sub b hb)).1⟩

theorem rootTraceForward {g n : Nat} {A : Q B→Prop} (h : Linear (fun a b : Q B=>lessM a b=O) A)
    {a b : Q B} (ha : GoodRoot g n A a) (hb : GoodRoot g n A b) (lt : traceCmpM a b=O) :
    RelLess (traceValue a) (traceValue b) := by
  have aw:=rootRoster ha
  have bz:=rootRoster hb
  have p:=pairRanksExact (rootLocalOrder h aw bz) aw.1 bz.1
  have eqv:=flatPair p (rootFlat ha).1 (rootFlat hb).1 (rootFlat ha).2 (rootFlat hb).2
  unfold traceCmpM at lt
  rw [flatPairModel] at lt
  exact eqv.2.mp (fun e=>Equations.nz _ (lt.symm.trans e))

theorem actualTraceNoBad {g n : Nat} (M : Henkin (g+2)) (A : Q (NativeQuery.GradeTypingBridge.modelBase M)→Prop)
    (av : UnaryVisible (NativeQuery.GradeTypingBridge.modelBase M) A)
    (lin : Linear (fun a b : Q (NativeQuery.GradeTypingBridge.modelBase M)=>lessM a b=O) A)
    (awf : NoBad (NativeQuery.GradeTypingBridge.modelBase M) (fun a b=>A a∧A b∧lessM a b=O)) :
    NoBad (NativeQuery.GradeTypingBridge.modelBase M) (fun a b=>
      GoodRoot g n A a∧GoodRoot g n A b∧traceCmpM a b=O) := by
  have atr : AtomTrans A := lin.2.2
  have air : AtomIrrefl A := lin.1
  apply noBadPullback traceValueSeen (relativePrefixNoBad M A av atr air awf)
  rintro a b ⟨ha,hb,lt⟩
  exact ⟨flatPrefixPoint g n _ _ (rootFlat ha).1 (rootRoster ha) (rootFlat ha).2,
    flatPrefixPoint g n _ _ (rootFlat hb).1 (rootRoster hb) (rootFlat hb).2,
    rootTraceForward lin ha hb lt⟩

#print axioms actualTraceNoBad
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
