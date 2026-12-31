import FiniteOrderCollapsing.ClockNative
import OrdinalAnalysis.OperatorHistories
import OrdinalAnalysis.OperatorHigher

/-! The concrete clock-native decorated history dilator.
This imports the theory-neutral support and continuation lemmas and
instantiates their premises with the *actual* graded-clock history
predicate, not a separate assumed well-order. -/
namespace FiniteTrace.ClockNative

open OrdinalAnalysis
open Aperture.KB

theorem before_extend (w : List Nat) (a : Nat) :
    before (w++[a]) w = true := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [before,ih]

theorem valid_prefix (t : Aperture.Tree Nat) (p w : List Nat)
    (h : valid t (p++w) = true) : valid t p = true := by
  induction p generalizing t with
  | nil => cases t <;> rfl
  | cons a p ih =>
    cases t with
    | leaf => contradiction
    | node f => exact ih (f a) h

theorem digitStep_wf (t : Aperture.Tree Nat) :
    WellFounded (DecoratedHistory.digitStep (fun w => valid t w = true)) := by
  have hsub : Subrelation (DecoratedHistory.digitStep (fun w => valid t w = true)) (Aperture.KB.Pred t) := by
    rintro x y ⟨hv,⟨a,rfl⟩⟩
    exact ⟨hv,before_extend y a⟩
  constructor
  intro p
  constructor
  intro q hq
  exact Subrelation.accessible hsub (Aperture.KB.accessible t q hq.1)

def clockLanguage (g d : Nat) (w : List Nat) : Prop := accepted g d w = true

def clockHistoryFunctor (g d : Nat) : OrderFunctor :=
  DecoratedHistory.language (clockLanguage g d)

theorem clockLanguage_exact (g d : Nat) (w : List Nat) :
    clockLanguage g d w ↔ valid (Aperture.Graded.cap g d true) w = true := by
  unfold clockLanguage
  rw [accepted_exact]

theorem clockLanguage_prefix (g d : Nat) (p w : List Nat)
    (h : clockLanguage g d (p++w)) : clockLanguage g d p := by
  rw [clockLanguage_exact] at h ⊢
  exact valid_prefix _ _ _ h

theorem clockLanguage_wf (g d : Nat) :
    WellFounded (DecoratedHistory.digitStep (clockLanguage g d)) :=
  Subrelation.wf (fun {_q _p} h => ⟨(clockLanguage_exact _ _ _).mp h.1,h.2⟩)
    (digitStep_wf (Aperture.Graded.cap g d true))

def clockHistoryDilator (g d : Nat) :
    Capability.Operator.DilatorSpec (clockHistoryFunctor g d) :=
  DecoratedHistory.decoratedDilator _ (clockLanguage_prefix g d) (clockLanguage_wf g d)


/-- Fixed grade, all widths. Each block ends in one support-free point. -/
def clockOperator (g : Nat) : OrderFunctor :=
  (OrderFunctor.constant RelationalOrder.natural).binarySum
    (OrderFunctor.indexedSum RelationalOrder.natural (fun d =>
      (clockHistoryFunctor g d.down).binarySum
        (OrderFunctor.constant RelationalOrder.singleton)))

def clockOperatorDilator (g : Nat) : Capability.Operator.DilatorSpec (clockOperator g) :=
  (Capability.Operator.DilatorSpec.constant RelationalOrder.natural_wf).binarySum
    (Capability.Operator.DilatorSpec.indexedSum RelationalOrder.natural_wf
      (fun d => (clockHistoryDilator g d.down).binarySum
        (Capability.Operator.DilatorSpec.constant RelationalOrder.singleton_wf)))

/-- Fixed finite-grade cutoff, with exactly the widths 0 through n. -/
def fixedCutoff (g n : Nat) : OrderFunctor :=
  (OrderFunctor.constant RelationalOrder.natural).binarySum
    (OrderFunctor.indexedSum (RelationalOrder.finite (n+1)) (fun d =>
      (clockHistoryFunctor g d.down.val).binarySum
        (OrderFunctor.constant RelationalOrder.singleton)))

theorem finite_wf (n : Nat) : WellFounded (RelationalOrder.finite n).lt :=
  InvImage.wf (fun i : ULift (Fin n) => i.down.val) Nat.lt_wfRel.wf

def fixedCutoffDilator (g n : Nat) : Capability.Operator.DilatorSpec (fixedCutoff g n) :=
  (Capability.Operator.DilatorSpec.constant RelationalOrder.natural_wf).binarySum
    (Capability.Operator.DilatorSpec.indexedSum (finite_wf (n+1))
      (fun d => (clockHistoryDilator g d.down.val).binarySum
        (Capability.Operator.DilatorSpec.constant RelationalOrder.singleton_wf)))

/-- The master grade-width order uses grade+width first and grade second.
Each diagonal is a finite block, including grade zero. -/
def diagonalIndex : RelationalOrder :=
  RelationalOrder.indexedSum RelationalOrder.natural
    (fun n => RelationalOrder.finite (n.down+1))

theorem diagonalIndex_wf : WellFounded diagonalIndex.lt :=
  RelationalOrder.indexedSum_wf RelationalOrder.natural_wf
    (fun n => finite_wf (n.down+1))

def clockMaster : OrderFunctor :=
  (OrderFunctor.constant RelationalOrder.natural).binarySum
    (OrderFunctor.indexedSum diagonalIndex (fun i =>
      (clockHistoryFunctor i.2.down.val (i.1.down-i.2.down.val)).binarySum
        (OrderFunctor.constant RelationalOrder.singleton)))

def clockMasterDilator : Capability.Operator.DilatorSpec clockMaster :=
  (Capability.Operator.DilatorSpec.constant RelationalOrder.natural_wf).binarySum
    (Capability.Operator.DilatorSpec.indexedSum diagonalIndex_wf
      (fun i => (clockHistoryDilator i.2.down.val (i.1.down-i.2.down.val)).binarySum
        (Capability.Operator.DilatorSpec.constant RelationalOrder.singleton_wf)))


def diagonalCutoff (N : Nat) : RelationalOrder :=
  RelationalOrder.indexedSum (RelationalOrder.finite (N+1))
    (fun n => RelationalOrder.finite (n.down.val+1))

theorem diagonalCutoff_wf (N : Nat) : WellFounded (diagonalCutoff N).lt :=
  RelationalOrder.indexedSum_wf (finite_wf (N+1)) (fun n => finite_wf (n.down.val+1))

def masterCutoff (N : Nat) : OrderFunctor :=
  (OrderFunctor.constant RelationalOrder.natural).binarySum
    (OrderFunctor.indexedSum (diagonalCutoff N) (fun i =>
      (clockHistoryFunctor i.2.down.val (i.1.down.val-i.2.down.val)).binarySum
        (OrderFunctor.constant RelationalOrder.singleton)))

def masterCutoffDilator (N : Nat) : Capability.Operator.DilatorSpec (masterCutoff N) :=
  (Capability.Operator.DilatorSpec.constant RelationalOrder.natural_wf).binarySum
    (Capability.Operator.DilatorSpec.indexedSum (diagonalCutoff_wf N)
      (fun i => (clockHistoryDilator i.2.down.val (i.1.down.val-i.2.down.val)).binarySum
        (Capability.Operator.DilatorSpec.constant RelationalOrder.singleton_wf)))


/-- Actual second-type iterates rooted at the concrete clock operator:
at stage n the input dilator D has been composed on the left n times. -/
def clockHigherStage (g : Nat) : Nat → HigherOperator
  | 0 => HigherOperator.constant (clockOperator g)
  | n+1 => (clockHigherStage g n).composeInput

noncomputable def clockHigherStageSupport (g : Nat) (n : Nat) :
    Capability.Operator.PredilatorHigherSupport (clockHigherStage g n) :=
  match n with
  | 0 => Capability.Operator.PredilatorHigherSupport.constant _
  | n+1 => (clockHigherStageSupport g n).composeInput

theorem clockHigherStagePreservation (g : Nat) (n : Nat) :
    Capability.Operator.HigherWellOrderPreservation (clockHigherStage g n) := by
  induction n with
  | zero => exact Capability.Operator.HigherWellOrderPreservation.constant (clockOperatorDilator g)
  | succ n ih => exact ih.composeInput

def clockHigherOrbit (g : Nat) : HigherOperator :=
  HigherOperator.orbit 0 Nat.succ (clockHigherStage g)

noncomputable def clockHigherOrbitSupport (g : Nat) :
    Capability.Operator.PredilatorHigherSupport (clockHigherOrbit g) :=
  Capability.Operator.PredilatorHigherSupport.orbit (clockHigherStageSupport g)

theorem clockHigherOrbitPreservation (g : Nat) :
    Capability.Operator.HigherWellOrderPreservation (clockHigherOrbit g) :=
  Capability.Operator.HigherWellOrderPreservation.orbit (clockHigherStagePreservation g)

end FiniteTrace.ClockNative

#print axioms FiniteTrace.ClockNative.clockHistoryDilator

#print axioms FiniteTrace.ClockNative.clockOperatorDilator
#print axioms FiniteTrace.ClockNative.fixedCutoffDilator
#print axioms FiniteTrace.ClockNative.clockMasterDilator

#print axioms FiniteTrace.ClockNative.masterCutoffDilator

#print axioms FiniteTrace.ClockNative.clockHigherOrbitSupport
#print axioms FiniteTrace.ClockNative.clockHigherOrbitPreservation
