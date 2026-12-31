import OrdinalAnalysisAdaptersBuchholzMathlib436.UDilatorTail
import OrdinalAnalysis.OperatorHistories
import FiniteOrderCollapsing.ClockNativeOperators
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace OrdinalAnalysis.BuchholzTail
open Ordinal Set
open ClassicalBuchholz.URemainder OrdinalAnalysis.CountableCollapse
open scoped Ordinal Cardinal

theorem constantCountable (A : RelationalOrder.{0}) (h : Countable A.Carrier) :
    CountablePreservation (OrderFunctor.constant A) := fun _ _=>h

theorem indexedCountable (I : RelationalOrder.{0}) (hI : Countable I.Carrier)
    (F : I.Carrier→OrderFunctor.{0}) (hF : ∀ i,CountablePreservation (F i)) :
    CountablePreservation (OrderFunctor.indexedSum I F) := by
  intro A hA
  letI := hI
  letI : ∀ i, Countable ((F i).obj A).Carrier := fun i=>hF i A hA
  change Countable (PSigma (fun i : I.Carrier=>(F i).obj A |>.Carrier))
  infer_instance

theorem binaryCountable {F G : OrderFunctor.{0}} (hF : CountablePreservation F) (hG : CountablePreservation G) :
    CountablePreservation (F.binarySum G) := by
  apply indexedCountable
  · change Countable (ULift Bool)
    infer_instance
  · intro i
    cases h : i.down <;> simp [hF,hG]

theorem decoratedCountable (P : List Nat→Prop) : CountablePreservation (DecoratedHistory.language P) := by
  intro A hA
  letI := hA
  have hAlphabet : Countable (DecoratedHistory.Alphabet A) := by
    change Countable {l : List A.Carrier // List.Pairwise A.lt l}
    infer_instance
  letI := hAlphabet
  change Countable {w : List (DecoratedHistory.Alphabet A) // P (DecoratedHistory.digits w)}
  infer_instance

theorem naturalCountable : Countable RelationalOrder.natural.{0}.Carrier := by
  change Countable (ULift Nat)
  infer_instance

theorem singletonCountable : Countable RelationalOrder.singleton.{0}.Carrier := by
  change Countable (ULift Unit)
  infer_instance

theorem finiteCountable (n : Nat) : Countable (RelationalOrder.finite.{0} n).Carrier := by
  change Countable (ULift (Fin n))
  infer_instance

open FiniteTrace.ClockNative

theorem clockHistoryCountable (g d : Nat) : CountablePreservation (clockHistoryFunctor g d) :=
  decoratedCountable _

theorem clockCountable (g : Nat) : CountablePreservation (clockOperator g) :=
  binaryCountable (constantCountable _ naturalCountable)
    (indexedCountable _ naturalCountable _ (fun d=>
      binaryCountable (clockHistoryCountable g d.down) (constantCountable _ singletonCountable)))

theorem clockCutoffCountable (g n : Nat) : CountablePreservation (fixedCutoff g n) :=
  binaryCountable (constantCountable _ naturalCountable)
    (indexedCountable _ (finiteCountable _) _ (fun d=>
      binaryCountable (clockHistoryCountable g d.down.val) (constantCountable _ singletonCountable)))

theorem diagonalIndexCountable : Countable diagonalIndex.{0}.Carrier := by
  letI := naturalCountable
  letI : ∀ i : RelationalOrder.natural.{0}.Carrier, Countable (RelationalOrder.finite.{0} (i.down+1)).Carrier :=
    fun i=>finiteCountable _
  change Countable (PSigma fun i : RelationalOrder.natural.{0}.Carrier=>(RelationalOrder.finite.{0} (i.down+1)).Carrier)
  infer_instance

theorem clockMasterCountable : CountablePreservation clockMaster :=
  binaryCountable (constantCountable _ naturalCountable)
    (indexedCountable _ diagonalIndexCountable _ (fun i=>
      binaryCountable (clockHistoryCountable i.2.down.val (i.1.down-i.2.down.val)) (constantCountable _ singletonCountable)))

noncomputable def clockPrefixedCollapse (g : Nat) :=
  combinedDilatorCollapse (clockOperator g) (clockOperatorDilator g) (clockCountable g)
theorem clockPrefixedMarker (g : Nat) :
  marker (leastExtended (combinedDilatorCollapse (clockOperator g) (clockOperatorDilator g) (clockCountable g))
    (combinedWF 1 (by rw [omegaOneEqMarker];exact ClassicalBuchholz.marker_mono (by decide))
      ((clockOperatorDilator g).preserves.wf _ (ordinalOrderWF _))))=ClassicalBuchholz.unionBenchmark :=
  combinedDilatorMarker (clockOperator g) (clockOperatorDilator g) (clockCountable g)

noncomputable def clockCutoffPrefixedCollapse (g n : Nat) :=
  combinedDilatorCollapse (fixedCutoff g n) (fixedCutoffDilator g n) (clockCutoffCountable g n)
theorem clockCutoffPrefixedMarker (g n : Nat) :
  marker (leastExtended (combinedDilatorCollapse (fixedCutoff g n) (fixedCutoffDilator g n) (clockCutoffCountable g n))
    (combinedWF 1 (by rw [omegaOneEqMarker];exact ClassicalBuchholz.marker_mono (by decide))
      ((fixedCutoffDilator g n).preserves.wf _ (ordinalOrderWF _))))=ClassicalBuchholz.unionBenchmark :=
  combinedDilatorMarker (fixedCutoff g n) (fixedCutoffDilator g n) (clockCutoffCountable g n)

noncomputable def masterPrefixedCollapse :=
  combinedDilatorCollapse clockMaster clockMasterDilator clockMasterCountable
theorem masterPrefixedMarker :
  marker (leastExtended (combinedDilatorCollapse clockMaster clockMasterDilator clockMasterCountable)
    (combinedWF 1 (by rw [omegaOneEqMarker];exact ClassicalBuchholz.marker_mono (by decide))
      (clockMasterDilator.preserves.wf _ (ordinalOrderWF _))))=ClassicalBuchholz.unionBenchmark :=
  combinedDilatorMarker clockMaster clockMasterDilator clockMasterCountable

#print axioms clockPrefixedCollapse
#print axioms clockPrefixedMarker
#print axioms clockCutoffPrefixedMarker
#print axioms masterPrefixedMarker
end OrdinalAnalysis.BuchholzTail

