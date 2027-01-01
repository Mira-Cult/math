import OrdinalAnalysisAdaptersTransfer436.OrderPositions
import OrdinalAnalysisAdaptersTransfer436.CNFTransfer
import OrdinalAnalysisAdaptersTransfer436.VeblenTransfer
import OrdinalAnalysisAdaptersTransfer436.BuchholzTransfer
import OrdinalAnalysis.ReflectionGrowth

/-!
# Stages in conventional notation orders
Search terms · finite tower | finite powers | fresh marker | ordinal position

At level n a candidate must strictly bound every nominated stage so far.
One more stage always works. Strict growth measures the ordinary order
types of the predecessor segments. The full cut uses *all* legal names.
These statements concern notation, without assigning a norm to a theory
fragment or identifying any external ordinal with the order type.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.NotationStages
open OrdinalAnalysisAdaptersPA436
open OrdinalAnalysisAdaptersVeblen436
open OrdinalAnalysisAdaptersParameterFree436
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding BeeperPA.CutElim
open ParameterFreeReaders.Buchholz

inductive System
  | towers | powers | veblen | union | fresh (m : Nat)

namespace System

def presentation : System → OrdinalNotation
  | .towers => e0Notation
  | .powers => omegaOmegaNotation
  | .veblen => gammaNotation
  | .union => countableNotation
  | .fresh m => OrdinalAnalysisAdaptersParameterFree436.Tower.notationAt m

local instance ordered (s : System) : WellOrderedNotation s.presentation := by
  cases s with
  | towers => exact e0WellOrdered
  | powers => exact OrdinalAnalysisAdaptersPA436.cutWellOrdered (tower 2)
  | veblen => exact gammaWellOrdered
  | union => exact countableWellOrdered
  | fresh m => exact OrdinalAnalysisAdaptersParameterFree436.cutWellOrdered _ _ (Nat.zero_lt_succ m)

def marker : (s : System) → Nat → OrdinalExpr s.presentation
  | .towers, n => ⟨tower n, tower_cnf n⟩
  | .powers, n => ⟨(E0.omegaPow (E0.ofNat n)).val,
      (E0.omegaPow (E0.ofNat n)).property, omegaPow_lt_omegaPow (ofNat_lt_omega n)⟩
  | .veblen, n => OrdinalAnalysisAdaptersVeblen436.Tower.point n
  | .union, n => countableIso.inverse ⟨freshMarker n, freshMarker_countable n⟩
  | .fresh m, n => OrdinalAnalysisAdaptersParameterFree436.Tower.point m n

variable (s : System)

theorem successive (n : Nat) :
    s.presentation.order.lt (s.marker n) (s.marker (n+1)) := by
  cases s with
  | towers => exact tower_strict n
  | powers => exact omegaPow_lt_omegaPow (ofNat_strictMono (Nat.lt_succ_self n))
  | veblen => exact gammaStage_strictMono (Nat.lt_succ_self n)
  | union =>
    apply (countableIso.forward.exact _ _).mp
    erw [marker, marker, countableIso.rightInverse, countableIso.rightInverse]
    exact freshMarker_mono (Nat.lt_succ_self n)
  | fresh m => exact OrdinalAnalysisAdaptersParameterFree436.Tower.increasing m n _ (Nat.lt_succ_self n)

theorem increasing (i j : Nat) (h : i < j) :
    s.presentation.order.lt (s.marker i) (s.marker j) := by
  induction h with
  | refl => exact s.successive i
  | @step k _ ih =>
    exact s.ordered.trans _ _ _ (s.marker i).property (s.marker k).property
      (s.marker (k+1)).property ih (s.successive k)

def dominates (n : Nat) (c : OrdinalExpr s.presentation) : Prop :=
  ∀ i, i ≤ n → s.presentation.order.lt (s.marker i) c

def coherent : Capability.Strength.StageCoherence
    (Candidate := fun _ => OrdinalExpr s.presentation) s.dominates
    (fun _ => s.presentation.order.lt) where
  select n := s.marker (n+1)
  legal _ i h := s.increasing i _ (Nat.lt_succ_of_le h)
  coherent n := s.successive (n+1)

theorem feasible : Capability.Strength.StageFeasibility
    (Candidate := fun _ => OrdinalExpr s.presentation) s.dominates :=
  s.coherent.feasible

local instance : IsWellOrder s.presentation.order.Carrier s.presentation.order.lt :=
  Positions.wo s.ordered

theorem growth : Capability.Calibration.StrictNormGrowth Nat.lt (· < ·)
    (fun n => Positions.position s.presentation (s.marker n)) :=
  ⟨fun i j h => (Ordinal.typein_lt_typein _).mpr (s.increasing i j h)⟩

theorem positions : Capability.Calibration.CutExhaustion (· < ·) Eq
    (Positions.position s.presentation) (Ordinal.type s.presentation.order.lt) where
  exact o := by
    rw [← Ordinal.mem_range_typein_iff]
    exact exists_congr fun _ => eq_comm

def cut (n : Nat) (a : s.presentation.Code) : Prop :=
  s.presentation.order.legal a ∧ s.presentation.order.before a (s.marker n).val

theorem proper (n : Nat) :
    s.cut (n+1) (s.marker n).val ∧ ¬ s.cut n (s.marker n).val :=
  ⟨⟨(s.marker n).property,s.successive n⟩,fun h => s.ordered.irrefl _ (s.marker n).property h.2⟩

theorem exhaustion (H : ∀ a : OrdinalExpr s.presentation, ∃ n,
    s.presentation.order.lt a (s.marker n)) :
    Capability.Notation.InitialSegmentExhaustion s.presentation.order s.cut where
  subset _ _ ha := ha.1
  nested i j h a ha := by
    rcases Nat.eq_or_lt_of_le h with rfl|h
    · exact ha
    exact ⟨ha.1,s.ordered.trans _ _ _ ha.1 (s.marker i).property (s.marker j).property
      ha.2 (s.increasing i j h)⟩
  initial n a b ha hb h :=
    ⟨ha,s.ordered.trans _ _ _ ha hb.1 (s.marker n).property h hb.2⟩
  exhaustive a ha := by
    obtain ⟨n,hn⟩ := H ⟨a,ha⟩
    exact ⟨n,ha,hn⟩

theorem unionCuts : Capability.Notation.InitialSegmentExhaustion
    countableNotation.order System.union.cut := by
  apply System.union.exhaustion
  intro a
  obtain ⟨n,_,h⟩ := countable_fresh_cofinal (t := (countableIso.forward.embed a).val)
    (countableIso.forward.embed a).property
  refine ⟨n,(countableIso.forward.exact _ _).mp ?_⟩
  erw [marker,countableIso.rightInverse]
  exact h

theorem freshCuts (m : Nat) : Capability.Notation.InitialSegmentExhaustion
    (System.fresh m).presentation.order (System.fresh m).cut := by
  apply (System.fresh m).exhaustion
  intro a
  obtain ⟨ha,ht⟩ := (cutValidPRExact (m+1) 1 a.val).mp a.property
  obtain ⟨k,hk⟩ := (fresh_sequence m).2.2.2 _ ha ht
  refine ⟨k,(cutBefore a.val (cutCode m k)).mpr ?_⟩
  rw [cutCode,uncode_code]
  exact hk

end System
end OrdinalAnalysis.NotationStages
