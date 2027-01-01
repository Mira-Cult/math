import OrdinalAnalysisAdaptersTransfer436.BuchholzTransfer
import OrdinalAnalysisAdaptersPA436.Cutoffs
import OrdinalAnalysisAdaptersVeblen436.Notation
import OrdinalAnalysisAdaptersParameterFree436.FiniteUnion
import OrdinalAnalysisAdapters436.VerifiedClockNotation
import FiniteOrderCollapsing.ClockNativeEmbedding
import OrdinalAnalysisAdaptersTransfer436.LaverTransfer

/-!
# Positions in the legal order
Search terms · host successor | partial operation | typein | ordinal rank recursion

Predecessors here are *all* earlier legal codes. A comparison of names alone
does not identify this rank with the rank of a reduction or machine state.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysis.Positions
open OrdinalAnalysisAdapters436.VerifiedClocks
open OrdinalAnalysisAdaptersParameterFree436
open OrdinalAnalysisAdaptersPA436 OrdinalAnalysisAdaptersVeblen436
open OrdinalAnalysisAdapters.LaverTransfer
open FiniteTrace.ClockNative

theorem wo {N : OrdinalNotation.{0}} (w : WellOrderedNotation N) :
    IsWellOrder N.order.Carrier N.order.lt where
  wf := w.wf.wf
  trichotomous a b e f := by
    rcases w.total a.val b.val a.property b.property with eq|lt|gt
    · exact Subtype.ext eq
    · exact (e lt).elim
    · exact (f gt).elim

section
variable (N : OrdinalNotation.{0}) [w : WellOrderedNotation N]
local instance : IsWellOrder N.order.Carrier N.order.lt := wo w

def position : N.order.Carrier → Ordinal := Ordinal.typein N.order.lt
def fits (x : N.order.Carrier) : Prop := Order.succ (position N x) < Ordinal.type N.order.lt

theorem recursion :
    Capability.Calibration.RankRecursion N.order.lt (· ≤ ·) Order.succ (position N) where
  exact x u := by
    constructor
    · intro h y hy
      exact Order.succ_le_iff.mpr (lt_of_lt_of_le ((Ordinal.typein_lt_typein _).mpr hy) h)
    · intro h
      apply le_of_not_gt
      intro hu
      obtain ⟨y, e⟩ := Ordinal.typein_surj N.order.lt
        (hu.trans (Ordinal.typein_lt_type N.order.lt x))
      have ey : position N y = u := e
      have rel : N.order.lt y x :=
        (Ordinal.typein_lt_typein _).mp (show position N y < position N x by rwa [ey])
      exact (Order.succ_le_iff.mp (h y rel)).ne ey

def successor : Capability.Notation.NotationOperation N.order (position N)
    (fun x => Order.succ (position N x)) (fits N) where
  compute x := by
    classical
    exact if h : fits N x then
      some (Ordinal.enum N.order.lt ⟨Order.succ (position N x),h⟩) else none
  exactDomain x := by split <;> simp_all
  exactValue x a h := by
    split at h
    · cases h
      exact Ordinal.typein_enum _ _
    · cases h

end

/-- The actual graph-marker comparator on its diagonal, zero-receipt image.
This suborder excludes the empty root and non-diagonal addresses. -/
def diagonal : OrdinalNotation := OrdinalNotation.ofOrder (Code := Nat)
  ⟨fun n => ∃ h : History, address h = n, chart.before⟩

theorem diagonalLegal (x : diagonal.order.Carrier) : chart.legal x.val := by
  obtain ⟨h,e⟩ := x.property
  rw [← e]
  exact descent.legal h trivial

instance diagonalWO : WellOrderedNotation diagonal where
  irrefl a _ h := by
    exact Bool.noConfusion ((Aperture.MarkerAddress.beforeCode_irrefl
      Aperture.MarkerAddress.Graph.interface 0 a).symm.trans h)
  trans a b c _ _ _ := Aperture.MarkerAddress.beforeCode_trans _ _ a b c
  total a b _ _ := Aperture.MarkerAddress.beforeCode_linear _ _ a b
  wf := by
    let back (x : diagonal.order.Carrier) : History := Classical.choose x.property
    have eq (x : diagonal.order.Carrier) : address (back x) = x.val :=
      Classical.choose_spec x.property
    refine ⟨Subrelation.wf ?_ (InvImage.wf back historyWellOrdered.wf.wf)⟩
    intro x y h
    apply (embedding.exact (back x) (back y)).mp
    change chart.before (address (back x)) (address (back y))
    rwa [eq,eq]

/-- The small index fixes both the raw comparison and its verified legality. -/
inductive Presentation where
  | cnf | powers | veblen | union | bh | history | marker | collapse (g d : Nat)

namespace Presentation
def names : Presentation → OrdinalNotation
  | .cnf => e0Notation
  | .powers => omegaOmegaNotation
  | .veblen => gammaNotation
  | .union => countableNotation
  | .bh => OrdinalAnalysisAdaptersParameterFree436.cutNotation 2 1
  | .history => historyNotation
  | .marker => diagonal
  | .collapse g d => fixedMarkerNotation g d

instance verified (p : Presentation) : WellOrderedNotation p.names := by
  cases p with
  | cnf => exact e0WellOrdered
  | powers => exact OrdinalAnalysisAdaptersPA436.cutWellOrdered _
  | veblen => exact gammaWellOrdered
  | union => exact countableWellOrdered
  | bh => exact OrdinalAnalysisAdaptersParameterFree436.cutWellOrdered 2 1 (by decide)
  | history => exact historyWellOrdered
  | marker => exact diagonalWO
  | collapse g d => exact fixedMarkerWellOrdered g d

variable (p : Presentation)

theorem rank : Capability.Calibration.RankRecursion p.names.order.lt
    (· ≤ ·) Order.succ (position p.names) := recursion _

def operation : Capability.Notation.NotationOperation p.names.order (position p.names)
    (fun x => Order.succ (position p.names x)) (fits p.names) := successor _

theorem domain : Capability.Notation.NotationOperationDomain p.operation.compute (fits p.names) :=
  p.operation.exactDomain

theorem value : Capability.Notation.NotationOperationValue p.operation.compute
    (position p.names) (fun x => Order.succ (position p.names x)) :=
  p.operation.exactValue

/-- A strict edge suffices to rule out the always-failing operation. -/
theorem succeeds (x y : p.names.order.Carrier) (h : p.names.order.lt x y) :
    (p.operation.compute x).isSome = true := by
  let := wo p.verified
  exact (p.domain x).mpr (lt_of_le_of_lt
    (Order.succ_le_iff.mpr ((Ordinal.typein_lt_typein _).mpr h))
    (Ordinal.typein_lt_type _ y))

theorem hasSuccess (x y : p.names.order.Carrier) (h : p.names.order.lt x y) :
    ∃ z, (p.operation.compute z).isSome = true :=
  ⟨x,p.succeeds x y h⟩

theorem clockSuccess : ∃ z, (history.operation.compute z).isSome = true := by
  obtain ⟨t,s,h⟩ := hasEdge
  exact history.hasSuccess t s ((embedding.exact t s).mp (descent.strict s t trivial trivial h))

theorem markerSuccess : ∃ z, (marker.operation.compute z).isSome = true := by
  obtain ⟨t,s,h⟩ := hasEdge
  exact marker.hasSuccess ⟨address t, t, rfl⟩ ⟨address s, s, rfl⟩
    (descent.strict s t trivial trivial h)

theorem collapseSuccess (g d : Nat) :
    ∃ z, ((collapse g d).operation.compute z).isSome = true := by
  have ha : accepted g d [0] = true := by
    rw [accepted_exact]
    unfold Aperture.Graded.cap Aperture.Graded.start
    erw [Aperture.Graded.unfoldBranch]
    simp [Aperture.KB.valid]
  let a : (fixedHistoryOrder g d).Carrier := ⟨[0],ha⟩
  let b : (fixedHistoryOrder g d).Carrier := ⟨[],by
    change accepted _ _ [] = true
    rw [accepted_exact]
    simp [Aperture.KB.valid]⟩
  exact (collapse g d).hasSuccess _ _ (((fixedMarkerIso g d).forward.exact a b).mpr rfl)

theorem bhSuccess : ∃ z, (bh.operation.compute z).isSome = true :=
  bh.hasSuccess _ _ (Tower.increasing 1 0 1 (by decide))

open ParameterFreeReaders.Buchholz in
theorem unionSuccess : ∃ z, (Presentation.union.operation.compute z).isSome = true := by
  let x (m : Nat) : termOrder.Carrier := ⟨freshMarker m,freshMarker_countable m⟩
  exact Presentation.union.hasSuccess _ _ ((countableIso.inverseExact (x 0) (x 1)).mpr
    (freshMarker_mono (by decide : 0 < 1)))

end Presentation
end OrdinalAnalysis.Positions
