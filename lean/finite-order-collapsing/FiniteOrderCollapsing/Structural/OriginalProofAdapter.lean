import FiniteOrderAnalysis.Internal.ApertureTierZeroGrade
import FiniteOrderCollapsing.Structural.StagedOperatorBound
/-! The original-stock-proof to literal Ψ adapter. This module imports
the historical exact grade accounting instead of adding a proof checker
to the syntax/order of the new ordinal terms. -/
namespace FiniteTrace.OriginalProofAdapter
open Aperture Aperture.Tier
open Aperture.Tier.Source
open Aperture.Tier.Native
open Aperture.Tier.Native.Ask
open Aperture.Pure.Online (library)
open Z3Source
open Aperture.Bridge (PR)
open FiniteTrace.SourceGradeExact

def readerTerm {k : Nat} (i : Target.Input k) : Aperture.Pure.S :=
  (Target.oracle i).termS (library i.code)

def readerTyping {k : Nat} (i : Target.Input k) :
    CBV (k-2) [] (readerTerm i) I :=
  readerExactRegrade (library i.code) (Target.oracle i) (by
    change Factor.used (Target.typed i).proof ≤ k-2
    rw [Target.gradeEq]
    exact Static.gradeLimit i)

/-- Direct function of the original accepted Stock proof. It produces a
literal finite closed ψ notation, without running the witness reader or
the structural cost interpreter. -/
def proofBound {k : Nat} (i : Target.Input k) : StagedBH.Term StagedOperatorBound.Label :=
  StagedOperatorBound.boundSource (readerTyping i)

theorem proofBoundLegal {k : Nat} (i : Target.Input k) :
    StagedBH.legal StagedOperatorBound.spec (k-2) (proofBound i) = true :=
  StagedOperatorBound.boundSourceLegal (readerTyping i)

/-- The exact original visible reader tree is preserved, including grade
zero. Not merely a physical-clock rank bound. -/
theorem originalRuns {k : Nat} (i : Target.Input k) :
    Pure.Runs (Pure.start (readerTerm i)) (Target.tree i false) := by
  rw [Target.reader]
  exact (Target.oracle i).readerRuns (library i.code)

/-- Raw original proof entry: accept exactly the historical WO checker. -/
def proofBound? (k : Nat) (p : PR 2) (d : Pf) :
    Option (StagedBH.Term StagedOperatorBound.Label) :=
  (Target.read? k p d).map proofBound

theorem accepted {k : Nat} (i : Target.Input k) :
    proofBound? k i.code i.proof = some (proofBound i) := by
  unfold proofBound? Target.read?
  rw [dite_eq_left i.checked]
  rfl

theorem rejected {k : Nat} {p : PR 2} {d : Pf}
    (h : Target.read? k p d = none) :
    proofBound? k p d = none := by simp [proofBound?,h]

def proofPosition {k : Nat} (i : Target.Input k) (p : List (Nat × Nat)) :
    Option (StagedBH.Term StagedOperatorBound.Label) :=
  StagedOperatorBound.assignSource (readerTyping i) p

theorem proofPositionLegal {k : Nat} (i : Target.Input k) (p : List (Nat × Nat))
    (hp : StructuralMajorant.checked (StructuralMajorant.assign (readerTerm i)) p = true) :
    ∃ t, proofPosition i p = some t ∧ StagedBH.legal StagedOperatorBound.spec (k-2) t = true ∧
      StagedBH.compare StagedOperatorBound.spec t (proofBound i) = .lt :=
  StagedOperatorBound.sourceAssignment (readerTyping i) p hp

theorem proofPositionDescent {k : Nat} (i : Target.Input k) {p q : List (Nat × Nat)}
    (hpq : StructuralMajorant.compareChecked (StructuralMajorant.assign (readerTerm i)) p q = some .lt) :
    ∃ x y, proofPosition i p = some x ∧ proofPosition i q = some y ∧
      StagedBH.legal StagedOperatorBound.spec (k-2) x = true ∧
      StagedBH.legal StagedOperatorBound.spec (k-2) y = true ∧
      StagedBH.compare StagedOperatorBound.spec x y = .lt ∧
      StagedBH.compare StagedOperatorBound.spec y (proofBound i) = .lt :=
  StagedOperatorBound.sourceDescent (readerTyping i) hpq

#print axioms readerTyping
#print axioms proofBound
#print axioms proofBoundLegal
#print axioms originalRuns
#print axioms accepted
#print axioms proofPositionLegal
#print axioms proofPositionDescent
end FiniteTrace.OriginalProofAdapter
