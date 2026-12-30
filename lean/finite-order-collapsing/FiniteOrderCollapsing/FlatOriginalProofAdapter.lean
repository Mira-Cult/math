import FiniteOrderCollapsing.FlatSyntax
import FiniteOrderCollapsing.Structural.OriginalProofAdapter
/-! Thin adapter; the source checking and exact original reader typing are
in the original proof adapter. The flat ψ grammar knows no arithmetic. -/
namespace FlatBH.OriginalProofAdapter
open Aperture Aperture.Tier Aperture.Tier.Source
open Aperture.Bridge (PR)
open FiniteTrace.OriginalProofAdapter (readerTerm readerTyping)

def proofBound {k : Nat} (i : Target.Input k) : Term := FlatBH.boundSource (readerTyping i)

def proofBound? (k : Nat) (p : PR 2) (d : Z3Source.Pf) : Option Term := (Target.read? k p d).map proofBound

theorem proofBoundLegal {k : Nat} (i : Target.Input k) : valid (k-2) (proofBound i) = true :=
  FlatBH.boundSourceLegal (readerTyping i)

theorem accepted {k : Nat} (i : Target.Input k) : proofBound? k i.code i.proof = some (proofBound i) := by
  unfold proofBound? Target.read?
  rw [dite_eq_left i.checked]
  rfl

theorem rejected {k : Nat} {p : PR 2} {d : Z3Source.Pf} (h : Target.read? k p d = none) : proofBound? k p d = none := by
  simp [proofBound?,h]

def proofPosition {k : Nat} (i : Target.Input k) (p : List (Nat × Nat)) : Option Term :=
  FlatBH.assignSource (readerTyping i) p

theorem proofPositionDescent {k : Nat} (i : Target.Input k) {p q : List (Nat × Nat)}
    (hpq : FiniteTrace.StructuralMajorant.compareChecked (FiniteTrace.StructuralMajorant.assign (readerTerm i)) p q = some .lt) :
    ∃ x y, proofPosition i p = some x ∧ proofPosition i q = some y ∧ valid (k-2) x = true ∧ valid (k-2) y = true ∧
      compare x y = .lt ∧ compare y (proofBound i) = .lt := FlatBH.sourceDescent (readerTyping i) hpq

/-- Exported literal ordinal code: there is no stage field in its datatype. -/
def proofBoundSyntax {k : Nat} (i : Target.Input k) : Surface.Term := Surface.boundSource (readerTyping i)

def proofBoundSyntax? (k : Nat) (p : PR 2) (d : Z3Source.Pf) : Option Surface.Term :=
  (Target.read? k p d).map proofBoundSyntax

theorem syntaxExact {k : Nat} (i : Target.Input k) : (proofBoundSyntax i).encode = proofBound i := rfl

theorem syntaxLegal {k : Nat} (i : Target.Input k) : Surface.valid (k-2) (proofBoundSyntax i) = true :=
  Surface.boundLegal (readerTyping i)

theorem syntaxAccepted {k : Nat} (i : Target.Input k) : proofBoundSyntax? k i.code i.proof = some (proofBoundSyntax i) := by
  unfold proofBoundSyntax? Target.read?
  rw [dite_eq_left i.checked]
  rfl

def proofPositionSyntax {k : Nat} (i : Target.Input k) (p : List (Nat × Nat)) : Option Surface.Term :=
  Surface.assignSource (readerTyping i) p

theorem syntaxDescent {k : Nat} (i : Target.Input k) {p q : List (Nat × Nat)}
    (hpq : FiniteTrace.StructuralMajorant.compareChecked (FiniteTrace.StructuralMajorant.assign (readerTerm i)) p q = some .lt) :
    ∃ x y, proofPositionSyntax i p = some x ∧ proofPositionSyntax i q = some y ∧
      Surface.valid (k-2) x = true ∧ Surface.valid (k-2) y = true ∧
      Surface.compare x y = .lt ∧ Surface.compare y (proofBoundSyntax i) = .lt := Surface.sourceDescent (readerTyping i) hpq

#print axioms syntaxExact
#print axioms syntaxLegal
#print axioms syntaxAccepted
#print axioms syntaxDescent
#print axioms proofBoundLegal
#print axioms accepted
#print axioms rejected
#print axioms proofPositionDescent
end FlatBH.OriginalProofAdapter
