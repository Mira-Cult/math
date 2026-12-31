import OrdinalAnalysis.Capability
import GradedClocks.GraphMarker

/-! Direct capability instances for the actual numerical marker
presentation. Computation uses the published primitive-recursive syntax;
the comparison is not a new ordinal labelling. -/
namespace OrdinalAnalysisAdapters.LaverMarkers
open OrdinalAnalysis Aperture.Bridge Aperture.Code Aperture.MarkerAddress

def markerOrder (M : Interface) (q : Nat) : Order Nat :=
  ⟨fun n => validCode M q n = true, fun a b => beforeCode M q a b = true⟩

def markerDecisions (M : Interface) (q : Nat) : DecisionOps (markerOrder M q) where
  legalCheck := validCode M q
  lessCheck := beforeCode M q
  legalExact _ := Iff.rfl
  lessExact _ _ _ _ := Iff.rfl

theorem legal (M : Interface) (q : Nat) :
    Capability.Notation.LegalCheckExact (markerOrder M q) (markerDecisions M q).legalCheck :=
  Capability.Notation.legalCheck_ofDecisionOps (markerDecisions M q)

theorem compare (M : Interface) (q : Nat) :
    Capability.Notation.ComparisonCheckExact (markerOrder M q) (markerDecisions M q).lessCheck :=
  Capability.Notation.compareCheck_ofDecisionOps (markerDecisions M q)

private theorem unaryArgs (x : Nat) :
    (fun _ : Fin 1 => x) = cons x Fin.elim0 := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem binaryArgs (x y : Nat) :
    (fun i : Fin 2 => if i.val = 0 then x else y) = cons x (cons y Fin.elim0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact Fin.cases rfl (fun k => Fin.elim0 k) j

def markerPR (M : Interface) (q : Nat) :
    Operational.TypedNumericalOrder (markerOrder M q) PR (fun _ p => p.eval) id where
  legalProgram := validCodePR M q
  compareProgram := beforeCodePR M q
  legalExact n := by
    change (validCodePR M q).eval (fun _ => n) = 1 ↔ _
    rw [unaryArgs]
    change unary (validCodePR M q) n = 1 ↔ validCode M q n = true
    rw [validCodeExact]
    cases validCode M q n <;> decide
  compareExact a b _ _ := by
    change (beforeCodePR M q).eval (fun i => if i.val = 0 then a else b) = 1 ↔ _
    rw [binaryArgs]
    change test (beforeCodePR M q) a b = 1 ↔ beforeCode M q a b = true
    rw [beforeCodeExact]
    cases beforeCode M q a b <;> decide

def typedLegal (M : Interface) (q : Nat) :=
  Capability.Realization.typedLegal_ofTypedNumericalOrder (markerPR M q)
def typedCompare (M : Interface) (q : Nat) :=
  Capability.Realization.typedCompare_ofTypedNumericalOrder (markerPR M q)

#print axioms legal
#print axioms compare
#print axioms markerPR
#print axioms typedLegal
#print axioms typedCompare
end OrdinalAnalysisAdapters.LaverMarkers
