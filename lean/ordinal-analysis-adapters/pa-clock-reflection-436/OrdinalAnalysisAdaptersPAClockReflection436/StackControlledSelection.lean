import OrdinalAnalysisAdaptersPAClockReflection436.StackChallenge
import PRALogic.ModelAutomation.LeastSelection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem boundedSelected (p:PR 2)(k q i:M)(hi:i≤ₚk)(ok:at2 p i q=O):
    at2 p (at2 (selectWithin p) k q) q=O := by
  have nz:earlierM p (S k) q≠Z:=earlierRejects p q i (S k) ok (leSucc hi)
  have z:selectedM p (S k) q≠Z:=fun h=>nz ((selectedInvariant p q (S k)).1 h)
  have h:at2 (leastAccept p) (P (selectedM p (S k) q)) q=O:=(selectedInvariant p q (S k)).2.2 z
  have eq:at2 (selectWithin p) k q=P (selectedM p (S k) q):=by
    unfold selectWithin at2 selectedM
    rw [oneE,twoE,incE,Equations.proj,Equations.proj];rfl
  rw [eq]
  exact ((leastAcceptModelLocal _ _ _).mp h).1

/-- Controlled comparison converts a literal terminal stack trace into
an actual bounded primitive-recursive accepted candidate. The hypotheses
are the explicit local obligations of a source reduction, not a
well-foundedness or termination assumption. -/
theorem controlledSelect (path check:PR 2)(q n t:M)
    (halt:at2 remainingPR n t=Z)
    (init:lessM (at2 path Z q) (diagonalRank n Z)=O)
    (guard:∀ i:M,i≤ₚdiagonalIndex n t→(∀ j:M,j≤ₚi→at2 check j q≠O)→
      validM (at2 path i q)=O∧normM (at2 path i q)≤ₚn⊕ₚi)
    (desc:∀ i:M,i<ₚdiagonalIndex n t→(∀ j:M,j≤ₚS i→at2 check j q≠O)→
      lessM (at2 path (S i) q) (at2 path i q)=O):
    at2 check (at2 (selectWithin check) (diagonalIndex n t) q) q=O := by
  have ex:∃ i:M,i≤ₚdiagonalIndex n t∧at2 check i q=O := by
    by_contra no
    have all (i:M)(hi:i≤ₚdiagonalIndex n t):at2 check i q≠O := fun h=>no ⟨i,hi,h⟩
    apply controlledTraceBound path q n t halt init
    · intro i hi;exact guard i hi (fun j hj=>all j (leTrans hj hi))
    · intro i hi;exact desc i hi (fun j hj=>all j (leTrans hj hi))
  rcases ex with ⟨i,hi,ok⟩
  exact boundedSelected _ _ _ _ hi ok
#print axioms controlledSelect
end Aperture.PRA.LiteralDiagonal.Model
