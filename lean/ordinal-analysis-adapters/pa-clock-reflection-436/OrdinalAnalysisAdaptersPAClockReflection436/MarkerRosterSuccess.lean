import OrdinalAnalysisAdaptersPAClockReflection436.MarkerCoverage
import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerPayment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def successKey (q w k:M):M:=pairN q (pairN w k)
def successCandidatePR : PR 2:=
  let m:=PR.proj (0:Fin 2)
  let d:=PR.proj (1:Fin 2)
  bitAnd (two memberPR' m (one first (one second d)))
    (bitAnd (three goalMarkGuardPR (one first d) m (one second (one second d))) (one goalMarkSuccessPR m))
theorem successCandidateExact (q w k m:M):at2 successCandidatePR m (successKey q w k)=O↔
    member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkSuccessPR m=O:=by
  unfold successCandidatePR at2
  simp only [bitAndEval,oneE,twoE,Equations.proj,Parametric.threeEActual]
  change member m (F (G (successKey q w k)))∧at3 goalMarkGuardPR (F (successKey q w k)) m (G (G (successKey q w k)))=O∧at1 goalMarkSuccessPR m=O↔_
  unfold successKey
  rw [sndPair,fstPair,fstPair,sndPair]

def successFindPR : PR 2:=selectWithin successCandidatePR
def successRosterPR : PR 2:=two successCandidatePR (two successFindPR (.proj 0) (.proj 1)) (.proj 1)
def successOutputPR : PR 2:=one goalOutputPR (two successFindPR (.proj 0) (.proj 1))
theorem successFindExact (q w k:M)(h:∃m:M,member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkSuccessPR m=O):
    let m:=at2 successFindPR w (successKey q w k)
    member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkSuccessPR m=O:=by
  dsimp only
  obtain ⟨m,hm,hg,hs⟩:=h
  let d:=successKey q w k
  have test:at2 successCandidatePR m d=O:=(successCandidateExact _ _ _ _).mpr ⟨hm,hg,hs⟩
  have nz:selectedM successCandidatePR (S w) d≠Z:=by
    intro z
    have no:=(selectedInvariant successCandidatePR d (S w)).1 z
    exact earlierRejects _ _ _ _ test (leSucc (memberCodeBound _ _ hm)) no
  have law:at2 successFindPR w d=P (selectedM successCandidatePR (S w) d):=by
    unfold successFindPR at2 selectWithin selectedM
    rw [oneE,twoE,Aperture.PRA.incE,Equations.proj,Equations.proj]
    rfl
  apply (successCandidateExact _ _ _ _).mp
  rw [law]
  exact ((leastAcceptModelLocal _ _ _).mp ((selectedInvariant _ _ _).2.2 nz)).1
theorem successRosterExact (q w k:M):at2 successRosterPR w (successKey q w k)=O↔
    ∃m:M,member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkSuccessPR m=O:=by
  unfold successRosterPR at2
  rw [twoE,twoE,Equations.proj,Equations.proj]
  change at2 successCandidatePR (at2 successFindPR w (successKey q w k)) (successKey q w k)=O↔_
  rw [successCandidateExact]
  exact ⟨fun h=>⟨_,h⟩,fun h=>successFindExact _ _ _ h⟩
theorem successRosterOutput (f n w k:M)(h:at2 successRosterPR w (successKey (pairN f n) w k)=O):
    let z:=at2 successOutputPR w (successKey (pairN f n) w k)
    at3 verifyPR f (packTwoM n (F z)) (G z)=O:=by
  dsimp only
  have h:=successFindExact _ _ _ ((successRosterExact _ _ _).mp h)
  dsimp only at h
  unfold successOutputPR at2
  rw [oneE,twoE,Equations.proj,Equations.proj]
  change at3 verifyPR f (packTwoM n (F (at1 goalOutputPR (at2 successFindPR w (successKey (pairN f n) w k))))) (G (at1 goalOutputPR (at2 successFindPR w (successKey (pairN f n) w k))))=O
  exact goalOutput _ _ _ _ h.2.1 h.2.2
theorem rosterNoSuccess (q w k m:M)(h:at2 successRosterPR w (successKey q w k)≠O)
    (hm:member m w)(hg:at3 goalMarkGuardPR q m k=O):at1 goalMarkSuccessPR m≠O:=
  fun e=>h ((successRosterExact _ _ _).mpr ⟨m,hm,hg,e⟩)
#print axioms successRosterOutput
#print axioms rosterNoSuccess
end PALogic.Spec.PA.Signed.FalsePlan
