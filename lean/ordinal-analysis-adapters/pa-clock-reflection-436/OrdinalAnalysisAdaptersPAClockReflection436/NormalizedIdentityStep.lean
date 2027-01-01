import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z

def livePR :PR 2 :=
  let s:=PR.proj (0:Fin 2)
  chooseZero (one modeP s)
    (chooseZero (one first (two Identity.rulePR (one originalP s) (.proj 1))) .zero (constant 1))
    (constant 1)
def Live (s i:M):Prop:=at2 livePR s i=O

theorem liveNormal (p i:M):Live (normalM p) i↔F (Identity.ruleM p i)≠Z := by
  unfold Live livePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM p)) _ _=O↔_
  rw [(normalFields p).1,condZ,chooseE,oneE,twoE]
  simp only [oneE,Equations.proj]
  change cond (F (Identity.ruleM (original (normalM p)) i)) _ _=O↔_
  rw [(normalFields p).2.1]
  by_cases z:F (Identity.ruleM p i)=Z
  · rw [z,condZ,Equations.zero];simp [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [condNZ z,constE];simp [z];rfl

theorem livePending (p i j:M):Live (pendingM p i) j := by
  unfold Live livePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p i)) _ _=O
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _),constE]
  rfl

/-- Canonical selected rule view: kind, actual retained signed principal,
actual numerical witness, actual selected premise formula. -/
def view {k:Nat}(tag principal witness branch:PR k):PR k:=
  pair tag (pair principal (pair witness branch))
def viewM (tag principal witness branch:M):M:=
  pairN tag (pairN principal (pairN witness branch))
def rulePR :PR 2 :=
  let s:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let p:=one originalP s
  let j:=one replyP s
  let r:=two Identity.rulePR p i
  let d:=two Identity.rulePR p j
  chooseZero (one modeP s)
    (view (one first r) (one Identity.selectedPrincipalPR p) (two Identity.branchWitnessPR p i)
      (two Identity.selectBranchPR p i))
    (view (constant 2) (one Identity.selectedPrincipalPR p) (two Identity.branchWitnessPR p j) (Identity.rhsView d))
def ruleM (s i:M):M:=at2 rulePR s i
theorem ruleNormal (p i:M):ruleM (normalM p) i=
    viewM (F (Identity.ruleM p i)) (Identity.selectedPrincipal p) (Identity.branchWitness p i)
      (at2 Identity.selectBranchPR p i) := by
  unfold ruleM rulePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM p)) _ _=_
  rw [(normalFields p).1,condZ]
  simp only [view,pairE,oneE,twoE,Equations.proj,fE]
  change viewM (F (Identity.ruleM (original (normalM p)) i))
    (Identity.selectedPrincipal (original (normalM p))) (Identity.branchWitness (original (normalM p)) i)
    (at2 Identity.selectBranchPR (original (normalM p)) i)=_
  rw [(normalFields p).2.1]
  rfl

theorem rulePending (p i j:M):ruleM (pendingM p i) j=
    viewM (lit 2) (Identity.selectedPrincipal p) (Identity.branchWitness p i)
      (G (G (Identity.ruleM p i))) := by
  unfold ruleM rulePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p i)) _ _=_
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [view,pairE,oneE,twoE,Equations.proj,constE,Identity.rhsView,gE]
  change viewM (lit 2) (Identity.selectedPrincipal (original (pendingM p i)))
    (Identity.branchWitness (original (pendingM p i)) (reply (pendingM p i)))
    (G (G (Identity.ruleM (original (pendingM p i)) (reply (pendingM p i)))))=_
  rw [(pendingFields p i).2.1,(pendingFields p i).2.2]

theorem nextValid (s i:M)(h:Valid s)(live:Live s i):Valid (nextM s i) := by
  rcases casesValid s h with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have nz: F (Identity.ruleM p i)≠Z:=(liveNormal p i).mp live
    rw [nextNormal]
    by_cases z:F (Identity.ruleM p i)=lit 2
    · rw [ite_eq_left z];exact pendingValid p i hp z
    · rw [ite_eq_right z];exact normalValid _ (Identity.identityStepAdmitted p i hp nz).1
  · rw [nextPending]
    exact normalValid _ (Identity.identityStepAdmitted p j hp (by rw [t];exact Equations.nz _)).1

/-- Actual source sequent contract at every normalized nonterminal.
The inserted intermediate has Γ,A, and the next premise is exactly a
subset of Γ,A,B, even though the original child's order is A,B,Γ. -/
theorem normalLocal (p i:M)(h:Identity.identityAdmitted p)(nz:F (Identity.ruleM p i)≠Z):
    member (Identity.selectedPrincipal p) (endM (normalM p))∧
    unaryIntro (at2 Identity.selectBranchPR p i) (endM (normalM p)) (endM (nextM (normalM p) i)) := by
  have loc:=Identity.localIdentityRule p i h nz
  rw [endNormal,nextNormal]
  refine ⟨loc.1,?_⟩
  by_cases z:F (Identity.ruleM p i)=lit 2
  · rw [ite_eq_left z,endPending,Identity.selectBranchExact]
    have ne:F (Identity.ruleM p i)≠O:=by rw [z];exact fun e=>by have f:=litInjective 2 1 e;contradiction
    rw [ite_eq_right ne]
    exact fun _ hp=>hp
  · rw [ite_eq_right z,endNormal,loc.2.2.2,ite_eq_right z]
    exact fun _ hp=>hp

theorem pendingLocal (p i j:M)(h:Identity.identityAdmitted p)(tag:F (Identity.ruleM p i)=lit 2):
    member (Identity.selectedPrincipal p) (endM (pendingM p i))∧
    unaryIntro (G (G (Identity.ruleM p i))) (endM (pendingM p i)) (endM (nextM (pendingM p i) j)) := by
  have loc:=Identity.localIdentityRule p i h (by rw [tag];exact Equations.nz _)
  rw [endPending,nextPending,endNormal,loc.2.2.2,ite_eq_left tag]
  refine ⟨(memberCons _ _ _).mpr (.inr loc.1),?_⟩
  intro a ha
  have s:pairIntro (F (G (Identity.ruleM p i))) (G (G (Identity.ruleM p i))) (Identity.seqM p)
      (consN (F (G (Identity.ruleM p i))) (consN (G (G (Identity.ruleM p i))) (Identity.seqM p))) := fun _ h=>h
  exact (twoDisjunctSteps _ _ _ _ s).2 a ha

#print axioms nextValid
#print axioms normalLocal
#print axioms pendingLocal
end PALogic.Spec.PA.Signed.NormalizedIdentity
