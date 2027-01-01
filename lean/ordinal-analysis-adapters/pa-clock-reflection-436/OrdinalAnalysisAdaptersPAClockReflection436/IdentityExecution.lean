import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofGuard
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofLeaf
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def runIdentityPR :PR 3:=.recN (.proj 0)
  (two nextPR (.proj 0) (two wordGetDPR (.proj 1) (.proj 3)))
def runIdentity (t p w:M):M:=at3 runIdentityPR t p w
theorem runIdentityZero (p w:M):runIdentity Z p w=p := by
  unfold runIdentity runIdentityPR at3;rw [Equations.recZ,Equations.proj];rfl
theorem runIdentitySucc (t p w:M):runIdentity (S t) p w=nextM (runIdentity t p w) (at2 wordGetDPR t w) := by
  unfold runIdentity runIdentityPR at3
  simp only [Equations.recS,twoE,Equations.proj]
  rfl
theorem identityTerminalStable (p i j:M)(h:identityAdmitted p)(stop:F (ruleM p i)=Z):
    F (ruleM p j)=Z∧nextM p j=p := by
  have hv:=(identityAdmittedExact p).mp h
  have ph:phM p=Z:=hv.2.2.2.1.resolve_right (fun o=>(phaseOnePreserve p i hv o).1 stop)
  have atom: F (formM p)=Z∨F (formM p)=O:=(identityLeaf p i Z hv stop).1
  have a3:F (formM p)≠lit 3:=by
    intro e;rcases atom with z|o
    · exact Equations.nz _ (z.symm.trans e).symm
    · have q:=litInjective 1 3 (o.symm.trans e);contradiction
  have a4:F (formM p)≠lit 4:=by
    intro e;rcases atom with z|o
    · exact Equations.nz _ (z.symm.trans e).symm
    · have q:=litInjective 1 4 (o.symm.trans e);contradiction
  have a5:F (formM p)≠lit 5:=by
    intro e;rcases atom with z|o
    · exact Equations.nz _ (z.symm.trans e).symm
    · have q:=litInjective 1 5 (o.symm.trans e);contradiction
  have z:F (ruleM p j)=Z:=by rw [ruleAtZero p j ph,principalPosLiteral _ _ a3 a4 a5,fstZ]
  exact ⟨z,by rw [nextExact,ite_eq_left z]⟩

theorem runIdentityAdmitted (t p w:M)(h:identityAdmitted p):identityAdmitted (runIdentity t p w) := by
  apply Model.induction (fun t=>identityAdmitted (runIdentity t p w)) (by unfold identityAdmitted runIdentity;pra_matrix)
  · rw [runIdentityZero];exact h
  · intro i ih
    rw [runIdentitySucc]
    by_cases z:F (ruleM (runIdentity i p w) (at2 wordGetDPR i w))=Z
    · rw [nextExact,ite_eq_left z];exact ih
    · exact (identityStepAdmitted _ _ ih z).1
theorem identityCountPositive (p:M)(h:identityAdmitted p):countM p≠Z := by
  have hv:=(identityAdmittedExact p).mp h
  have s:at1 logicalSizePR (formM p)≠Z:=logicalSizePositive _ hv.1
  rw [countExact]
  by_cases ph:phM p=Z
  · rw [ite_eq_left ph];exact Equations.nz _
  · rw [ite_eq_right ph]
    intro eq
    have le:at1 logicalSizePR (formM p)≤ₚZ:=eq ▸ leParts _ (at1 logicalSizePR (formM p))
    rcases casesZS (at1 logicalSizePR (formM p)) with z|⟨a,z⟩
    · contradiction
    · rw [z] at le;exact noSuccZ _ le

theorem runIdentityLiveBound (t p w:M)(h:identityAdmitted p):
    F (ruleM (runIdentity t p w) Z)≠Z→countM (runIdentity t p w)⊕ₚt≤ₚcountM p := by
  apply Model.induction (fun t=>F (ruleM (runIdentity t p w) Z)≠Z→countM (runIdentity t p w)⊕ₚt≤ₚcountM p)
    (by unfold ruleM runIdentity countM;pra_matrix)
  · intro _;rw [runIdentityZero,addZ];exact leR _
  · intro i ih live
    let q:=runIdentity i p w
    let r:=at2 wordGetDPR i w
    have hv:=runIdentityAdmitted i p w h
    have nz:F (ruleM q r)≠Z:=by
      intro bad
      have same:nextM q r=q:=(identityTerminalStable q r r hv bad).2
      rw [runIdentitySucc] at live
      change F (ruleM (nextM q r) Z)≠Z at live
      rw [same] at live
      exact live (identityTerminalStable q r Z hv bad).1
    have prior:F (ruleM q Z)≠Z:=by intro bad;exact nz (identityTerminalStable q Z r hv bad).1
    have lt:countM (nextM q r)<ₚcountM q:=(identityStepAdmitted q r hv nz).2
    have ll:=leAddRight lt i
    rw [addSucc] at ll
    rw [runIdentitySucc,addS]
    exact leTrans ll (ih prior)

theorem identityBoundedStop (p w:M)(h:identityAdmitted p):
    F (ruleM (runIdentity (countM p) p w) Z)=Z := by
  by_contra nz
  let q:=runIdentity (countM p) p w
  have he:countM q⊕ₚcountM p≤ₚcountM p:=runIdentityLiveBound (countM p) p w h nz
  have pos:countM q≠Z:=identityCountPositive q (runIdentityAdmitted _ _ _ h)
  rcases casesZS (countM q) with z|⟨a,z⟩
  · contradiction
  · rw [z,addSucc] at he
    have le:countM p≤ₚa⊕ₚcountM p:=leParts' _ _
    exact notLT _ (leTrans (leSucc le) he)
/-- All choices terminate in an actual true signed atomic sequent
within the initial checked finite rank; arbitrary environment. -/
theorem identityExecution (p w e:M)(h:identityAdmitted p):
    let q:=runIdentity (countM p) p w
    identityAdmitted q∧member (trueLiteral q e) (seqM q)∧
    ((trueLiteral q e=rawPos (formM q)∧atomTruth (formM q) e)∨
      (trueLiteral q e=rawNeg (formM q)∧¬atomTruth (formM q) e)) := by
  dsimp only
  have ha:=runIdentityAdmitted (countM p) p w h
  have leaf:=identityLeaf _ Z e ((identityAdmittedExact _).mp ha) (identityBoundedStop _ _ h)
  exact ⟨ha,leaf.2⟩
#print axioms identityBoundedStop
#print axioms identityExecution
end PALogic.Spec.PA.Signed.Identity
