import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def selectedPrincipalPR :PR 1:=chooseZero phaseP (positivePR formP) (negativePR formP)
def branchWitnessPR :PR 2:=chooseZero (one phaseP (.proj 0)) (.proj 1) (one replyP (.proj 0))
def selectedPrincipal (p:M):M:=at1 selectedPrincipalPR p
def branchWitness (p i:M):M:=at2 branchWitnessPR p i
theorem selectedPrincipalExact (p:M):selectedPrincipal p=if phM p=Z then rawPos (formM p) else rawNeg (formM p) := by
  unfold selectedPrincipal selectedPrincipalPR at1
  simp only [chooseE,positivePR,negativePR,pairE,Equations.zero,constE]
  change cond (phM p) _ _=_
  by_cases h:phM p=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)];rfl
  · rw [condNZ h,ite_eq_right h];rfl
theorem branchWitnessExact (p i:M):branchWitness p i=if phM p=Z then i else replyM p := by
  unfold branchWitness branchWitnessPR at2
  simp only [chooseE,oneE,Equations.proj]
  change cond (phM p) i (replyM p)=_
  by_cases h:phM p=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
  · rw [condNZ h,ite_eq_right h]

/-- Exact local Tait proof rule readback, including retention of the
entire side sequent and the equal universal/existential witness.
A disjunction adds both components; a conjunction adds the selected
component; quantifier and negation rules add the single component. -/
theorem localIdentityRule (p i:M)(h:identityAdmitted p)(nz:F (ruleM p i)≠Z):
    member (selectedPrincipal p) (seqM p)∧
    ruleM p i=principalM (selectedPrincipal p) (branchWitness p i)∧
    (F (ruleM p i)=O∨F (ruleM p i)=lit 2∨F (ruleM p i)=lit 3∨F (ruleM p i)=lit 4∨F (ruleM p i)=lit 5)∧
    seqM (nextM p i)=
      (if F (ruleM p i)=lit 2 then consN (F (G (ruleM p i))) (consN (G (G (ruleM p i))) (seqM p))
       else consN (at2 selectBranchPR p i) (seqM p)) := by
  have hv:=(identityAdmittedExact p).mp h
  rcases hv.2.2.2.1 with z|o
  · have r:=ruleAtZero p i z
    have tags:=principalPosTags (formM p) i (r ▸ nz)
    have t:F (ruleM p i)=lit 2∨F (ruleM p i)=lit 3∨F (ruleM p i)=lit 5:=r.symm ▸ tags
    rw [selectedPrincipalExact,branchWitnessExact,ite_eq_left z,ite_eq_left z]
    refine ⟨hv.2.1,r,?_,?_⟩
    · rcases t with a|b|c
      · exact .inr (.inl a)
      · exact .inr (.inr (.inl b))
      · exact .inr (.inr (.inr (.inr c)))
    · have ne:F (ruleM p i)≠O:=by
        intro e
        rcases t with a|b|c
        · have x:=litInjective 2 1 (a.symm.trans e);contradiction
        · have x:=litInjective 3 1 (b.symm.trans e);contradiction
        · have x:=litInjective 5 1 (c.symm.trans e);contradiction
      rw [nextExact,ite_eq_right nz,ite_eq_left z]
      rw [(nodeFields _ _ _ _).2.2.1,selectBranchExact,ite_eq_right ne]
      by_cases t:F (ruleM p i)=lit 2 <;> simp [t]
  · have r:=ruleAtOne p i o
    have pen:=hv.2.2.2.2 o
    have nzp:F (principalM (rawPos (formM p)) (replyM p))≠Z:=pen.1
    have tags:=principalNegTags (formM p) (replyM p) nzp
    have t:F (ruleM p i)=O∨F (ruleM p i)=lit 4∨F (ruleM p i)=lit 5:=r.symm ▸ tags
    rw [selectedPrincipalExact,branchWitnessExact,o,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    refine ⟨hv.2.2.1,r,?_,?_⟩
    · rcases t with a|b|c
      · exact .inl a
      · exact .inr (.inr (.inr (.inl b)))
      · exact .inr (.inr (.inr (.inr c)))
    · have ne:F (ruleM p i)≠lit 2:=by
        intro e
        rcases t with a|b|c
        · have x:=litInjective 1 2 (a.symm.trans e);contradiction
        · have x:=litInjective 4 2 (b.symm.trans e);contradiction
        · have x:=litInjective 5 2 (c.symm.trans e);contradiction
      rw [nextExact,ite_eq_right nz,o,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
      rw [(nodeFields _ _ _ _).2.2.1,ite_eq_right ne,selectBranchExact]
#print axioms localIdentityRule
end PALogic.Spec.PA.Signed.Identity
