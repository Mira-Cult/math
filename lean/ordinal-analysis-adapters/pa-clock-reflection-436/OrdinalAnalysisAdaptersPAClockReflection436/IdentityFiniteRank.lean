import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofGuard
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofLeaf
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Literal finite CNF labels of the actual cut-free identity states,
not a functional extensional rank estimate. -/
def finiteOrdinalPR :PR 1:=three Aperture.PRA.LiteralDiagonal.copiesPR (.proj 0) .zero .zero
def finiteOrdinal (n:M):M:=at1 finiteOrdinalPR n
theorem finiteOrdinalExact (n:M):finiteOrdinal n=copiesM n Z Z := by
  unfold finiteOrdinal finiteOrdinalPR at1
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,Equations.proj,Equations.zero];rfl
theorem finiteOrdinalValid (n:M):validM (finiteOrdinal n)=O := by
  rw [finiteOrdinalExact]
  exact ((domainCheckIff _ _).mp (copiesDomain (Z:M) Z n (zeroDomain _))).1
theorem finiteOrdinalStrict (i j:M)(h:i<ₚj):lessM (finiteOrdinal i) (finiteOrdinal j)=O := by
  rw [finiteOrdinalExact,finiteOrdinalExact]
  have e:i⊕ₚ(j⊖ₚi)=j:=invSub _ _ (leTrans (leStep _) h)
  have d:j⊖ₚi≠Z:=by intro z;rw [z,addZ] at e;exact ltNe h e
  have s:appendM (copiesM i Z Z) (copiesM (j⊖ₚi) Z Z)=copiesM j Z Z:=by rw [appendCopiesSelf,addComm,e]
  rw [←s]
  nth_rewrite 1 [←appendRightZero (copiesM i Z Z)]
  apply appendLess
  rcases casesZS (j⊖ₚi) with z|⟨u,z⟩
  · contradiction
  · rw [z,copiesSucc];exact lessZeroLeft _ (Equations.nz _)
def ordinalPR :PR 1:=one finiteOrdinalPR countPR
def ordinalM (p:M):M:=at1 ordinalPR p
theorem ordinalExact (p:M):ordinalM p=finiteOrdinal (countM p):=by
  unfold ordinalM ordinalPR at1;rw [oneE];rfl
theorem ordinalValid (p:M):validM (ordinalM p)=O:=by rw [ordinalExact];exact finiteOrdinalValid _
theorem identityOrdinalStep (p i:M)(h:identityAdmitted p)(nz:F (ruleM p i)≠Z):
    identityAdmitted (nextM p i)∧validM (ordinalM (nextM p i))=O∧lessM (ordinalM (nextM p i)) (ordinalM p)=O := by
  have q:=identityStepAdmitted p i h nz
  refine ⟨q.1,ordinalValid _,?_⟩
  rw [ordinalExact,ordinalExact]
  exact finiteOrdinalStrict _ _ q.2
#print axioms identityOrdinalStep
end PALogic.Spec.PA.Signed.Identity
