import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Iterate the literal original E-node constructor, not a host reduction
or search for a cut-free proof. Both the rank and the source code are
computed by the original primitive-recursive arithmetic ABI. -/
def eliminateIterPR :PR 2:=.recN (.proj 0) (one eliminatePR (.proj 0))
def eliminateIter (k p:M):M:=at2 eliminateIterPR k p
def rankTowerPR :PR 2:=.recN (.proj 0) (omegaOrdinal (.proj 0))
def rankTower (k a:M):M:=at2 rankTowerPR k a

theorem eliminateIterZero (p:M):eliminateIter Z p=p:=by unfold eliminateIter eliminateIterPR at2;rw [Equations.recZ,Equations.proj];rfl
theorem eliminateIterSucc (k p:M):eliminateIter (S k) p=eliminate (eliminateIter k p):=by
  unfold eliminateIter eliminateIterPR at2
  rw [Equations.recS,oneE,Equations.proj];rfl

theorem rankTowerZero (a:M):rankTower Z a=a:=by unfold rankTower rankTowerPR at2;rw [Equations.recZ,Equations.proj];rfl
theorem rankTowerSucc (k a:M):rankTower (S k) a=consN (rankTower k a) Z:=by
  unfold rankTower rankTowerPR at2
  rw [Equations.recS];simp only [omegaOrdinal,incE,pairE,Equations.proj,Equations.zero];rfl

/-- The source rank is raised by exactly k ω-exponentiations, cut
degree is decremented by k (truncated), and no formula or context
changes. Every intermediate node is an actual admitted proper node. -/
theorem eliminateIterFields (leaf:PR 1)(k p:M)(h:properCore leaf p):
    let q:=eliminateIter k p
    properCore leaf q∧endM q=endM p∧ordM q=rankTower k (ordM p)∧cutM q=cutM p⊖ₚk :=by
  dsimp only
  apply Model.induction (fun j=>properCore leaf (eliminateIter j p)∧endM (eliminateIter j p)=endM p∧
    ordM (eliminateIter j p)=rankTower j (ordM p)∧cutM (eliminateIter j p)=cutM p⊖ₚj)
    (by unfold properCore eliminateIter endM ordM rankTower cutM;pra_matrix)
  · rw [eliminateIterZero,rankTowerZero,subZ];exact ⟨h,rfl,rfl,rfl⟩
  · intro j ih
    rw [eliminateIterSucc,rankTowerSucc,subS]
    have f:=eliminateFields (eliminateIter j p)
    change endM (eliminate (eliminateIter j p))=endM (eliminateIter j p)∧
      ordM (eliminate (eliminateIter j p))=consN (ordM (eliminateIter j p)) Z∧
      cutM (eliminate (eliminateIter j p))=P (cutM (eliminateIter j p))∧accM (eliminate (eliminateIter j p))=O at f
    rw [f.1,f.2.1,f.2.2.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    exact ⟨properEliminateIntro _ _ ih.1,rfl,rfl,rfl⟩

theorem eliminateIterCap (cap leaf:PR 1)(k p n:M)(h:properCore leaf p)(hc:coreCap cap p≤ₚn):
    coreCap cap (eliminateIter k p)≤ₚn:=by
  apply Model.induction (fun j=>coreCap cap (eliminateIter j p)≤ₚn)
    (by unfold coreCap eliminateIter;pra_matrix)
  · rw [eliminateIterZero];exact hc
  · intro j ih
    rw [eliminateIterSucc]
    exact capLogicalEliminate cap leaf _ _ (properEliminateIntro _ _ (eliminateIterFields leaf j p h).1) ih

theorem eliminateIterAcc (k p:M)(hk:k≠Z):accM (eliminateIter k p)=O:=by
  rcases casesZS k with z|⟨j,z⟩
  · contradiction
  · rw [z,eliminateIterSucc];exact (eliminateFields _).2.2.2

def eliminateAllPR:PR 1:=two eliminateIterPR cutP (.proj 0)
def eliminateAll (p:M):M:=at1 eliminateAllPR p
theorem eliminateAllExact (p:M):eliminateAll p=eliminateIter (cutM p) p:=by
  unfold eliminateAll eliminateAllPR at1
  rw [twoE,Equations.proj];rfl

theorem eliminateAllFields (leaf:PR 1)(p:M)(h:properCore leaf p):
    let q:=eliminateAll p
    properCore leaf q∧endM q=endM p∧ordM q=rankTower (cutM p) (ordM p)∧cutM q=Z:=by
  dsimp only
  rw [eliminateAllExact]
  have f:=eliminateIterFields leaf (cutM p) p h
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.trans (subSelf _)⟩

theorem eliminateAllCap (cap leaf:PR 1)(p n:M)(h:properCore leaf p)(hc:coreCap cap p≤ₚn):
    coreCap cap (eliminateAll p)≤ₚn:=by
  rw [eliminateAllExact];exact eliminateIterCap cap leaf _ _ _ h hc

#print axioms eliminateIterFields
#print axioms eliminateIterCap
#print axioms eliminateAllFields
#print axioms eliminateAllCap
end PALogic.Spec.PA.Signed.Preproof
