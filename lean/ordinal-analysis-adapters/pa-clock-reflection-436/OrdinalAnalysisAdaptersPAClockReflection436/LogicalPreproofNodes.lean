import OrdinalAnalysisAdaptersPAClockReflection436.ReductionLocal
import OrdinalAnalysisAdaptersPAClockReflection436.ReductionPrincipalRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
def logicalBound {k:Nat}(A l r:PR k):PR k:=
  normMaxPR (one cutRankPR A) (normMaxPR (one cutP l) (one cutP r))
def reducedBound {k:Nat}(A l r:PR k):PR k:=
  normMaxPR (one pred (one cutRankPR A)) (normMaxPR (one cutP l) (one cutP r))
def logicalCutPR :PR 3 :=
  node (constant 3) (cutEndPR (.proj 0) (.proj 1) (.proj 2)) (incOrdinal (one ordP (.proj 1)))
    (logicalBound (.proj 0) (.proj 1) (.proj 2)) (normMaxPR (one accP (.proj 1)) (one accP (.proj 2)))
    (.proj 0) .zero (.proj 1) (.proj 2)
def logicalReducePR :PR 3 :=
  node (constant 5) (cutEndPR (.proj 0) (.proj 1) (.proj 2))
    (two plusPR (one ordP (.proj 1)) (one ordP (.proj 2)))
    (reducedBound (.proj 0) (.proj 1) (.proj 2)) (constant 1) (.proj 0) .zero (.proj 1) (.proj 2)
def logicalCutM (A l r:M):M:=at3 logicalCutPR A l r
def logicalReduceM (A l r:M):M:=at3 logicalReducePR A l r
theorem logicalCutExact (A l r:M):
    logicalCutM A l r=nodeM (lit 3) (sequentCut A (endM l) (endM r))
      (appendM (ordM l) (consN Z Z)) (normMax (cutRank A) (normMax (cutM l) (cutM r)))
      (normMax (accM l) (accM r)) A Z l r := by
  unfold logicalCutM logicalCutPR logicalBound cutEndPR incOrdinal sequentCut at3
  simp only [nodeExact,constE,oneE,twoE,Equations.proj,Equations.zero,incE,pairE,normMaxExact]
  rfl
theorem logicalReduceExact (A l r:M):
    logicalReduceM A l r=nodeM (lit 5) (sequentCut A (endM l) (endM r))
      (Aperture.PRA.LiteralDiagonal.Model.plusM (ordM l) (ordM r))
      (normMax (P (cutRank A)) (normMax (cutM l) (cutM r))) O A Z l r := by
  unfold logicalReduceM logicalReducePR reducedBound cutEndPR sequentCut at3
  simp only [nodeExact,constE,oneE,twoE,Equations.proj,Equations.zero,incE,pairE,normMaxExact,predE]
  rfl

theorem logicalCutFields (A l r:M):
    let q:=logicalCutM A l r
    endM q=sequentCut A (endM l) (endM r)∧ordM q=appendM (ordM l) (consN Z Z)∧
    cutM q=normMax (cutRank A) (normMax (cutM l) (cutM r))∧accM q=normMax (accM l) (accM r) := by
  dsimp only
  rw [logicalCutExact]
  exact ⟨(nodeFields _ _ _ _ _ _ _ _ _).2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.2.1⟩
theorem logicalReduceFields (A l r:M):
    let q:=logicalReduceM A l r
    endM q=sequentCut A (endM l) (endM r)∧
    ordM q=Aperture.PRA.LiteralDiagonal.Model.plusM (ordM l) (ordM r)∧
    cutM q=normMax (P (cutRank A)) (normMax (cutM l) (cutM r))∧accM q=O := by
  dsimp only
  rw [logicalReduceExact]
  exact ⟨(nodeFields _ _ _ _ _ _ _ _ _).2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.2.1⟩

/-- E at a cut has a genuine finite raw child constructor whose
formulas, degree and ordinal are computed from the actual two
premises, not a decoded infinitary tree. -/
def eliminateCutChildPR :PR 1 :=
  three logicalReducePR (one dataP (.proj 0)) (one eliminatePR leftP) (one eliminatePR rightP)
def eliminate (p:M):M:=at1 eliminatePR p
def eliminateCutChild (p:M):M:=at1 eliminateCutChildPR p
theorem eliminateCutChildExact (p:M):
    eliminateCutChild p=logicalReduceM (at1 dataP p) (eliminate (at1 leftP p)) (eliminate (at1 rightP p)) := by
  unfold eliminateCutChild eliminateCutChildPR at1
  rw [Aperture.PRA.Packed.Parametric.threeEActual]
  simp only [oneE,Equations.proj]
  rfl
theorem eliminateCutChildOn (A l r:M):
    eliminateCutChild (logicalCutM A l r)=logicalReduceM A (eliminate l) (eliminate r) := by
  rw [eliminateCutChildExact,logicalCutExact]
  have h:=nodeFields (lit 3:M) (sequentCut A (endM l) (endM r))
    (appendM (ordM l) (consN Z Z)) (normMax (cutRank A) (normMax (cutM l) (cutM r))) (normMax (accM l) (accM r)) A Z l r
  rw [h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2]
theorem eliminateCutChildEnd (A l r:M):
    endM (eliminateCutChild (logicalCutM A l r))=endM (eliminate (logicalCutM A l r)) := by
  rw [eliminateCutChildOn,(logicalReduceFields _ _ _).1]; unfold eliminate; rw [(eliminateFields l).1,(eliminateFields r).1,(eliminateFields _).1,(logicalCutFields _ _ _).1]
theorem eliminateCutChildStrict (A l r:M)(h:ordM l=ordM r):
    lessM (ordM (eliminateCutChild (logicalCutM A l r))) (ordM (eliminate (logicalCutM A l r)))=O := by
  rw [eliminateCutChildOn,(logicalReduceFields _ _ _).2.1]; unfold eliminate; rw [(eliminateFields l).2.1,(eliminateFields r).2.1,
    (eliminateFields _).2.1,(logicalCutFields _ _ _).2.1,←h]
  exact eliminateCutOrdinal _
#print axioms logicalCutFields
#print axioms logicalReduceFields
#print axioms eliminateCutChildExact
#print axioms eliminateCutChildEnd
#print axioms eliminateCutChildStrict
end PALogic.Spec.PA.Signed.Preproof
