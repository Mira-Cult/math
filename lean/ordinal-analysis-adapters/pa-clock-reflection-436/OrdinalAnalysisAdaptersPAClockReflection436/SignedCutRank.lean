import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR
/-- Cut complexity independent of the size of substituted terms. -/
def cutRankPR : PR 1 := ltIf first (constant 2) (one pred (one logicalSizePR second)) .zero
def cutRank (p:M):M:=at1 cutRankPR p
theorem cutRankPos (a:M):cutRank (rawPos a)=P (at1 logicalSizePR a) := by
  unfold cutRank cutRankPR at1 rawPos
  rw [ltIfYes]
  · rw [oneE,predE,oneE]; change P (at1 logicalSizePR (G (pairN _ a)))=P (at1 logicalSizePR a); rw [sndPair]
  · rw [constE]; change F (pairN Z a)<ₚlit 2; rw [fstPair]; exact leSucc (leZ _)
theorem cutRankNeg (a:M):cutRank (rawNeg a)=P (at1 logicalSizePR a) := by
  unfold cutRank cutRankPR at1 rawNeg
  rw [ltIfYes]
  · rw [oneE,predE,oneE]; change P (at1 logicalSizePR (G (pairN _ a)))=P (at1 logicalSizePR a); rw [sndPair]
  · rw [constE]; change F (pairN O a)<ₚlit 2; rw [fstPair]; exact leR _
theorem cutRankResource (t a:M)(h:lit 2≤ₚt):cutRank (pairN t a)=Z := by
  unfold cutRank cutRankPR at1
  rw [ltIfNo]
  · rw [Equations.zero]
  · rw [constE]; change lit 2≤ₚF (pairN t a); rw [fstPair]; exact h
theorem cutRankFlip (p:M)(h:signedValid p):cutRank (flipM p)=cutRank p := by
  rcases (signedValidExact p).mp h with ⟨z|o,_⟩|z|z
  · rw [←decodePair p,z,flipZero]; change cutRank (rawNeg (G p))=cutRank (rawPos (G p)); rw [cutRankNeg,cutRankPos]
  · rw [←decodePair p,o,flipOne]; change cutRank (rawPos (G p))=cutRank (rawNeg (G p)); rw [cutRankPos,cutRankNeg]
  · rw [←decodePair p,z,flipTwo,cutRankResource _ _ (leR _),cutRankResource _ _ (show (lit 2:M)≤ₚlit 3 from leStep (lit 2))]
  · rw [←decodePair p,z,flipThree,cutRankResource _ _ (leR _),cutRankResource _ _ (show (lit 2:M)≤ₚlit 3 from leStep (lit 2))]
theorem validPos (a:M) : signedValid (rawPos a)↔at1 formHeightPR a≠Z := by
  rw [signedValidExact,rawPos,fstPair,sndPair]
  simp [show (Z:M)≠lit 2 from fun e=>Equations.nz _ e.symm,show (Z:M)≠lit 3 from fun e=>Equations.nz _ e.symm]
theorem validNeg (a:M) : signedValid (rawNeg a)↔at1 formHeightPR a≠Z := by
  rw [signedValidExact,rawNeg,fstPair,sndPair]
  have n2:(O:M)≠lit 2:=fun e=>by have h:=litInjective 1 2 e;contradiction
  have n3:(O:M)≠lit 3:=fun e=>by have h:=litInjective 1 3 e;contradiction
  simp [n2,n3]
theorem predStrictOfPositive (a b:M)(nz:a≠Z)(h:a<ₚb):P a<ₚP b := by
  rcases casesZS a with z|⟨u,z⟩
  · exact False.elim (nz z)
  · rcases casesZS b with q|⟨v,q⟩
    · rw [q] at h;exact False.elim (noSuccZ _ h)
    · rw [z,q] at h ⊢
      rw [predS,predS]
      exact lePred h
theorem cutRankAtomPos (a b:M)(k:Nat)(hk:k=0∨k=1):
    cutRank (rawPos (pairN (lit k) (pairN a b)))=Z := by
  rw [cutRankPos,logicalSizeAtom k a b hk]
  exact predS Z
theorem cutRankAtomNeg (a b:M)(k:Nat)(hk:k=0∨k=1):
    cutRank (rawNeg (pairN (lit k) (pairN a b)))=Z := by
  rw [cutRankNeg,logicalSizeAtom k a b hk]
  exact predS Z
theorem cutRankImpBranches (a b:M)(h:signedValid (rawPos (pairN (lit 3) (pairN a b)))) :
    signedValid (rawNeg a)∧signedValid (rawPos b)∧
    cutRank (rawNeg a)<ₚcutRank (rawPos (pairN (lit 3) (pairN a b)))∧
    cutRank (rawPos b)<ₚcutRank (rawPos (pairN (lit 3) (pairN a b))) := by
  have hv:=impBranchValidRank a b ((validPos _).mp h)
  rw [validNeg,validPos,cutRankNeg,cutRankPos,cutRankPos]
  exact ⟨hv.1,hv.2.1,predStrictOfPositive _ _ (logicalSizePositive _ hv.1) hv.2.2.1,predStrictOfPositive _ _ (logicalSizePositive _ hv.2.1) hv.2.2.2⟩
theorem cutRankNegBranch (a:M)(h:signedValid (rawPos (pairN (lit 4) a))) :
    signedValid (rawNeg a)∧cutRank (rawNeg a)<ₚcutRank (rawPos (pairN (lit 4) a)) := by
  rw [validNeg,cutRankNeg,cutRankPos]
  have hv:=negBranchValidRank a ((validPos _).mp h)
  exact ⟨hv.1,predStrictOfPositive _ _ (logicalSizePositive _ hv.1) hv.2⟩
theorem cutRankAllBranch (x a i:M)(h:signedValid (rawPos (pairN (lit 5) (pairN x a)))) :
    signedValid (rawPos (instRaw x a i))∧cutRank (rawPos (instRaw x a i))<ₚcutRank (rawPos (pairN (lit 5) (pairN x a))) := by
  rw [validPos,cutRankPos,cutRankPos]
  have hv:=allBranchValidRank x a i ((validPos _).mp h)
  exact ⟨hv.1,predStrictOfPositive _ _ (logicalSizePositive _ hv.1) hv.2⟩
#print axioms cutRankAtomPos
#print axioms cutRankAtomNeg
#print axioms cutRankFlip
#print axioms cutRankImpBranches
#print axioms cutRankAllBranch
end PALogic.Spec.PA.Signed
