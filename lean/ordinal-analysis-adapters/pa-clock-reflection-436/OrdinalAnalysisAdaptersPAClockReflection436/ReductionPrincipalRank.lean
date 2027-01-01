import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipalDual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
def lowerPair (A B:M):Prop :=
  signedValid B∧signedValid (flipM B)∧
  cutRank B<ₚcutRank A∧cutRank (flipM B)<ₚcutRank A
theorem lowerPairOf (A B:M)(h:signedValid B)(r:cutRank B<ₚcutRank A):lowerPair A B :=
  ⟨h,flipValid _ h,r,by rw [cutRankFlip _ h];exact r⟩
theorem implicationLowerPair (a b i:M)(h:signedValid (rawPos (pairN (lit 3) (pairN a b)))):
    let A:=rawPos (pairN (lit 3) (pairN a b))
    lowerPair A (viewLeft A i)∧lowerPair A (viewRight A i) := by
  dsimp only
  simp only [viewLeft,viewRight,principalImpPos,pv,fstPair,sndPair]
  obtain ⟨v₁,v₂,r₁,r₂⟩:=cutRankImpBranches a b h
  exact ⟨lowerPairOf _ _ v₁ r₁,lowerPairOf _ _ v₂ r₂⟩
theorem quantifierLowerPair (x a i:M)(h:signedValid (rawNeg (pairN (lit 5) (pairN x a)))):
    let A:=rawNeg (pairN (lit 5) (pairN x a))
    lowerPair A (viewLeft A i) := by
  dsimp only
  simp only [viewLeft,principalAllNeg,pv,fstPair,sndPair]
  have hp:signedValid (rawPos (pairN (lit 5) (pairN x a))):=by
    rw [←flipNeg];exact flipValid _ h
  obtain ⟨v,r⟩:=cutRankAllBranch x a i hp
  apply lowerPairOf
  · rw [←flipPos];exact flipValid _ v
  · rw [cutRankNeg,cutRankNeg]
    rw [cutRankPos,cutRankPos] at r
    exact r
theorem negationLowerPair (a i:M)(h:signedValid (rawPos (pairN (lit 4) a))):
    let A:=rawPos (pairN (lit 4) a)
    lowerPair A (viewLeft A i) := by
  dsimp only
  simp only [viewLeft,principalNegPos,pv,fstPair,sndPair]
  obtain ⟨v,r⟩:=cutRankNegBranch a h
  exact lowerPairOf _ _ v r
#print axioms implicationLowerPair
#print axioms quantifierLowerPair
#print axioms negationLowerPair
end PALogic.Spec.PA.Signed
