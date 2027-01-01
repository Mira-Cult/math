import OrdinalAnalysisAdaptersPAClockReflection436.ProperOperatorPred
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

/-- Concrete matching condition of the actual selected single
disjunct rule, discharging the inversion and lower-cut guard. -/
theorem rMatchImp (a b rule:M)
    (v:signedValid (rawPos (pairN (lit 3) (pairN a b))))
    (tag:rtag rule=lit 2)
    (br:rbranch rule=rawNeg a∨rbranch rule=rawPos b):
    let A:=rawPos (pairN (lit 3) (pairN a b))
    let i:=at2 rInversionIndexPR A rule
    branchOf (flipM A) i=flipM (rbranch rule)∧viewTag (flipM A) i≠lit 3∧lowerPair A (rbranch rule) := by
  dsimp only
  rw [rInversionIndexExact,ite_eq_left tag]
  have l:viewLeft (rawPos (pairN (lit 3) (pairN a b))) Z=rawNeg a:=by simp only [viewLeft,principalImpPos,pv,fstPair,sndPair]
  rw [l]
  by_cases h:rbranch rule=rawNeg a
  · rw [ite_eq_left h,h,flipPos,branchOfExact]
    simp only [viewTag,viewLeft,principalImpNeg,pv,fstPair,sndPair,flipNeg]
    have ⟨v1,_,r1,_⟩:=cutRankImpBranches a b v
    exact ⟨by rw [ite_eq_left (show (lit 1:M)=O from rfl),ite_true],litNe 1 3 (by decide),lowerPairOf _ _ v1 r1⟩
  · have hb:=br.resolve_left h
    rw [ite_eq_right h,hb,flipPos,branchOfExact]
    simp only [viewTag,viewRight,viewLeft,principalImpNeg,pv,fstPair,sndPair,flipPos]
    have ⟨_,v2,_,r2⟩:=cutRankImpBranches a b v
    exact ⟨by rw [ite_eq_left (show (lit 1:M)=O from rfl),ite_eq_right (show (O:M)≠Z from Equations.nz _)],litNe 1 3 (by decide),lowerPairOf _ _ v2 r2⟩

theorem rMatchNegPos (a rule:M)(v:signedValid (rawPos (pairN (lit 4) a)))
    (tag:rtag rule=lit 5)(br:rbranch rule=rawNeg a):
    let A:=rawPos (pairN (lit 4) a)
    let i:=at2 rInversionIndexPR A rule
    branchOf (flipM A) i=flipM (rbranch rule)∧viewTag (flipM A) i≠lit 3∧lowerPair A (rbranch rule) := by
  dsimp only
  rw [rInversionIndexExact,tag,ite_eq_right (litNe 5 2 (by decide)),ite_eq_right (litNe 5 4 (by decide)),br,flipPos,branchOfExact]
  simp only [viewTag,viewLeft,principalNegNeg,pv,fstPair,sndPair,flipNeg]
  have ⟨vv,rr⟩:=cutRankNegBranch a v
  exact ⟨by rw [ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide))],litNe 5 3 (by decide),lowerPairOf _ _ vv rr⟩

theorem rMatchNegNeg (a rule:M)(v:signedValid (rawNeg (pairN (lit 4) a)))
    (tag:rtag rule=lit 5)(br:rbranch rule=rawPos a):
    let A:=rawNeg (pairN (lit 4) a)
    let i:=at2 rInversionIndexPR A rule
    branchOf (flipM A) i=flipM (rbranch rule)∧viewTag (flipM A) i≠lit 3∧lowerPair A (rbranch rule) := by
  dsimp only
  rw [rInversionIndexExact,tag,ite_eq_right (litNe 5 2 (by decide)),ite_eq_right (litNe 5 4 (by decide)),br,flipNeg,branchOfExact]
  simp only [viewTag,viewLeft,principalNegPos,pv,fstPair,sndPair,flipPos]
  have vp:signedValid (rawPos (pairN (lit 4) a)):=by rw [←flipNeg];exact flipValid _ v
  have ⟨vv,rr⟩:=cutRankNegBranch a vp
  have va:signedValid (rawPos a):=by rw [←flipNeg];exact flipValid _ vv
  have ra:cutRank (rawPos a)<ₚcutRank (rawNeg (pairN (lit 4) a)):=by
    rw [cutRankPos,cutRankNeg]
    rw [cutRankNeg,cutRankPos] at rr
    exact rr
  exact ⟨by rw [ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide))],litNe 5 3 (by decide),lowerPairOf _ _ va ra⟩

theorem rMatchExist (x a i:M)(v:signedValid (rawNeg (pairN (lit 5) (pairN x a)))):
    let A:=rawNeg (pairN (lit 5) (pairN x a))
    branchOf (flipM A) i=flipM (viewLeft A i)∧viewTag (flipM A) i=lit 3∧lowerPair A (viewLeft A i) := by
  dsimp only
  rw [flipNeg,branchOfExact]
  simp only [viewTag,viewLeft,principalAllPos,principalAllNeg,pv,fstPair,sndPair,flipNeg]
  have h:=quantifierLowerPair x a i v
  simp only [viewLeft,principalAllNeg,pv,fstPair,sndPair] at h
  exact ⟨by rw [ite_eq_right (show (lit 3:M)≠O from litNe 3 1 (by decide))],True.intro,h⟩
#print axioms rMatchImp
#print axioms rMatchNegPos
#print axioms rMatchNegNeg
#print axioms rMatchExist
end PALogic.Spec.PA.Signed.Preproof
