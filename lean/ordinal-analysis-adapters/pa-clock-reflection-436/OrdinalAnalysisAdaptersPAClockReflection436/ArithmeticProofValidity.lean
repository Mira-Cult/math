import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProofCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR qfTruthPR formHeightPR logicalSizePR
/-- Operational validity of a selected true original signed arithmetic
formula in its retained source sequent. -/
def arithValid (p e:M):Prop:=member (arithForm p) (arithSeq p)∧at1 formHeightPR (G (arithForm p))≠Z∧signedTruth (arithForm p) e

theorem arithNodeValid (a w e:M)(hm:member a w)(hv:at1 formHeightPR (G a)≠Z)(ht:signedTruth a e):arithValid (arithNodeM a w) e:=by
  unfold arithValid arithNodeM arithForm arithSeq;rw [fstPair,sndPair];exact ⟨hm,hv,ht⟩

theorem arithNodeRank (a w:M):arithCount (arithNodeM a w)=at1 logicalSizePR (G a):=by rw [arithCountRead];unfold arithNodeM arithForm;rw [fstPair]
private theorem litNZ (n:Nat)(h:n≠0):(lit n:M)≠Z:=fun z=>h (litInjective n 0 z)
private theorem litNe (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun z=>h (litInjective n m z)

/-- Actual positive-implication step retains both original children,
selects a true one, and decreases original logical rank. -/
theorem arithStepImpPos (p a b i e:M)(h:arithValid p e)(hf:arithForm p=rawPos (pairN (lit 3) (pairN a b))):
    F (arithRule p i)≠Z∧arithValid (arithNext p i e) e∧arithCount (arithNext p i e)<ₚarithCount p:=by
  have rule:arithRule p i=pv 2 (rawNeg a) (rawPos b):=by rw [arithRule,hf,principalImpPos]
  have nz:F (arithRule p i)≠Z:=by rw [rule,pv,fstPair];exact litNZ 2 (by decide)
  obtain ⟨va,vb,ra,rb⟩:=impBranchValidRank a b (by have H:=h.2.1;rw [hf,rawPos,sndPair] at H;exact H)
  have T:qfTruth (pairN (lit 3) (pairN a b)) e=O:=(signedPos _ _).mp (hf ▸ h.2.2)
  have next:arithNext p i e=arithNodeM (if signedTruth (rawNeg a) e then rawNeg a else rawPos b) (consN (rawNeg a) (consN (rawPos b) (arithSeq p))):=by
    rw [arithNextRead,rule,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (litNZ 2 (by decide)),ite_eq_left rfl]
  refine ⟨nz,?_⟩
  rw [next]
  by_cases H:signedTruth (rawNeg a) e
  · rw [ite_eq_left H]
    refine ⟨arithNodeValid _ _ _ (memberHead _ _) (by rw [rawNeg,sndPair];exact va) H,?_⟩
    rw [arithNodeRank,arithCountRead,hf,rawNeg,sndPair,rawPos,sndPair];exact ra
  · rw [ite_eq_right H]
    refine ⟨arithNodeValid _ _ _ (memberTail _ _ _ (memberHead _ _)) (by rw [rawPos,sndPair];exact vb) ((trueImpChildren a b e T).resolve_left H),?_⟩
    rw [arithNodeRank,arithCountRead,hf,rawPos,sndPair,rawPos,sndPair];exact rb

theorem arithStepImpNeg (p a b i e:M)(h:arithValid p e)(hf:arithForm p=rawNeg (pairN (lit 3) (pairN a b))):
    F (arithRule p i)≠Z∧arithValid (arithNext p i e) e∧arithCount (arithNext p i e)<ₚarithCount p:=by
  have rule:arithRule p i=pv 1 (rawPos a) (rawNeg b):=by rw [arithRule,hf,principalImpNeg]
  have nz:F (arithRule p i)≠Z:=by rw [rule,pv,fstPair];exact Equations.nz _
  obtain ⟨va,vb,ra,rb⟩:=impBranchValidRank a b (by have H:=h.2.1;rw [hf,rawNeg,sndPair] at H;exact H)
  have T:qfTruth (pairN (lit 3) (pairN a b)) e=lit 2:=(signedNeg _ _).mp (hf ▸ h.2.2)
  have tt:=falseImpChildren a b e T
  have next:arithNext p i e=arithNodeM (if i=Z then rawPos a else rawNeg b) (consN (if i=Z then rawPos a else rawNeg b) (arithSeq p)):=by
    rw [arithNextRead,rule,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (litNZ 1 (by decide)),ite_eq_right (litNe 1 2 (by decide)),show (lit 1:M)=O from rfl,ite_eq_left rfl]
  refine ⟨nz,?_⟩
  rw [next]
  by_cases hi:i=Z
  · simp only [hi,ite_true]
    refine ⟨arithNodeValid _ _ _ (memberHead _ _) (by rw [rawPos,sndPair];exact va) tt.1,?_⟩
    rw [arithNodeRank,arithCountRead,hf,rawPos,sndPair,rawNeg,sndPair];exact ra
  · simp only [hi,ite_false]
    refine ⟨arithNodeValid _ _ _ (memberHead _ _) (by rw [rawNeg,sndPair];exact vb) tt.2,?_⟩
    rw [arithNodeRank,arithCountRead,hf,rawNeg,sndPair,rawNeg,sndPair];exact rb

theorem arithStepNegPos (p a i e:M)(h:arithValid p e)(hf:arithForm p=rawPos (pairN (lit 4) a)):
    F (arithRule p i)≠Z∧arithValid (arithNext p i e) e∧arithCount (arithNext p i e)<ₚarithCount p:=by
  have rule:arithRule p i=pv 5 (rawNeg a) Z:=by rw [arithRule,hf,principalNegPos]
  have nz:F (arithRule p i)≠Z:=by rw [rule,pv,fstPair];exact litNZ 5 (by decide)
  obtain ⟨va,ra⟩:=negBranchValidRank a (by have H:=h.2.1;rw [hf,rawPos,sndPair] at H;exact H)
  have T:qfTruth (pairN (lit 4) a) e=O:=(signedPos _ _).mp (hf ▸ h.2.2)
  have next:arithNext p i e=arithNodeM (rawNeg a) (consN (rawNeg a) (arithSeq p)):=by
    rw [arithNextRead,rule,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (litNZ 5 (by decide)),ite_eq_right (litNe 5 2 (by decide)),ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide))]
  refine ⟨nz,?_⟩;rw [next]
  refine ⟨arithNodeValid _ _ _ (memberHead _ _) (by rw [rawNeg,sndPair];exact va) (trueNegChild a e T),?_⟩
  rw [arithNodeRank,arithCountRead,hf,rawNeg,sndPair,rawPos,sndPair];exact ra

theorem arithStepNegNeg (p a i e:M)(h:arithValid p e)(hf:arithForm p=rawNeg (pairN (lit 4) a)):
    F (arithRule p i)≠Z∧arithValid (arithNext p i e) e∧arithCount (arithNext p i e)<ₚarithCount p:=by
  have rule:arithRule p i=pv 5 (rawPos a) Z:=by rw [arithRule,hf,principalNegNeg]
  have nz:F (arithRule p i)≠Z:=by rw [rule,pv,fstPair];exact litNZ 5 (by decide)
  obtain ⟨va,ra⟩:=negBranchValidRank a (by have H:=h.2.1;rw [hf,rawNeg,sndPair] at H;exact H)
  have T:qfTruth (pairN (lit 4) a) e=lit 2:=(signedNeg _ _).mp (hf ▸ h.2.2)
  have next:arithNext p i e=arithNodeM (rawPos a) (consN (rawPos a) (arithSeq p)):=by
    rw [arithNextRead,rule,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (litNZ 5 (by decide)),ite_eq_right (litNe 5 2 (by decide)),ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide))]
  refine ⟨nz,?_⟩;rw [next]
  refine ⟨arithNodeValid _ _ _ (memberHead _ _) (by rw [rawPos,sndPair];exact va) (falseNegChild a e T),?_⟩
  rw [arithNodeRank,arithCountRead,hf,rawPos,sndPair,rawNeg,sndPair];exact ra
#print axioms arithStepImpPos
#print axioms arithStepImpNeg
#print axioms arithStepNegPos
#print axioms arithStepNegNeg
end PALogic.Spec.PA.Signed.Arithmetic
