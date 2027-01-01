import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProofValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR qfTruthPR formHeightPR logicalSizePR

/-- Terminal is the actual signed arithmetic atom in the retained
sequent, with literal arithmetic truth evaluated in the supplied model
environment. -/
def arithLeaf (p e:M):Prop:=member (arithForm p) (arithSeq p)∧
    (F (G (arithForm p))=Z∨F (G (arithForm p))=O)∧
    ((F (arithForm p)=Z∧atomTruth (G (arithForm p)) e)∨
      (F (arithForm p)=O∧¬atomTruth (G (arithForm p)) e))

private theorem atomActualLeaf (p e:M)(h:arithValid p e)(k:Nat)(hk:k=0∨k=1)(a b:M)(hf:G (arithForm p)=pairN (lit k) (pairN a b)):
    arithLeaf p e:=by
  have truth:=qfAtom k hk a b e
  refine ⟨h.1,?_,?_⟩
  · rw [hf,fstPair];rcases hk with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rcases h.2.2 with ⟨hp,ht⟩|⟨hp,ht⟩
    · refine .inl ⟨hp,?_⟩;rw [hf,truth] at ht
      by_cases H:atomTruth (pairN (lit k) (pairN a b)) e
      · rw [hf];exact H
      · rw [ite_eq_right H] at ht;exact False.elim (by have t:=litInjective 2 1 ht;contradiction)
    · refine .inr ⟨hp,?_⟩;rw [hf,truth] at ht
      rw [hf];intro H;rw [ite_eq_left H] at ht;exact False.elim (by have t:=litInjective 1 2 ht;contradiction)

/-- Every actual accepted arithmetic state is either already a genuine
true signed literal, or the actual next signed Tait state is admitted
with strictly smaller original logical size. Quantifiers cannot pass
the actual QF truth guard. -/
theorem arithReduction (p i e:M)(h:arithValid p e):
    arithLeaf p e∨(F (arithRule p i)≠Z∧arithValid (arithNext p i e) e∧arithCount (arithNext p i e)<ₚarithCount p):=by
  let C:=G (arithForm p);let k:=F C;let a:=G C;let l:=F a;let r:=G a
  have eq:pairN k a=C:=decodePair _
  have ea:pairN l r=a:=decodePair _
  have sign:(F (arithForm p)=Z∨F (arithForm p)=O):=h.2.2.elim (fun h=>.inl h.1) (fun h=>.inr h.1)
  have sh:pairN (F (arithForm p)) C=arithForm p:=decodePair _
  by_cases hz:k=Z
  · refine .inl (atomActualLeaf p e h 0 (.inl rfl) l r ?_)
    rw [ea,show (lit 0:M)=Z from rfl,←hz,eq]
  by_cases ho:k=O
  · refine .inl (atomActualLeaf p e h 1 (.inr rfl) l r ?_)
    rw [ea,show (lit 1:M)=O from rfl,←ho,eq]
  by_cases h3:k=lit 3
  · have eq3:C=pairN (lit 3) (pairN l r):=by rw [ea,←h3,eq]
    rcases sign with s|s
    · have hf:arithForm p=rawPos (pairN (lit 3) (pairN l r)):=by unfold rawPos;rw [←eq3,←s,sh]
      exact .inr (arithStepImpPos p l r i e h hf)
    · have hf:arithForm p=rawNeg (pairN (lit 3) (pairN l r)):=by unfold rawNeg;rw [←eq3,←s,sh]
      exact .inr (arithStepImpNeg p l r i e h hf)
  by_cases h4:k=lit 4
  · have eq4:C=pairN (lit 4) a:=by rw [←h4,eq]
    rcases sign with s|s
    · have hf:arithForm p=rawPos (pairN (lit 4) a):=by unfold rawPos;rw [←eq4,←s,sh]
      exact .inr (arithStepNegPos p a i e h hf)
    · have hf:arithForm p=rawNeg (pairN (lit 4) a):=by unfold rawNeg;rw [←eq4,←s,sh]
      exact .inr (arithStepNegNeg p a i e h hf)
  have bad:=qfOther k a e hz ho h3 h4
  rw [eq] at bad
  rcases h.2.2 with ⟨_,t⟩|⟨_,t⟩
  · exact False.elim (Equations.nz _ (bad.symm.trans t).symm)
  · exact False.elim (by have H:=litInjective 0 2 (bad.symm.trans t);contradiction)

/-- Start a real arithmetic proof state from a true source arithmetic
formula in its actual retained sequent. -/
theorem arithStart (a w e:M)(h:member (rawPos a) w)(hv:at1 formHeightPR a≠Z)(ht:qfTruth a e=O):
    arithValid (arithNodeM (rawPos a) w) e:=arithNodeValid _ _ _ h (by rw [rawPos,sndPair];exact hv) ((signedPos _ _).mpr ht)
#print axioms arithReduction
#print axioms arithStart
end PALogic.Spec.PA.Signed.Arithmetic
