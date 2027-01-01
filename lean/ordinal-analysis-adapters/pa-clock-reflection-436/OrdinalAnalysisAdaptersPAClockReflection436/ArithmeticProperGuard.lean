import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperRank
import OrdinalAnalysisAdaptersPAClockReflection436.ClosedFormulaTruth
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingPrinter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic.Proper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Arithmetic PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)

def Guard (p:M):Prop:=arithValid p Z∧at1 formClosedPR (G (arithForm p))=O
def guardPR :PR 1:=
  let a:=first
  let raw:=one second a
  eqIf (two memberPR' a second) (constant 1)
    (chooseZero (one formHeightPR raw) .zero
      (eqIf (two signedTruthPR a .zero) (constant 1) (one formClosedPR raw) .zero)) .zero

theorem guardExact (p:M):at1 guardPR p=O↔Guard p:=by
  unfold guardPR at1
  simp only [eqIfE',constE,twoE,chooseE,oneE,Equations.zero,fE,gE]
  change (if member (arithForm p) (arithSeq p) then cond (at1 formHeightPR (G (arithForm p))) Z
      (if at2 signedTruthPR (arithForm p) Z=O then at1 formClosedPR (G (arithForm p)) else Z) else Z)=O↔_
  rw [signedTruthExact]
  unfold Guard arithValid
  by_cases m:member (arithForm p) (arithSeq p)
  · rw [ite_eq_left m]
    by_cases z:at1 formHeightPR (G (arithForm p))=Z
    · rw [z,condZ];simp [m,z,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [condNZ z];by_cases t:signedTruth (arithForm p) (Z:M) <;> simp [m,z,t,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [ite_eq_right m];simp [m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

/-- The actual selected proper branch is a subformula, hence retains
the closed-formula invariant of the grounded original axiom. -/
theorem nextClosed (p i:M)(h:Guard p)(live:F (arithRule p i)≠Z):
    at1 formClosedPR (G (arithForm (nextPayload p i)))=O:=by
  have hv:=(nextValid p i h.1 live).1.2.1
  apply (formClosedExact _ hv).mpr
  intro j
  let C:=G (arithForm p)
  let a:=F (G C)
  let b:=G (G C)
  have sh:pairN (F (arithForm p)) C=arithForm p:=decodePair _
  have eq:pairN (F C) (pairN a b)=C:=by unfold a b;rw [decodePair,decodePair]
  have all:at2 freePR C j=Z:=(formClosedExact _ h.1.2.1).mp h.2 j
  have sign:F (arithForm p)=Z∨F (arithForm p)=O:=h.1.2.2.elim (fun z=>.inl z.1) (fun z=>.inr z.1)
  rw [nextPayloadExact,arithForm,arithNodeM,fstPair,selectedExact]
  change at2 freePR (G (arithForm (arithNext p i Z))) j=Z
  by_cases k3:F C=lit 3
  · have e:pairN (lit 3) (pairN a b)=C:=by rw [←k3,eq]
    rw [←e,freeImp] at all
    have ab:=conditionalZero _ _ all
    rcases sign with sg|sg
    · have f:arithForm p=rawPos (pairN (lit 3) (pairN a b)):=by rw [rawPos,e,←sg,sh]
      have r:arithRule p i=pv 2 (rawNeg a) (rawPos b):=by rw [arithRule,f,principalImpPos]
      rw [arithNextRead,r,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (show (lit 2:M)≠Z from ne 2 0 (by decide)),ite_eq_left rfl]
      simp only [arithForm,arithNodeM,fstPair]
      by_cases t:signedTruth (rawNeg a) (Z:M)
      · rw [ite_eq_left t,rawNeg,sndPair];exact ab.1
      · rw [ite_eq_right t,rawPos,sndPair];exact ab.2
    · have f:arithForm p=rawNeg (pairN (lit 3) (pairN a b)):=by rw [rawNeg,e,←sg,sh]
      have r:arithRule p i=pv 1 (rawPos a) (rawNeg b):=by rw [arithRule,f,principalImpNeg]
      rw [arithNextRead,r,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (show (lit 1:M)≠Z from ne 1 0 (by decide)),ite_eq_right (ne 1 2 (by decide)),ite_eq_left (show (lit 1:M)=O from rfl)]
      simp only [arithForm,arithNodeM,fstPair]
      by_cases t:i=Z
      · rw [ite_eq_left t,rawPos,sndPair];exact ab.1
      · rw [ite_eq_right t,rawNeg,sndPair];exact ab.2
  by_cases k4:F C=lit 4
  · have e:pairN (lit 4) (G C)=C:=by rw [←k4,decodePair]
    rw [←e,freeNeg] at all
    rcases sign with sg|sg
    · have f:arithForm p=rawPos (pairN (lit 4) (G C)):=by rw [rawPos,e,←sg,sh]
      have r:arithRule p i=pv 5 (rawNeg (G C)) Z:=by rw [arithRule,f,principalNegPos]
      rw [arithNextRead,r,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (show (lit 5:M)≠Z from ne 5 0 (by decide)),ite_eq_right (ne 5 2 (by decide)),ite_eq_right (show (lit 5:M)≠O from ne 5 1 (by decide)),arithForm,arithNodeM,fstPair,rawNeg,sndPair];exact all
    · have f:arithForm p=rawNeg (pairN (lit 4) (G C)):=by rw [rawNeg,e,←sg,sh]
      have r:arithRule p i=pv 5 (rawPos (G C)) Z:=by rw [arithRule,f,principalNegNeg]
      rw [arithNextRead,r,pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (show (lit 5:M)≠Z from ne 5 0 (by decide)),ite_eq_right (ne 5 2 (by decide)),ite_eq_right (show (lit 5:M)≠O from ne 5 1 (by decide)),arithForm,arithNodeM,fstPair,rawPos,sndPair];exact all
  by_cases k5:F C=lit 5
  · have k0:F C≠Z:=by rw [k5];exact ne 5 0 (by decide)
    have k1:F C≠O:=by rw [k5];exact ne 5 1 (by decide)
    have bad:=qfOther (F C) (G C) (Z:M) k0 k1 k3 k4
    rw [decodePair] at bad
    rcases h.1.2.2 with ⟨_,t⟩|⟨_,t⟩
    · exact False.elim (Equations.nz _ (bad.symm.trans t).symm)
    · exact False.elim (ne 0 2 (by decide) (bad.symm.trans t))
  rcases sign with sg|sg
  · have f:arithForm p=rawPos C:=by rw [rawPos,←sg,sh]
    rw [arithRule,f,principalPosLiteral _ _ k3 k4 k5,fstZ] at live;contradiction
  · have f:arithForm p=rawNeg C:=by rw [rawNeg,←sg,sh]
    rw [arithRule,f,principalNegLiteral _ _ k3 k4 k5,fstZ] at live;contradiction

theorem guardStep (p i:M)(h:Guard p)(live:F (arithRule p i)≠Z):Guard (nextPayload p i):=
  ⟨(nextValid p i h.1 live).1,nextClosed p i h live⟩

/-- Exact entry from the original accepted arithmetic source tag; the
selected grounded formula is closed and its truth is independent of
the original numerical environment, allowing zero-environment leaves. -/
theorem entryGuard (d f e w:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))
    (tag:F (G (eval d v))=lit 8∨F (G (eval d v))=lit 10∨F (G (eval d v))=lit 11∨F (G (eval d v))=lit 12∨F (G (eval d v))=lit 13∨F (G (eval d v))=lit 14∨F (G (eval d v))=lit 15∨F (G (eval d v))=lit 16∨F (G (eval d v))=lit 17):
    Guard (eval (arithmeticSourceStart f e w) v):=by
  let p:=eval (arithmeticSourceStart f e w) v
  have hv:at1 formHeightPR (G (eval f v))≠Z:=((vFormIff _).mp (proofRead h).2.2).2
  have old:=acceptedArithmeticSourceStart d f e w v h tag
  have raw:G (arithForm p)=ground (G (eval f v)) (eval e v):=by
    unfold p arithmeticSourceStart arithNode Identity.prepend positivePR arithForm
    simp only [pairE,incE,Equations.zero,groundPrinter,oneE,gE,fstPair,sndPair]
  have closed:at1 formClosedPR (G (arithForm p))=O:=by
    apply (formClosedExact _ old.2.1).mpr
    intro j;rw [raw];exact groundClosed _ _ j hv
  refine ⟨⟨old.1,old.2.1,?_⟩,closed⟩
  have same:=qfClosedTruth (eval e v) (Z:M) (G (arithForm p)) old.2.1 closed
  rcases old.2.2 with ⟨sg,t⟩|⟨sg,t⟩
  · exact .inl ⟨sg,same.symm.trans t⟩
  · exact .inr ⟨sg,same.symm.trans t⟩

theorem entryCount (f e w:PR k)(v:Fin k→M)(hv:at1 formHeightPR (G (eval f v))≠Z):
    arithCount (eval (arithmeticSourceStart f e w) v)=at1 logicalSizePR (G (eval f v)):=by
  rw [arithCountRead]
  unfold arithmeticSourceStart arithNode Identity.prepend positivePR arithForm
  simp only [pairE,incE,Equations.zero,groundPrinter,oneE,gE,fstPair,sndPair]
  exact groundRangeSize _ _ hv _

#print axioms guardExact
#print axioms guardStep
#print axioms entryGuard
#print axioms entryCount
end PALogic.Spec.PA.Signed.Arithmetic.Proper
