import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic.Proper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Arithmetic PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)

theorem selectedBranchExact (p i:M)(live:F (arithRule p i)≠Z):
    selected p i=if F (arithRule p i)=lit 2 then
      if signedTruth (F (G (arithRule p i))) Z then F (G (arithRule p i)) else G (G (arithRule p i))
      else if F (arithRule p i)=O then if i=Z then F (G (arithRule p i)) else G (G (arithRule p i))
      else F (G (arithRule p i)):=by
  rw [selectedExact,arithNextRead,ite_eq_right live]
  by_cases t:F (arithRule p i)=lit 2
  · rw [ite_eq_left t,ite_eq_left t,arithForm,arithNodeM,fstPair]
  · rw [ite_eq_right t,ite_eq_right t,arithForm,arithNodeM,fstPair]

theorem ruleTag (p i:M):F (ruleM p i)=F (arithRule p i):=by rw [ruleExact,NormalizedIdentity.viewM,fstPair]
theorem rulePrincipal (p i:M):F (G (ruleM p i))=arithForm p:=by rw [ruleExact,NormalizedIdentity.viewM,sndPair,fstPair]
theorem ruleBranch (p i:M):G (G (G (ruleM p i)))=selected p i:=by rw [ruleExact,NormalizedIdentity.viewM,sndPair,sndPair,sndPair]
theorem ruleWitness (p i:M):F (G (G (ruleM p i)))=
    if F (arithRule p i)=lit 2 then disjSide p i else if F (arithRule p i)=O then cond i Z O else Z:=by
  rw [ruleExact,NormalizedIdentity.viewM,sndPair,sndPair,fstPair]

theorem liveTags (p i:M)(h:arithValid p Z)(live:F (arithRule p i)≠Z):
    F (arithRule p i)=O∨F (arithRule p i)=lit 2∨F (arithRule p i)=lit 5:=by
  let C:=G (arithForm p)
  let a:=F (G C)
  let b:=G (G C)
  have sh:pairN (F (arithForm p)) C=arithForm p:=decodePair _
  have eq:pairN (F C) (pairN a b)=C:=by unfold a b;rw [decodePair,decodePair]
  have sign:F (arithForm p)=Z∨F (arithForm p)=O:=h.2.2.elim (fun z=>.inl z.1) (fun z=>.inr z.1)
  by_cases k3:F C=lit 3
  · have e:pairN (lit 3) (pairN a b)=C:=by rw [←k3,eq]
    rcases sign with sg|sg
    · have f:arithForm p=rawPos (pairN (lit 3) (pairN a b)):=by rw [rawPos,e,←sg,sh]
      rw [arithRule,f,principalImpPos,pv,fstPair];exact .inr (.inl rfl)
    · have f:arithForm p=rawNeg (pairN (lit 3) (pairN a b)):=by rw [rawNeg,e,←sg,sh]
      rw [arithRule,f,principalImpNeg,pv,fstPair];exact .inl rfl
  by_cases k4:F C=lit 4
  · have e:pairN (lit 4) (G C)=C:=by rw [←k4,decodePair]
    rcases sign with sg|sg
    · have f:arithForm p=rawPos (pairN (lit 4) (G C)):=by rw [rawPos,e,←sg,sh]
      rw [arithRule,f,principalNegPos,pv,fstPair];exact .inr (.inr rfl)
    · have f:arithForm p=rawNeg (pairN (lit 4) (G C)):=by rw [rawNeg,e,←sg,sh]
      rw [arithRule,f,principalNegNeg,pv,fstPair];exact .inr (.inr rfl)
  by_cases k5:F C=lit 5
  · have k0:F C≠Z:=by rw [k5];exact ne 5 0 (by decide)
    have k1:F C≠O:=by rw [k5];exact ne 5 1 (by decide)
    have bad:=qfOther (F C) (G C) (Z:M) k0 k1 k3 k4
    rw [decodePair] at bad
    rcases h.2.2 with ⟨_,t⟩|⟨_,t⟩
    · exact False.elim (Equations.nz _ (bad.symm.trans t).symm)
    · exact False.elim (ne 0 2 (by decide) (bad.symm.trans t))
  rcases sign with sg|sg
  · have f:arithForm p=rawPos C:=by rw [rawPos,←sg,sh]
    rw [arithRule,f,principalPosLiteral _ _ k3 k4 k5,fstZ] at live;contradiction
  · have f:arithForm p=rawNeg C:=by rw [rawNeg,←sg,sh]
    rw [arithRule,f,principalNegLiteral _ _ k3 k4 k5,fstZ] at live;contradiction

theorem witnessAtMostOne (p i:M):F (G (G (ruleM p i)))≤ₚO:=by
  rw [ruleWitness]
  by_cases t:F (arithRule p i)=lit 2
  · rw [ite_eq_left t,disjSideExact];split <;> first | exact leZ _ | exact leR _
  · rw [ite_eq_right t]
    by_cases s:F (arithRule p i)=O
    · rw [ite_eq_left s];by_cases z:i=Z
      · rw [z,condZ];exact leZ _
      · rw [condNZ z];exact leR _
    · rw [ite_eq_right s];exact leZ _

#print axioms selectedBranchExact
#print axioms liveTags
#print axioms witnessAtMostOne
end PALogic.Spec.PA.Signed.Arithmetic.Proper
