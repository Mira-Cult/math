import OrdinalAnalysisAdaptersPAClockReflection436.InductionTemplateCode
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Induction
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR logicalSizePR
def baseLit (x a:M):M:=rawNeg (instRaw x a Z)
def stepLit (x a:M):M:=rawNeg (stepAllM x a)
def predLit (x a n:M):M:=rawNeg (instRaw x a n)
def succLit (x a n:M):M:=rawPos (instRaw x a (S n))
def conjLit (x a n:M):M:=rawNeg (impN (instRaw x a n) (instRaw x a (S n)))
/-- The exact Tait local invariant for the explicitly coded finite
induction chain. Each constructor records the actual side sequent,
not a surrogate ordinal-size proof. -/
inductive Valid : M→Prop where
  | loop (x a n w:M)(ha:at1 formHeightPR a≠Z)(hb:member (baseLit x a) w)(hs:member (stepLit x a) w):Valid (nodeM Z x a n w)
  | witness (x a n w:M)(ha:at1 formHeightPR a≠Z)(hp:member (predLit x a n) w)
      (hq:member (succLit x a n) w)(hs:member (stepLit x a) w):Valid (nodeM O x a n w)
  | conj (x a n w:M)(ha:at1 formHeightPR a≠Z)(hp:member (predLit x a n) w)
      (hq:member (succLit x a n) w)(hc:member (conjLit x a n) w):Valid (nodeM (lit 2) x a n w)
  | identity (p:M)(h:Identity.identityAdmitted p):Valid (pairN (lit 3) p)

private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem oneNZ : (O:M)≠Z:=Equations.nz _
private theorem nodeZeroEnd (x a n w:M):endM (nodeM Z x a n w)=consN (rawPos (instRaw x a n)) w := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (Z:M) x a n w
  rw [endExact,t,u,v,r,s,ite_eq_left (show (Z:M)=Z from rfl)]
private theorem nodeOneEnd (x a n w:M):endM (nodeM O x a n w)=w := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (O:M) x a n w
  rw [endExact,t,s,ite_eq_right oneNZ,ite_eq_right (show (O:M)≠lit 3 from litNe 1 3 (by decide))]
private theorem nodeTwoEnd (x a n w:M):endM (nodeM (lit 2) x a n w)=w := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (lit 2:M) x a n w
  rw [endExact,t,s,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (litNe 2 3 (by decide))]
theorem identityWrapperEnd (p:M):endM (pairN (lit 3) p)=Identity.seqM p := by
  have t:modeM (pairN (lit 3) p)=lit 3:=fstPair _ _
  have w:innerM (pairN (lit 3) p)=p:=sndPair _ _
  rw [endExact,t,ite_eq_right (show (lit 3:M)≠Z from Equations.nz _),ite_eq_left rfl,w]

theorem loopZeroNext (x a w i:M):nextM (nodeM Z x a Z w) i=
    pairN (lit 3) (Identity.nodeM Z (instRaw x a Z) (consN (rawPos (instRaw x a Z)) w) Z) := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (Z:M) x a Z w
  rw [nextExact,t,ite_eq_left (show (Z:M)=Z from rfl),r,ite_eq_left (show (Z:M)=Z from rfl),u,v,nodeZeroEnd]
theorem loopSuccNext (x a n w i:M):nextM (nodeM Z x a (S n) w) i=
    if i=Z then nodeM Z x a n (consN (succLit x a n) w)
    else nodeM O x a n (consN (predLit x a n) (consN (succLit x a n) w)) := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (Z:M) x a (S n) w
  rw [nextExact,t,ite_eq_left (show (Z:M)=Z from rfl),r,ite_eq_right (Equations.nz _),u,v,nodeZeroEnd,predS]
  rfl
theorem witnessNext (x a n w i:M):nextM (nodeM O x a n w) i=nodeM (lit 2) x a n (consN (conjLit x a n) w) := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (O:M) x a n w
  rw [nextExact,t,ite_eq_right oneNZ,ite_eq_left (show (O:M)=lit 1 from rfl),u,v,r,nodeOneEnd];rfl
theorem conjNext (x a n w i:M):nextM (nodeM (lit 2) x a n w) i=
    if i=Z then pairN (lit 3) (Identity.nodeM Z (instRaw x a n) (consN (rawPos (instRaw x a n)) w) Z)
    else pairN (lit 3) (Identity.nodeM Z (instRaw x a (S n)) (consN (rawNeg (instRaw x a (S n))) w) Z) := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (lit 2:M) x a n w
  rw [nextExact,t,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl,u,v,r,nodeTwoEnd]
theorem identityNext (p i:M):nextM (pairN (lit 3) p) i=pairN (lit 3) (Identity.nextM p i) := by
  have t:modeM (pairN (lit 3) p)=lit 3:=fstPair _ _
  have en:innerM (pairN (lit 3) p)=p:=sndPair _ _
  rw [nextExact,t,ite_eq_right (show (lit 3:M)≠Z from Equations.nz _),ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),en]

private theorem identityOfPair (a w:M)(ha:at1 formHeightPR a≠Z)
    (hp:member (rawPos a) w)(hn:member (rawNeg a) w):
    Identity.identityAdmitted (Identity.nodeM Z a w Z) := by
  apply (Identity.identityAdmittedExact _).mpr
  obtain ⟨ph,fo,se,_⟩:=Identity.nodeFields (Z:M) a w Z
  unfold Identity.validIdentity
  rw [ph,fo,se]
  exact ⟨ha,hp,hn,.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩

/-- All actual finite induction-chain branches preserve the exact
cut/Tait state invariant, with base case entering the genuine
identity proof. -/
theorem nextValid (p i:M)(h:Valid p):Valid (nextM p i) := by
  cases h with
  | loop x a n w ha hb hs=>
    rcases casesZS n with z|⟨k,e⟩
    · rw [z,loopZeroNext]
      apply Valid.identity
      exact identityOfPair _ _ (principalAllBranchValid x a Z ha) (memberHead _ _) (memberTail _ _ _ hb)
    · rw [e,loopSuccNext]
      by_cases z:i=Z
      · rw [ite_eq_left z]
        exact Valid.loop _ _ _ _ ha (memberTail _ _ _ hb) (memberTail _ _ _ hs)
      · rw [ite_eq_right z]
        exact Valid.witness _ _ _ _ ha (memberHead _ _) (memberTail _ _ _ (memberHead _ _)) (memberTail _ _ _ (memberTail _ _ _ hs))
  | witness x a n w ha hp hq hs=>
    rw [witnessNext]
    exact Valid.conj _ _ _ _ ha (memberTail _ _ _ hp) (memberTail _ _ _ hq) (memberHead _ _)
  | conj x a n w ha hp hq hc=>
    rw [conjNext]
    by_cases z:i=Z
    · rw [ite_eq_left z]
      exact Valid.identity _ (identityOfPair _ _ (principalAllBranchValid x a n ha) (memberHead _ _) (memberTail _ _ _ hp))
    · rw [ite_eq_right z]
      exact Valid.identity _ (identityOfPair _ _ (principalAllBranchValid x a (S n) ha) (memberTail _ _ _ hq) (memberHead _ _))
  | identity p h=>
    rw [identityNext]
    apply Valid.identity
    by_cases z:F (Identity.ruleM p i)=Z
    · rw [Identity.nextExact,ite_eq_left z];exact h
    · exact (Identity.identityStepAdmitted p i h z).1

/-- The negative universal is actually instantiated at the previous
counter value, yielding the literal negative implication between the
two successive induction body instances. -/
theorem witnessPrincipal (x a n w:M)(ha:at1 formHeightPR a≠Z)(hs:member (stepLit x a) w):
    member (stepLit x a) (endM (nodeM O x a n w))∧
    principalM (stepLit x a) n=pv 4 (conjLit x a n) Z∧
    endM (nextM (nodeM O x a n w) Z)=consN (conjLit x a n) (endM (nodeM O x a n w)) := by
  rw [nodeOneEnd,witnessNext,nodeTwoEnd]
  refine ⟨hs,?_ ,rfl⟩
  unfold stepLit conjLit
  rw [stepAllMExact,principalAllNeg,inductionStepInstance x a n ha]
theorem conjunctionPrincipal (x a n w i:M)(h:member (conjLit x a n) w):
    member (conjLit x a n) (endM (nodeM (lit 2) x a n w))∧
    principalM (conjLit x a n) i=pv 1 (rawPos (instRaw x a n)) (rawNeg (instRaw x a (S n)))∧
    endM (nextM (nodeM (lit 2) x a n w) i)=
      consN (if i=Z then rawPos (instRaw x a n) else rawNeg (instRaw x a (S n))) w := by
  rw [nodeTwoEnd,conjNext]
  refine ⟨h,by unfold conjLit;rw [principalImpNeg],?_⟩
  by_cases z:i=Z
  · rw [ite_eq_left z,identityWrapperEnd,ite_eq_left z]
    exact (Identity.nodeFields _ _ _ _).2.2.1
  · rw [ite_eq_right z,identityWrapperEnd,ite_eq_right z]
    exact (Identity.nodeFields _ _ _ _).2.2.1
theorem loopCutPremise (x a n w i:M):
    endM (nextM (nodeM Z x a (S n) w) i)=
      consN (if i=Z then rawPos (instRaw x a n) else rawNeg (instRaw x a n)) (endM (nodeM Z x a (S n) w)) := by
  rw [loopSuccNext,nodeZeroEnd]
  by_cases z:i=Z
  · rw [ite_eq_left z,nodeZeroEnd,ite_eq_left z];rfl
  · rw [ite_eq_right z,nodeOneEnd,ite_eq_right z];rfl

#print axioms nextValid
#print axioms witnessPrincipal
#print axioms conjunctionPrincipal
#print axioms loopCutPremise
end PALogic.Spec.PA.Signed.Induction
