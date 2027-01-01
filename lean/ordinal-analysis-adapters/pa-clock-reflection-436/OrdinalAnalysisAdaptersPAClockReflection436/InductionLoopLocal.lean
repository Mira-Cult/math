import OrdinalAnalysisAdaptersPAClockReflection436.InductionLoopRule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Induction.ProperLoop
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem loopZeroRule (x a w i:M):
    let p:=nodeM Z x a Z w
    ruleM p i=NormalizedIdentity.viewM (lit 7) Z Z Z ∧ Induction.endM (nextM p i)=Induction.endM p := by
  dsimp only
  obtain ⟨t,_,_,n,_⟩:=nodeFields (Z:M) x a Z w
  rw [ruleExact,t,n,ite_eq_left rfl,ite_eq_left rfl,loopZeroNext,identityWrapperEnd]
  refine ⟨rfl,?_⟩
  rw [(Identity.nodeFields _ _ _ _).2.2.1,Induction.endExact]
  obtain ⟨t,xr,ar,nr,wr⟩:=nodeFields (Z:M) x a Z w
  rw [t,xr,ar,nr,wr,ite_eq_left rfl]

theorem loopSuccRule (x a n w i:M):
    let p:=nodeM Z x a (S n) w
    let A:=predLit x a n
    let B:=if i=Z then flipM A else A
    ruleM p i=NormalizedIdentity.viewM (lit 6) A Z B ∧
    Induction.endM (nextM p i)=consN B (Induction.endM p) := by
  dsimp only
  obtain ⟨t,xr,ar,nr,_⟩:=nodeFields (Z:M) x a (S n) w
  have f:flipM (predLit x a n)=rawPos (instRaw x a n):=flipOne _
  rw [f,ruleExact,t,xr,ar,nr,ite_eq_left rfl,ite_eq_right (Equations.nz _),predS,loopCutPremise]
  exact ⟨rfl,rfl⟩

theorem witnessRule (x a n w i:M)(ha:at1 formHeightPR a≠Z)(hs:member (stepLit x a) w):
    let p:=nodeM O x a n w
    ruleM p i=NormalizedIdentity.viewM (lit 4) (stepLit x a) n
      (if i=Z then pairN (lit 2) n else conjLit x a n) ∧
    member (stepLit x a) (Induction.endM p) ∧ principalM (stepLit x a) n=pv 4 (conjLit x a n) Z ∧
    Induction.endM (nextM p i)=consN (conjLit x a n) (Induction.endM p) := by
  dsimp only
  obtain ⟨t,xr,ar,nr,_⟩:=nodeFields (O:M) x a n w
  rw [ruleExact,t,xr,ar,nr,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
  have r:=witnessPrincipal x a n w ha hs
  exact ⟨rfl,r.1,r.2.1,by rw [witnessNext,←witnessNext x a n w Z];exact r.2.2⟩

theorem conjRule (x a n w i:M)(h:member (conjLit x a n) w):
    let p:=nodeM (lit 2) x a n w
    let B:=if i=Z then rawPos (instRaw x a n) else rawNeg (instRaw x a (S n))
    ruleM p i=NormalizedIdentity.viewM O (conjLit x a n) Z B ∧
    member (conjLit x a n) (Induction.endM p) ∧
    principalM (conjLit x a n) i=pv 1 (rawPos (instRaw x a n)) (rawNeg (instRaw x a (S n)))∧
    Induction.endM (nextM p i)=consN B (Induction.endM p) := by
  dsimp only
  obtain ⟨t,xr,ar,nr,wr⟩:=nodeFields (lit 2:M) x a n w
  rw [ruleExact,t,xr,ar,nr,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (nL 2 1 (by decide))]
  have e:Induction.endM (nodeM (lit 2) x a n w)=w:=by rw [Induction.endExact,t,wr,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (nL 2 3 (by decide))]
  have rr:=conjunctionPrincipal x a n w i h
  exact ⟨rfl,rr.1,rr.2.1,by rw [e];exact rr.2.2⟩

private theorem identityOfPair (a w:M)(ha:at1 formHeightPR a≠Z)
    (hp:member (rawPos a) w)(hn:member (rawNeg a) w):
    Identity.identityAdmitted (Identity.nodeM Z a w Z):=by
  apply (Identity.identityAdmittedExact _).mpr
  obtain ⟨ph,fo,se,_⟩:=Identity.nodeFields (Z:M) a w Z
  unfold Identity.validIdentity
  rw [ph,fo,se]
  exact ⟨ha,hp,hn,.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩

/-- Every ordinary retained induction step either enters the actual
identity proof or stays in the guarded finite loop. The absence of
zero is preserved on all internal steps, never synthesized from k. -/
theorem ordinaryNextGuard (p i:M)(h:LiveGuard p):
    (modeM (nextM p i)=lit 3∧Identity.identityAdmitted (innerM (nextM p i)))∨LiveGuard (nextM p i) := by
  obtain ⟨h,live,r⟩:=h
  cases h with
  | loop x a n w ha hb hs =>
    have rz:member (pairN (lit 3) Z) w:=by rw [(nodeFields (Z:M) x a n w).2.2.2.2] at r;exact r
    rcases casesZS n with z|⟨j,e⟩
    · rw [z,loopZeroNext]
      refine .inl ⟨fstPair _ _,?_⟩
      rw [show innerM (pairN (lit 3) (Identity.nodeM Z (instRaw x a Z) (consN (rawPos (instRaw x a Z)) w) Z))=Identity.nodeM Z (instRaw x a Z) (consN (rawPos (instRaw x a Z)) w) Z from sndPair _ _]
      exact identityOfPair _ _ (principalAllBranchValid x a Z ha) (memberHead _ _) (memberTail _ _ _ hb)
    · rw [e,loopSuccNext]
      by_cases z:i=Z
      · rw [ite_eq_left z]
        refine .inr ⟨Valid.loop _ _ _ _ ha (memberTail _ _ _ hb) (memberTail _ _ _ hs),?_,?_⟩
        · rw [(nodeFields (Z:M) x a j (consN (succLit x a j) w)).1];exact leSucc (leZ _)
        · rw [(nodeFields (Z:M) x a j (consN (succLit x a j) w)).2.2.2.2];exact memberTail _ _ _ rz
      · rw [ite_eq_right z]
        refine .inr ⟨Valid.witness _ _ _ _ ha (memberHead _ _) (memberTail _ _ _ (memberHead _ _)) (memberTail _ _ _ (memberTail _ _ _ hs)),?_,?_⟩
        · rw [(nodeFields (O:M) x a j (consN (predLit x a j) (consN (succLit x a j) w))).1];exact leSucc (leStep _)
        · rw [(nodeFields (O:M) x a j (consN (predLit x a j) (consN (succLit x a j) w))).2.2.2.2];exact memberTail _ _ _ (memberTail _ _ _ rz)
  | witness x a n w ha hp hq hs =>
    have rz:member (pairN (lit 3) Z) w:=by rw [(nodeFields (O:M) x a n w).2.2.2.2] at r;exact r
    rw [witnessNext]
    refine .inr ⟨Valid.conj _ _ _ _ ha (memberTail _ _ _ hp) (memberTail _ _ _ hq) (memberHead _ _),?_,?_⟩
    · rw [(nodeFields (lit 2:M) x a n (consN (conjLit x a n) w)).1];exact leR _
    · rw [(nodeFields (lit 2:M) x a n (consN (conjLit x a n) w)).2.2.2.2];exact memberTail _ _ _ rz
  | conj x a n w ha hp hq hc =>
    rw [conjNext]
    by_cases z:i=Z
    · rw [ite_eq_left z]
      refine .inl ⟨fstPair _ _,?_⟩
      rw [show innerM (pairN (lit 3) (Identity.nodeM Z (instRaw x a n) (consN (rawPos (instRaw x a n)) w) Z))=Identity.nodeM Z (instRaw x a n) (consN (rawPos (instRaw x a n)) w) Z from sndPair _ _]
      exact identityOfPair _ _ (principalAllBranchValid x a n ha) (memberHead _ _) (memberTail _ _ _ hp)
    · rw [ite_eq_right z]
      refine .inl ⟨fstPair _ _,?_⟩
      rw [show innerM (pairN (lit 3) (Identity.nodeM Z (instRaw x a (S n)) (consN (rawNeg (instRaw x a (S n))) w) Z))=Identity.nodeM Z (instRaw x a (S n)) (consN (rawNeg (instRaw x a (S n))) w) Z from sndPair _ _]
      exact identityOfPair _ _ (principalAllBranchValid x a (S n) ha) (memberTail _ _ _ hq) (memberHead _ _)
  | identity q hv =>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

#print axioms loopZeroRule
#print axioms loopSuccRule
#print axioms witnessRule
#print axioms conjRule
#print axioms ordinaryNextGuard
end PALogic.Spec.PA.Signed.Induction.ProperLoop
