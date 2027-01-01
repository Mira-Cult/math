import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedMP
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem nzLit (n:Nat)(hn:n≠0):(lit n:M)≠Z:=fun e=>hn (litInjective n 0 e)
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
def Guard (p d:M):Prop :=
  MP.Valid p ∧ (MP.modeM p=lit 4∨G (MP.proofM (MP.payloadM p))≤ₚd)
def guardPR :PR 2:=
  let p:PR 2:=.proj 0
  let d:PR 2:=.proj 1
  eqIf (one validPR p) (constant 1)
    (eqIf (one MP.modeP p) (constant 4) (constant 1)
      (ltIf d (one second (one MP.proofP (one MP.payloadP p))) .zero (constant 1))) .zero

theorem guardExact (p d:M):at2 guardPR p d=O↔Guard p d := by
  unfold guardPR at2 Guard
  rw [eqIfE',constE,oneE,Equations.proj]
  change (if at1 validPR p=O then _ else _)=O↔_
  by_cases h:at1 validPR p=O
  · rw [ite_eq_left h,eqIfE',constE,oneE,Equations.proj]
    change (if MP.modeM p=lit 4 then _ else _)= (O:M)↔_
    have hv:MP.Valid p:=(validExact p).mp h
    by_cases i:MP.modeM p=lit 4
    · rw [ite_eq_left i,constE];simp [hv,i];rfl
    · rw [ite_eq_right i]
      have ev:eval (one second (one MP.proofP (one MP.payloadP (.proj 0)))) (push p (push d Fin.elim0))=G (MP.proofM (MP.payloadM p)):=by
        simp only [oneE,gE,Equations.proj];rfl
      by_cases lt:d<ₚG (MP.proofM (MP.payloadM p))
      · rw [ltIfYes _ _ _ _ _ (show eval (.proj 1 : PR 2) (push p (push d Fin.elim0))<ₚ_ by rw [Equations.proj,ev];exact lt),Equations.zero]
        exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun ⟨_,h⟩=>by
          rcases h with a|a
          · exact False.elim (i a)
          · exact False.elim (notLT _ (leTrans lt a))⟩
      · have le: G (MP.proofM (MP.payloadM p))≤ₚd:=(leOrLt _ _).resolve_right lt
        rw [ltIfNo _ _ _ _ _ (show eval (one second (one MP.proofP (one MP.payloadP (.proj 0)))) (push p (push d Fin.elim0))≤ₚeval (.proj 1 : PR 2) (push p (push d Fin.elim0)) by rw [ev,Equations.proj];exact le),constE]
        exact ⟨fun _=>⟨hv,.inr le⟩,fun _=>rfl⟩
  · rw [ite_eq_right h,Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun v=>False.elim (h ((validExact p).mpr v.1))⟩

theorem guardStep (p i d:M)(h:Guard p d):Guard (GroundedMP.nextM p i) d := by
  obtain ⟨h,b⟩:=h
  refine ⟨GroundedMP.sourceNextValid p i h,?_⟩
  cases h with
  | stage0 s h tag =>
    rw [show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _] at b
    have bd:=b.resolve_left (nL 0 4 (by decide))
    rw [GroundedMP.nextExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left rfl]
    by_cases z:i=Z
    · rw [ite_eq_left z];right
      rw [show MP.payloadM (pairN (lit 3) (GroundedMP.firstChild s))=GroundedMP.firstChild s from sndPair _ _,GroundedMP.firstChildExact,(MP.frameFields _ _ _ _).1]
      exact leTrans (leTrans (leStep _) (acceptedMPMachine _ _ h tag).2.2.2.2.2.2.1) bd
    · rw [ite_eq_right z];right
      rw [show MP.payloadM (pairN (lit 1) s)=s from sndPair _ _];exact bd
  | stage1 s h tag =>
    rw [show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _] at b
    have bd:=b.resolve_left (nL 1 4 (by decide))
    rw [GroundedMP.nextExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
    by_cases z:i=Z
    · rw [ite_eq_left z];right
      rw [show MP.payloadM (pairN (lit 3) (GroundedMP.secondChild s))=GroundedMP.secondChild s from sndPair _ _,GroundedMP.secondChildExact,(MP.frameFields _ _ _ _).1]
      exact leTrans (leTrans (leStep _) (acceptedMPMachine _ _ h tag).2.2.2.2.2.2.2) bd
    · rw [ite_eq_right z];right
      rw [show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _];exact bd
  | stage2 s h tag =>
    rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (nzLit 2 (by decide)),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]
    by_cases z:i=Z
    · rw [ite_eq_left z];exact .inl (fstPair _ _)
    · rw [ite_eq_right z];exact .inl (fstPair _ _)
  | source s h =>
    rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _,ite_eq_right (nzLit 3 (by decide)),ite_eq_right (nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide))]
    exact b
  | identity s h =>
    rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _,ite_eq_right (nzLit 4 (by decide)),ite_eq_right (nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide))]
    exact b
#print axioms guardExact
#print axioms guardStep
end PALogic.Spec.PA.Signed.NormalizedMP
