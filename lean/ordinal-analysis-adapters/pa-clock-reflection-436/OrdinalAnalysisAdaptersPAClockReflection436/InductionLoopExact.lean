import OrdinalAnalysisAdaptersPAClockReflection436.InductionLoopGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Induction.ProperLoop
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
theorem nodeReconstruct (p:M):nodeM (modeM p) (xM p) (aM p) (nM p) (wM p)=p := by
  unfold nodeM modeM xM aM nM wM modeP xP aP nP wP payloadP at1
  simp only [oneE,fE,gE]
  change pairN (F p) (pairN (F (G p)) (pairN (F (G (G p))) (pairN (F (G (G (G p)))) (G (G (G (G p)))))))=p
  rw [decodePair,decodePair,decodePair,decodePair]

theorem guardExact (p:M):at1 checkPR p=O↔LiveGuard p := by
  rw [readGuard]
  constructor
  · rintro ⟨ha,hr,⟨t,hb,hs⟩|⟨t,hp,hq,hs⟩|⟨t,hp,hq,hc⟩⟩
    · refine ⟨?_,by rw [t];exact leSucc (leZ _),hr⟩
      have e:nodeM Z (xM p) (aM p) (nM p) (wM p)=p:=by rw [←t,nodeReconstruct]
      rw [←e];exact Valid.loop _ _ _ _ ha hb hs
    · refine ⟨?_,by rw [t];exact leSucc (leStep _),hr⟩
      have e:nodeM O (xM p) (aM p) (nM p) (wM p)=p:=by rw [←t,nodeReconstruct]
      rw [←e];exact Valid.witness _ _ _ _ ha hp hq hs
    · refine ⟨?_,by rw [t];exact leR _,hr⟩
      have e:nodeM (lit 2) (xM p) (aM p) (nM p) (wM p)=p:=by rw [←t,nodeReconstruct]
      rw [←e];exact Valid.conj _ _ _ _ ha hp hq hc
  · rintro ⟨h,l,r⟩
    cases h with
    | loop x a n w ha hb hs=>
      obtain ⟨t,xr,ar,nr,wr⟩:=nodeFields (Z:M) x a n w
      rw [wr] at r
      rw [t,xr,ar,nr,wr]
      exact ⟨ha,r,.inl ⟨rfl,hb,hs⟩⟩
    | witness x a n w ha hp hq hs=>
      obtain ⟨t,xr,ar,nr,wr⟩:=nodeFields (O:M) x a n w
      rw [wr] at r
      rw [t,xr,ar,nr,wr]
      exact ⟨ha,r,.inr (.inl ⟨rfl,hp,hq,hs⟩)⟩
    | conj x a n w ha hp hq hc=>
      obtain ⟨t,xr,ar,nr,wr⟩:=nodeFields (lit 2:M) x a n w
      rw [wr] at r
      rw [t,xr,ar,nr,wr]
      exact ⟨ha,r,.inr (.inr ⟨rfl,hp,hq,hc⟩)⟩
    | identity q h=>
      rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at l
      exact False.elim (notLT _ l)

#print axioms guardExact
end PALogic.Spec.PA.Signed.Induction.ProperLoop
