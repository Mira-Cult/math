import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def memberBoundCheck : PR 2:=eqIf (two memberPR' (.proj 1) (.proj 0)) (constant 1)
  (ltIf (.proj 1) (.proj 0) (constant 1) .zero) (constant 1)
theorem memberBoundExact (w p:M):at2 memberBoundCheck w p=O↔member p w→p<ₚw := by
  unfold memberBoundCheck at2
  simp only [eqIfE',twoE,Equations.proj,constE]
  by_cases h:member p w
  · change (if member p w then eval (ltIf (.proj 1) (.proj 0) (constant 1) .zero) (push w (push p Fin.elim0)) else O)=O↔_
    rw [ite_eq_left h]
    by_cases lt:p<ₚw
    · rw [ltIfYes _ _ _ _ _ (by simp only [Equations.proj];exact lt),constE]
      exact ⟨fun _ _=>lt,fun _=>rfl⟩
    · rw [ltIfNo _ _ _ _ _ (by simp only [Equations.proj];exact (leOrLt _ _).resolve_right lt),Equations.zero]
      exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun e=>False.elim (lt (e h))⟩
  · change (if member p w then _ else (O:M))=O↔_
    rw [ite_eq_right h]
    exact ⟨fun _ e=>False.elim (h e),fun _=>rfl⟩

theorem memberBound (w p:M)(h:member p w):p<ₚw := by
  apply (memberBoundExact w p).mp _ h
  apply strongBool memberBoundCheck p
  intro q ih
  apply (memberBoundExact q p).mpr
  intro m
  rcases splitWord q with z|⟨a,r,e⟩
  · rw [z] at m;exact False.elim (memberZero p m)
  · rw [e,memberCons] at m
    rcases m with eq|hm
    · rw [←eq,e];exact consHeadGrows _ _
    · exact leTrans ((memberBoundExact r p).mp (ih r (e ▸ consGrows a r)) hm)
        (leTrans (leStep _) (e ▸ consGrows a r))

/-- Decides literal sub-sequent inclusion via a bounded scan over
all possible member codes. Every member is strictly below its word. -/
def subSeqPoint : PR 2:=eqIf (two memberPR' (.proj 0) (one first (.proj 1))) (constant 1)
  (two memberPR' (.proj 0) (one second (.proj 1))) (constant 1)
def subSeqPR : PR 2:=two (every subSeqPoint) (.proj 0) (pair (.proj 0) (.proj 1))

theorem subSeqPointExact (a b p:M):at2 subSeqPoint p (pairN a b)=O↔member p a→member p b := by
  unfold subSeqPoint at2
  simp only [eqIfE',twoE,oneE,Equations.proj,constE,fE,gE]
  have e0:push p (push (pairN a b) Fin.elim0) 0=p:=rfl
  have e1:push p (push (pairN a b) Fin.elim0) 1=pairN a b:=rfl
  rw [e0,e1,fstPair,sndPair]
  change (if member p a then at2 memberPR' p b else O)=O↔_
  by_cases h:member p a
  · rw [ite_eq_left h];exact ⟨fun e _=>e,fun e=>e h⟩
  · rw [ite_eq_right h];exact ⟨fun _ e=>False.elim (h e),fun _=>rfl⟩
theorem subSeqExact (a b:M):at2 subSeqPR a b=O↔subSeq a b := by
  unfold subSeqPR at2
  simp only [twoE,Equations.proj,pairE]
  change at2 (every subSeqPoint) a (pairN a b)=O↔_
  rw [everyIff]
  constructor
  · intro h p hp
    exact (subSeqPointExact _ _ _).mp (h p (memberBound _ _ hp)) hp
  · intro h p _
    exact (subSeqPointExact _ _ _).mpr (h p)
#print axioms memberBound
#print axioms subSeqExact
end PALogic.Spec.PA.Signed.Preproof
