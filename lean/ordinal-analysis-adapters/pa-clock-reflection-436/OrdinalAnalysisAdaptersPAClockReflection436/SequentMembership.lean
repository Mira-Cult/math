import OrdinalAnalysisAdaptersPAClockReflection436.SequentMarking
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

private theorem consMono (a r s:M)(h:r≤ₚs):consN a r≤ₚconsN a s := by
  unfold consN pairN
  exact leSucc (leTrans (leAddRight (triMono (leAddLeft a h)) r) (leAddLeft _ h))

def deleteBoundCheck :PR 2:=ltIf (.proj 0) (two deletePR (.proj 0) (.proj 1)) .zero (constant 1)
theorem deleteBoundExact (w p:M):at2 deleteBoundCheck w p=O↔deleteM p w≤ₚw := by
  unfold deleteBoundCheck at2
  let v:=push w (push p Fin.elim0)
  change eval _ v=O↔_
  have ew:eval (PR.proj 0) v=w:=by rw [Equations.proj];rfl
  have ed:eval (two deletePR (.proj 0) (.proj 1)) v=deleteM p w:=by rw [twoE,Equations.proj,Equations.proj];rfl
  by_cases h:deleteM p w≤ₚw
  · have t:eval (two deletePR (.proj 0) (.proj 1)) v≤ₚeval (PR.proj 0) v:=by rw [ed,ew];exact h
    rw [ltIfNo _ _ _ _ _ t,constE];simp [h];rfl
  · have t:eval (PR.proj 0) v<ₚeval (two deletePR (.proj 0) (.proj 1)) v:=by rw [ed,ew];exact (leOrLt _ _).resolve_left h
    rw [ltIfYes _ _ _ _ _ t,Equations.zero];simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem deleteBound (w p:M):deleteM p w≤ₚw := by
  apply (deleteBoundExact w p).mp
  apply strongBool deleteBoundCheck p
  intro w ih
  apply (deleteBoundExact w p).mpr
  rcases splitWord w with z|⟨a,r,e⟩
  · rw [z,deleteZero];exact leR _
  · rw [e,deleteCons]
    have h:= (deleteBoundExact r p).mp (ih r (e ▸ consGrows a r))
    by_cases q:a=p
    · rw [ite_eq_left q]
      exact leTrans h (leTrans (leStep _) (consGrows _ _))
    · rw [ite_eq_right q];exact consMono _ _ _ h

/-- Membership is tested by actual deletion changing the packed word.
This reuses the published deletion operation rather than a duplicate
membership traversal. -/
def memberPR' :PR 2:=eqIf (two deletePR (.proj 1) (.proj 0)) (.proj 1) .zero (constant 1)
def member (p w:M):Prop:=at2 memberPR' p w=O
theorem memberExact (p w:M):member p w↔deleteM p w≠w := by
  unfold member memberPR' at2
  simp only [eqIfE',twoE,Equations.proj,constE,Equations.zero]
  change (if deleteM p w=w then Z else O)=O↔_
  split <;> simp_all [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem memberCons (p a r:M):member p (consN a r)↔a=p∨member p r := by
  rw [memberExact,memberExact,deleteCons]
  by_cases eq:a=p
  · rw [ite_eq_left eq]
    have h:deleteM p r<ₚconsN a r:=leTrans (leSucc (deleteBound r p)) (consGrows _ _)
    exact ⟨fun _=>.inl eq,fun _=>ltNe h⟩
  · rw [ite_eq_right eq]
    refine ⟨fun h=>.inr (fun e=>h (congrArg (consN a) e)),?_⟩
    intro h
    have h':=h.resolve_left eq
    intro he
    exact h' (by have q:=congrArg tail he;rw [tailCons,tailCons] at q;exact q)
theorem memberHead (a r:M):member a (consN a r):=(memberCons _ _ _).mpr (.inl rfl)
theorem memberTail (p a r:M)(h:member p r):member p (consN a r):=(memberCons _ _ _).mpr (.inr h)

def markMemberCheck (Q:PR 1):PR 2:=
  eqIf (one (markedPR Q) (.proj 0)) (constant 1)
    (eqIf (two memberPR' (.proj 1) (.proj 0)) (constant 1)
      (eqIf (one Q (.proj 1)) (constant 1) (constant 1) .zero) (constant 1))
    (constant 1)
theorem markMemberExact (Q:PR 1)(w a:M):at2 (markMemberCheck Q) w a=O↔marked Q w→member a w→at1 Q a=O := by
  unfold markMemberCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero]
  change (if marked Q w then if member a w then if at1 Q a=O then O else Z else O else O)=O↔_
  by_cases h:marked Q w <;> by_cases x:member a w <;> by_cases y:at1 Q a=O <;> simp [h,x,y,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem markedMember (Q:PR 1)(w a:M)(h:marked Q w)(m:member a w):at1 Q a=O := by
  apply (markMemberExact Q w a).mp _ h m
  apply strongBool (markMemberCheck Q) a
  intro w ih
  apply (markMemberExact Q w a).mpr
  intro hw mm
  rcases splitWord w with z|⟨e,r,hc⟩
  · rw [z,memberExact,deleteZero] at mm;exact False.elim (mm rfl)
  · rw [hc] at hw mm
    have q:=(markedCons Q e r).mp hw
    rcases (memberCons a e r).mp mm with rfl|mem
    · exact q.1
    · exact (markMemberExact Q r a).mp (ih r (hc ▸ consGrows e r)) q.2 mem
#print axioms memberCons
#print axioms markedMember
end PALogic.Spec.PA.Signed
