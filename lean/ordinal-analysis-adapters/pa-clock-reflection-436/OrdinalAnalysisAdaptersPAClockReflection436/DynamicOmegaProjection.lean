import OrdinalAnalysisAdaptersPAClockReflection436.DynamicScheduleBound
import OrdinalAnalysisAdaptersPAClockReflection436.OmegaTraceLift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.Model.DynamicFund
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def projStepPR :PR 3:=
  let a:=inc (pair (.proj 1) .zero)
  let q:=three iterPR (.proj 0) a (.proj 2)
  chooseZero (tl q) (two slotPR (.proj 0) (.proj 2)) .zero
def projStep (i a w:M):M:=at3 projStepPR i a w
theorem projStepExact (i a w:M):projStep i a w=if tail (iter i (consN a Z) w)=Z then slot i w else Z := by
  unfold projStep projStepPR at3
  simp only [chooseE,tailE,threeE,twoE,incE,pairE,Equations.proj,Equations.zero]
  change cond (tail (iter i (consN a Z) w)) (at2 slotPR i w) Z=_
  rw [slotExact]
  by_cases h:tail (iter i (consN a Z) w)=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
def projectionPR :PR 3:=.recN .zero
  (two appendPR (.proj 0) (inc (pair (three projStepPR (.proj 1) (.proj 2) (.proj 3)) .zero)))
def projection (t a w:M):M:=at3 projectionPR t a w
theorem projectionZero (a w:M):projection Z a w=Z:=by unfold projection at3 projectionPR;rw [Equations.recZ,Equations.zero]
theorem projectionSucc (i a w:M):projection (S i) a w=snoc (projection i a w) (projStep i a w):=by
  unfold projection at3 projectionPR snoc
  simp only [Equations.recS,twoE,threeE,incE,pairE,Equations.proj,Equations.zero]
  rfl
theorem projectionWidth (t a w:M):width (projection t a w)=t:=by
  apply Model.induction (fun t=>width (projection t a w)=t) (by unfold projection width;pra_matrix)
  · rw [projectionZero,widthNil]
  · intro i ih;rw [projectionSucc,widthSnoc,ih]
theorem projectionSlot (t i a w:M)(hi:i<ₚt):slot i (projection t a w)=projStep i a w := by
  apply Model.induction (fun t=>i<ₚt→slot i (projection t a w)=projStep i a w) (by unfold projection slot drop projStep;pra_matrix) ?_ ?_ t hi
  · intro h;exact False.elim (noSuccZ _ h)
  · intro j ih h
    rw [projectionSucc]
    rcases ltOrEq (lePred h) with lt|eq
    · have hh:i<ₚwidth (projection j a w):=by rw [projectionWidth];exact lt
      rw [slotSnocBefore _ _ _ hh,ih lt]
    · rw [eq]
      have hh:=slotSnocLast (projection j a w) (projStep j a w)
      rw [projectionWidth] at hh;exact hh
theorem projectionBound (t a w:M)(ht:t≤ₚwidth w):projection t a w≤ₚw := by
  apply pointCodeBound (projection t a w) w
  refine ⟨by rw [projectionWidth];exact ht,?_⟩
  intro i hi
  rw [projectionWidth] at hi
  rw [projectionSlot _ _ _ _ hi,projStepExact]
  split
  · exact leR _
  · exact leZ _
theorem headAct (p n:M):head (act p n)=act (head p) (if tail p=Z then n else Z):=by
  rw [actExact,actExact]
  by_cases z:n=Z
  · rw [ite_eq_left z,z]
    split <;> rw [ite_eq_left rfl]
  · rw [ite_eq_right z,headFund]
    by_cases t:tail p=Z
    · rw [ite_eq_left t,ite_eq_left t,ite_eq_right z]
    · rw [ite_eq_right t,ite_eq_right t,ite_eq_left rfl]
theorem headProjection (t a w:M):head (iter t (consN a Z) w)=iter t a (projection t a w):=by
  apply Model.induction (fun t=>head (iter t (consN a Z) w)=iter t a (projection t a w)) (by unfold iter projection head consN;pra_matrix)
  · rw [iterZero,headCons,iterZero]
  · intro i ih
    rw [iterSucc,headAct,projectionSucc]
    have e:iter (S i) a (snoc (projection i a w) (projStep i a w))=act (iter i a (projection i a w)) (projStep i a w):=by have h:=iterSnoc (projection i a w) (projStep i a w) a;rw [projectionWidth] at h;exact h
    rw [e,←ih,projStepExact]
theorem projectionPrefix (t i a w:M)(hi:i≤ₚt):iter i a (projection t a w)=iter i a (projection i a w):=by
  apply iterAgree
  intro j hj
  rw [projectionSlot _ _ _ _ (leTrans hj hi),projectionSlot _ _ _ _ hj]
theorem terminalProjection (t a w:M)(h:iter t (consN a Z) w=Z):iter t a (projection t a w)=Z := by
  rw [←headProjection,h,head,predZ,fstZ]
theorem terminalAppendSuffix (t p a w:M)(term:iter t (appendM p a) w=Z):iter t a w=Z := by
  by_contra nz
  rw [prefixLive _ _ _ _ nz] at term
  by_cases e:p=Z
  · rw [e,appendZero] at term;exact nz term
  · exact appendNonempty _ _ e term
theorem singletonLift (t j a b w:M)(ht:j≤ₚt)(term:iter t (consN a Z) w=Z)
    (exp:iter j a (projection t a w)=b):∃ i:M,i≤ₚt∧iter i (consN a Z) w=consN b Z := by
  have headEq:head (iter j (consN a Z) w)=b:=by rw [headProjection,←projectionPrefix _ _ _ _ ht,exp]
  let v:=iter j (consN a Z) w
  by_cases vz:v=Z
  · have bz:b=Z:=by change head v=b at headEq;rw [vz,head,predZ,fstZ] at headEq;exact headEq.symm
    have first:=hitWithinExact t (consN a Z) w Z j ht vz
    let T:=hitWithin t (consN a Z) w Z
    change T≤ₚt∧iter T (consN a Z) w=Z∧∀ i:M,i<ₚT→iter i (consN a Z) w≠Z at first
    rcases casesZS T with z|⟨i,z⟩
    · have e:=first.2.1;rw [z,iterZero] at e;exact False.elim (Equations.nz _ e)
    · have lt:i<ₚT:=by rw [z];exact leR _
      have live:=first.2.2 i lt
      have last:=first.2.1
      rw [z,iterSucc,actExact] at last
      have termAct:fundM (iter i (consN a Z) w) (P (slot i w))=Z:=by
        by_cases h:slot i w=Z
        · rw [ite_eq_left h] at last;exact False.elim (live last)
        · rw [ite_eq_right h] at last;exact last
      exact ⟨i,leTrans (leTrans (leStep _) lt) first.1,by rw [bz];exact lastFundOne _ _ live termAct⟩
  · let r:=tail v
    let u:=t⊖ₚj
    have e:v=appendM (consN b Z) r:=by
      rw [appendCons,appendZero,←headEq]
      change v=consN (head v) (tail v)
      exact consParts _ vz
    have sum:j⊕ₚu=t:=invSub _ _ ht
    have tm:iter u (appendM (consN b Z) r) (drop j w)=Z:=by rw [←e,←iterDrop,sum];exact term
    have rest:=terminalAppendSuffix _ _ _ _ tm
    obtain ⟨k,hk,kEq⟩:=prefixReceipt u r Z (consN b Z) (drop j w) rest
    refine ⟨j⊕ₚk,by rw [←sum];exact leAddLeft _ hk,?_⟩
    rw [iterDrop]
    change iter k v (drop j w)=_
    rw [e,kEq,appendRightZero]
#print axioms projectionBound
#print axioms headProjection
#print axioms singletonLift
end Aperture.PRA.LiteralDiagonal.Model.DynamicFund
