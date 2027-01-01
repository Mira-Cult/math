import OrdinalAnalysisAdaptersPAClockReflection436.StepDownConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open FiniteTrace.PRCourse
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def oneOrdinal {k:Nat}:PR k:=inc (pair .zero .zero)
def singletonOrdinal {k:Nat}(e:PR k):PR k:=inc (pair e .zero)
def zeroReceiptStep : PR 2 :=
  let e:=hd (.proj 0)
  let r:=tl (.proj 0)
  chooseZero (.proj 0) (two fundReceiptPR .zero .zero)
    (two composeReceiptPR
      (two prefixReceiptPR (singletonOrdinal e) (prev r))
      (two composeReceiptPR (one omegaReceiptPR (prev e)) (two fundReceiptPR oneOrdinal .zero)))
def zeroReceiptPR : PR 1:=course zeroReceiptStep
def zeroReceipt (a:M):M:=at1 zeroReceiptPR a
theorem zeroReceiptZero :zeroReceipt (Z:M)=at2 fundReceiptPR Z Z := by
  change courseM zeroReceiptStep Z=_
  rw [courseEqM]
  unfold at2 zeroReceiptStep
  rw [chooseE,Equations.proj];change cond Z _ _=_
  rw [condZ];simp only [twoE,Equations.zero];rfl
theorem zeroReceiptCons (e r:M):zeroReceipt (consN e r)=
    at2 composeReceiptPR (at2 prefixReceiptPR (consN e Z) (zeroReceipt r))
      (at2 composeReceiptPR (at1 omegaReceiptPR (zeroReceipt e)) (at2 fundReceiptPR (consN Z Z) Z)) := by
  change courseM zeroReceiptStep (consN e r)=_
  rw [courseEqM]
  let v:=push (consN e r) (push (tableM zeroReceiptStep (consN e r)) Fin.elim0)
  change eval zeroReceiptStep v=_
  have ve:eval (hd (.proj (0:Fin 2))) v=e:=by rw [headE,Equations.proj];change head (consN e r)=_;rw [headCons]
  have vr:eval (tl (.proj (0:Fin 2))) v=r:=by rw [tailE,Equations.proj];change tail (consN e r)=_;rw [tailCons]
  have hE:eval (prev (hd (.proj 0))) v=zeroReceipt e:=by
    change at2 (prev (hd (.proj 0))) (consN e r) (tableM zeroReceiptStep (consN e r))=_
    rw [prevCorrectM zeroReceiptStep (hd (.proj 0)) (consN e r)]
    · change courseM zeroReceiptStep (eval (hd (.proj 0)) v)=_
      rw [ve];rfl
    · change eval (hd (.proj 0)) v<ₚconsN e r
      rw [ve];exact leSucc (fstSmall e r)
  have hR:eval (prev (tl (.proj 0))) v=zeroReceipt r:=by
    change at2 (prev (tl (.proj 0))) (consN e r) (tableM zeroReceiptStep (consN e r))=_
    rw [prevCorrectM zeroReceiptStep (tl (.proj 0)) (consN e r)]
    · change courseM zeroReceiptStep (eval (tl (.proj 0)) v)=_
      rw [vr];rfl
    · change eval (tl (.proj 0)) v<ₚconsN e r
      rw [vr];exact consGrows e r
  unfold zeroReceiptStep
  rw [chooseE,Equations.proj]
  change cond (consN e r) _ _=_
  rw [condNZ (show consN e r≠Z from Equations.nz _)]
  simp only [twoE,oneE,singletonOrdinal,oneOrdinal,incE,pairE,ve,Equations.zero,hE,hR]
  rfl

def ZeroInfo (a s:M):Prop:=stepAccept s∧topM s=a∧bottomM s=Z∧baseM s=Z
def zeroInfoCheck :PR 1 :=
  let s:=one zeroReceiptPR (.proj 0)
  eqIf (one validCode (.proj 0)) (constant 1)
    (eqIf (one stepAcceptPR s) (constant 1)
      (eqIf (one topP s) (.proj 0)
        (eqIf (one bottomP s) .zero (eqIf (one baseP s) .zero (constant 1) .zero) .zero) .zero) .zero)
    (constant 1)
theorem zeroInfoCheckExact (a:M):at1 zeroInfoCheck a=O↔validM a=O→ZeroInfo a (zeroReceipt a) := by
  unfold zeroInfoCheck at1
  simp only [eqIfE',oneE,Equations.proj,constE,Equations.zero]
  change (if validM a=O then if stepAccept (zeroReceipt a) then
    if topM (zeroReceipt a)=a then if bottomM (zeroReceipt a)=Z then if baseM (zeroReceipt a)=Z then (O:M) else Z else Z else Z else Z else O)=O↔_
  unfold ZeroInfo
  by_cases h:validM a=O <;> by_cases i:stepAccept (zeroReceipt a) <;> by_cases j:topM (zeroReceipt a)=a <;>
    by_cases k:bottomM (zeroReceipt a)=Z <;> by_cases l:baseM (zeroReceipt a)=Z <;>
    simp [h,i,j,k,l,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem singletonValid (a:M)(v:validM a=O):validM (consN a Z)=O := by
  rw [validCons,v,validZero]
  simp [show (O:M)≠Z from Equations.nz _]

theorem composeInfo {top mid bot l r:M}
    (hl:stepAccept l∧topM l=top∧bottomM l=mid∧baseM l=Z)
    (hr:stepAccept r∧topM r=mid∧bottomM r=bot∧baseM r=Z):
    let s:=at2 composeReceiptPR l r
    stepAccept s∧topM s=top∧bottomM s=bot∧baseM s=Z := by
  dsimp only
  refine ⟨composeReceiptAccepted l r hl.1 hr.1 (hl.2.2.1.trans hr.2.1.symm),?_⟩
  rw [composeReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (O:M) (topM l) (bottomM r) (normMax (baseM l) (baseM r)) Z l r
  rw [ht,hb,hbase,hl.2.1,hr.2.2.1,hl.2.2.2,hr.2.2.2]
  have e:normMax (Z:M) Z=Z:=by unfold normMax;split <;> rfl
  rw [e]
  exact ⟨rfl,rfl,rfl⟩
theorem fundZeroInfo : ZeroInfo (Z:M) (at2 fundReceiptPR Z Z) := by
  refine ⟨fundReceiptAccepted Z Z validZero,?_⟩
  rw [fundReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (Z:M) Z (fundM Z Z) Z Z Z Z
  rw [ht,hb,hbase,fundZero]
  exact ⟨rfl,rfl,rfl⟩
theorem fundOneInfo : ZeroInfo (consN (Z:M) Z) (at2 fundReceiptPR (consN Z Z) Z) := by
  refine ⟨fundReceiptAccepted _ _ (singletonValid _ validZero),?_⟩
  rw [fundReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (Z:M) (consN Z Z) (fundM (consN Z Z) Z) Z Z Z Z
  rw [ht,hb,hbase,fundCons,ite_eq_left rfl,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl⟩
theorem omegaZeroInfo {e s:M}(h:ZeroInfo e s):
    let t:=at1 omegaReceiptPR s
    stepAccept t∧topM t=consN e Z∧bottomM t=consN Z Z∧baseM t=Z := by
  dsimp only
  refine ⟨omegaReceiptAccepted s h.1,?_⟩
  rw [omegaReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (lit 3:M) (consN (topM s) Z) (consN (bottomM s) Z) (baseM s) Z s Z
  rw [ht,hb,hbase,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨rfl,rfl,rfl⟩
theorem prefixZeroInfo {e r s:M}(h:ZeroInfo r s)(v:validM (consN e r)=O):
    let t:=at2 prefixReceiptPR (consN e Z) s
    stepAccept t∧topM t=consN e r∧bottomM t=consN e Z∧baseM t=Z := by
  dsimp only
  have vE:validM e=O:=(validParts _ _ v).1
  refine ⟨prefixReceiptAccepted _ _ h.1 ?_ ?_,?_⟩
  · rw [h.2.1,appendCons,appendZero];exact v
  · rw [h.2.2.1,appendRightZero];exact singletonValid _ vE
  · rw [prefixReceiptExact]
    obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (lit 2:M) (appendM (consN e Z) (topM s)) (appendM (consN e Z) (bottomM s)) (baseM s) (consN e Z) s Z
    rw [ht,hb,hbase,h.2.1,h.2.2.1,h.2.2.2,appendCons,appendZero,appendRightZero]
    exact ⟨rfl,rfl,rfl⟩
/-- Literal, uniformly primitive recursive base-zero step-down
receipt to zero, proved for every legal *internal* CNF code. The
recursion is numerical course-of-values on the immediate exponent
and tail, not recursion along the ordinal. -/
theorem zeroReceiptInfo (a:M)(v:validM a=O):ZeroInfo a (zeroReceipt a) := by
  apply (zeroInfoCheckExact a).mp _ v
  apply strongBool1
  intro a ih
  apply (zeroInfoCheckExact a).mpr
  intro h
  rcases splitWord a with z|⟨e,r,eq⟩
  · rw [z,zeroReceiptZero]
    exact fundZeroInfo
  · rw [eq] at h ⊢
    have ve:validM e=O:=(validParts _ _ h).1
    have vr:validM r=O:=(validParts _ _ h).2.1
    have he:ZeroInfo e (zeroReceipt e):=(zeroInfoCheckExact e).mp (ih e (eq ▸ leSucc (fstSmall e r))) ve
    have hr:ZeroInfo r (zeroReceipt r):=(zeroInfoCheckExact r).mp (ih r (eq ▸ consGrows e r)) vr
    rw [zeroReceiptCons]
    exact composeInfo (prefixZeroInfo hr h) (composeInfo (omegaZeroInfo he) fundOneInfo)
#print axioms zeroReceiptInfo
end Aperture.PRA.LiteralDiagonal.StepDown
