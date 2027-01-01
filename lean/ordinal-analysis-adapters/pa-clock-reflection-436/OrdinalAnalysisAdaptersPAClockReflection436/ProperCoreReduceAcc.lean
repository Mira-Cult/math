import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreIntro
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open PALogic.Spec.PA.Signed Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo plusOnMesh stepOrder)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem properReduceIntro (leaf:PR 1)(A l r:M)(hl:properCore leaf l)(hr:properCore leaf r)
    (v:signedValid A)(degree:Z<ₚcutRank A)
    (t:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (mesh:validM (appendM (ordM l) (ordM r))=O):
    properCore leaf (logicalReduceM A l r) := by
  have lf:=properCoreFields _ _ hl
  have rf:=properCoreFields _ _ hr
  let p:=logicalReduceM A l r
  have f:=logicalReduceFields A l r
  have pf:=nodeFields (lit 5:M) (sequentCut A (endM l) (endM r)) (Aperture.PRA.LiteralDiagonal.Model.plusM (ordM l) (ordM r))
    (normMax (P (cutRank A)) (normMax (cutM l) (cutM r))) O A Z l r
  rw [←logicalReduceExact] at pf
  apply (properCoreRoster _ _).mpr
  refine ⟨?_,?_,.inr f.2.2.2,.inr (.inr (.inr (.inr (.inl ?_))))⟩
  · rw [f.2.1,plusOnMesh _ _ mesh];exact mesh
  · rw [f.2.1,plusOnMesh _ _ mesh]
    have nz:ordM r≠Z:=by intro q;rw [q,lessZeroRight] at rf;exact Equations.nz _ rf.2.1.symm
    have inc:=appendLess (ordM l) Z (ordM r) (lessZeroLeft _ nz)
    rw [appendRightZero] at inc
    exact lessTrans _ _ _ lf.2.1 inc
  simp only [logicalReductionG,holdsM,eqSelf,oneBit]
  unfold at1
  simp only [oneE,twoE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual]
  change at1 tag p=lit 5∧(at1 leftP p<ₚp∧properCore leaf (at1 leftP p))∧
    (at1 rightP p<ₚp∧properCore leaf (at1 rightP p))∧signedValid (at1 dataP p)∧
    Z<ₚcutRank (at1 dataP p)∧
    (at1 logicalRedTag p=lit 2∨at1 logicalRedTag p=lit 4∨at1 logicalRedTag p=lit 5)∧
    validM (appendM (ordM (at1 leftP p)) (ordM (at1 rightP p)))=O∧
    logicalReduceM (at1 dataP p) (at1 leftP p) (at1 rightP p)=p
  rw [pf.1,pf.2.2.2.2.2.1,pf.2.2.2.2.2.2.2.1,pf.2.2.2.2.2.2.2.2]
  have view:at1 logicalRedTag p=viewTag A Z:=by
    unfold logicalRedTag at1
    simp only [oneE,twoE,fE,Equations.zero]
    change viewTag (at1 dataP p) Z=_
    rw [pf.2.2.2.2.2.1]
  rw [view]
  have left:l<ₚp:=by unfold p;rw [logicalReduceExact];exact coreLeftLt _ _ _ _ _ _ _ _ _ (leSucc (leZ _))
  have right:r<ₚp:=by unfold p;rw [logicalReduceExact];exact coreRightLt _ _ _ _ _ _ _ _ _ (leSucc (leZ _))
  exact ⟨rfl,⟨left,hl⟩,⟨right,hr⟩,v,degree,t,mesh,rfl⟩

noncomputable def accEnd (n w:M):M:=if n=Z then w else consN (pairN (lit 3) (P n)) w
def actualAcc (n s p:M):M:=at3 accNodePR n s p
theorem actualAccExact (n s p:M):
    actualAcc n s p=nodeM (lit 2) (accEnd n (endM p)) (Aperture.PRA.LiteralDiagonal.StepDown.topM s)
      (cutM p) (accM p) n s p Z := by
  unfold actualAcc accNodePR accEndPR accEnd at3 absentPR
  simp only [nodeExact,constE,oneE,Equations.proj,Equations.zero,chooseE,incE,pairE,predE]
  have v0:push n (push s (push p Fin.elim0)) 0=n:=rfl
  have v1:push n (push s (push p Fin.elim0)) 1=s:=rfl
  have v2:push n (push s (push p Fin.elim0)) 2=p:=rfl
  rw [v0,v1,v2]
  by_cases z:n=Z
  · rw [z,condZ,ite_eq_left rfl];rfl
  · rw [condNZ z,ite_eq_right z];rfl
theorem actualAccFields (n s p:M):
    endM (actualAcc n s p)=accEnd n (endM p)∧
    ordM (actualAcc n s p)=Aperture.PRA.LiteralDiagonal.StepDown.topM s∧
    cutM (actualAcc n s p)=cutM p∧accM (actualAcc n s p)=accM p := by
  rw [actualAccExact]
  exact ⟨(nodeFields _ _ _ _ _ _ _ _ _).2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.2.1⟩

theorem properAccIntro (leaf:PR 1)(n s p top:M)(hp:properCore leaf p)
    (hs:ReceiptInfo s top (appendM (ordM p) (consN Z Z)) (guardBase (accEnd n (endM p)) (accM p))):
    properCore leaf (actualAcc n s p) := by
  have old:=properCoreFields _ _ hp
  have f:=actualAccFields n s p
  have pf:=nodeFields (lit 2:M) (accEnd n (endM p)) (Aperture.PRA.LiteralDiagonal.StepDown.topM s) (cutM p) (accM p) n s p Z
  rw [←actualAccExact] at pf
  have vt:=((Aperture.PRA.LiteralDiagonal.StepDown.stepLocal s).mp hs.1).1
  have w:=stepOrder s hs.1
  rw [hs.2.2.1] at w
  have inc:=ordinalIncrementStrict (ordM p)
  have big:lessM (consN Z Z) (Aperture.PRA.LiteralDiagonal.StepDown.topM s)=O:=by
    rcases w with e|lt
    · exact lessTrans _ _ _ old.2.1 (e ▸ inc)
    · exact lessTrans _ _ _ old.2.1 (lessTrans _ _ _ inc lt)
  apply (properCoreRoster _ _).mpr
  refine ⟨?_,?_,?_,.inr (.inl ?_)⟩
  · rw [f.2.1];exact vt
  · rw [f.2.1];exact big
  · rw [f.2.2.2];exact old.2.2
  simp only [accG,holdsM,eqSelf,oneBit,leGuard]
  unfold at1
  simp only [oneE,twoE,Equations.proj,constE,Equations.zero,incOrdinal,incE,pairE,Aperture.PRA.Packed.Parametric.threeEActual]
  change at1 tag (actualAcc n s p)=lit 2∧
    (at1 leftP (actualAcc n s p)<ₚactualAcc n s p∧properCore leaf (at1 leftP (actualAcc n s p)))∧
    Aperture.PRA.LiteralDiagonal.StepDown.stepAccept (at1 auxP (actualAcc n s p))∧
    Aperture.PRA.LiteralDiagonal.StepDown.bottomM (at1 auxP (actualAcc n s p))=appendM (ordM (at1 leftP (actualAcc n s p))) (consN Z Z)∧
    ((Aperture.PRA.LiteralDiagonal.StepDown.baseM (at1 auxP (actualAcc n s p))=
      at1 (guardParam endP accP) (actualAcc n s p))∨
      Aperture.PRA.LiteralDiagonal.StepDown.baseM (at1 auxP (actualAcc n s p))<ₚ
      at1 (guardParam endP accP) (actualAcc n s p))∧
    actualAcc (at1 dataP (actualAcc n s p)) (at1 auxP (actualAcc n s p)) (at1 leftP (actualAcc n s p))=actualAcc n s p
  rw [pf.1,pf.2.2.2.2.2.1,pf.2.2.2.2.2.2.1,pf.2.2.2.2.2.2.2.1]
  have eq:at1 (guardParam endP accP) (actualAcc n s p)=guardBase (accEnd n (endM p)) (accM p):=by
    unfold guardParam guardBase at1 at2
    simp only [chooseE,oneE,incE,Equations.proj]
    change cond (accM (actualAcc n s p)) (resourceBound (endM (actualAcc n s p)))
      (power3 (S (resourceBound (endM (actualAcc n s p)))))=_
    rw [f.1,f.2.2.2]
    unfold guardParam
    simp only [chooseE,oneE,incE,Equations.proj]
    rfl
  rw [eq]
  have left:p<ₚactualAcc n s p:=by rw [actualAccExact];exact coreLeftLt _ _ _ _ _ _ _ _ _ (leSucc (leZ _))
  exact ⟨rfl,⟨left,hp⟩,hs.1,hs.2.2.1,(ltOrEq hs.2.2.2).elim Or.inr Or.inl,rfl⟩
#print axioms properReduceIntro
#print axioms actualAccFields
#print axioms properAccIntro
end PALogic.Spec.PA.Signed.Preproof
