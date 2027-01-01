import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreGuard
import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptMesh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open PALogic.Spec.PA.Signed Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open Aperture.PRA.LiteralDiagonal.StepDown (validConsOf singletonValid)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def appendOneTest :PR 1 := eqIf (one validCode (.proj 0)) (constant 1)
  (one validCode (incOrdinal (.proj 0))) (constant 1)
theorem appendOneTestExact (a:M):at1 appendOneTest a=O↔validM a=O→validM (appendM a (consN Z Z))=O := by
  unfold appendOneTest incOrdinal at1
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero,incE,pairE]
  change (if validM a=O then validM (appendM a (consN Z Z)) else O)=O↔_
  by_cases h:validM a=O <;> simp [h]
theorem appendOneValid (a:M)(v:validM a=O):validM (appendM a (consN Z Z))=O := by
  apply (appendOneTestExact a).mp _ v
  apply strongBool1
  intro a ih
  apply (appendOneTestExact a).mpr
  intro h
  rcases splitWord a with z|⟨e,r,eq⟩
  · rw [z,appendZero];exact singletonValid _ validZero
  · rw [eq,appendCons]
    have hv:=validParts e r (eq ▸ h)
    have recH:validM (appendM r (consN Z Z))=O:=(appendOneTestExact r).mp (ih r (eq ▸ consGrows e r)) hv.2.1
    refine validConsOf _ _ hv.1 recH (.inr ?_)
    by_cases rz:r=Z
    · rw [rz,appendZero,headCons,lessZeroRight]
    · rw [appendHead _ _ rz]
      exact hv.2.2.resolve_left rz
theorem maxBit (a b:M)(ha:a=Z∨a=O)(hb:b=Z∨b=O):normMax a b=Z∨normMax a b=O := by
  unfold normMax;split <;> assumption

theorem properCutIntro (leaf:PR 1)(A l r:M)(hl:properCore leaf l)(hr:properCore leaf r)
    (v:signedValid A)(eq:ordM l=ordM r):properCore leaf (logicalCutM A l r) := by
  have lf:=properCoreFields leaf l hl
  have rf:=properCoreFields leaf r hr
  let p:=logicalCutM A l r
  have f:=logicalCutFields A l r
  have pf:=nodeFields (lit 3:M) (sequentCut A (endM l) (endM r)) (appendM (ordM l) (consN Z Z))
    (normMax (cutRank A) (normMax (cutM l) (cutM r))) (normMax (accM l) (accM r)) A Z l r
  rw [←logicalCutExact] at pf
  change properCore leaf p
  apply (properCoreRoster _ _).mpr
  refine ⟨?_,?_,?_,.inr (.inr (.inl ?_))⟩
  · rw [f.2.1];exact appendOneValid _ lf.1
  · rw [f.2.1];exact lessTrans _ _ _ lf.2.1 (ordinalIncrementStrict _)
  · rw [f.2.2.2];exact maxBit _ _ lf.2.2 rf.2.2
  simp only [logicalCutG,holdsM,eqSelf,oneBit]
  unfold at1
  simp only [oneE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual]
  change at1 tag p=lit 3∧(at1 leftP p<ₚp∧properCore leaf (at1 leftP p))∧(at1 rightP p<ₚp∧properCore leaf (at1 rightP p))∧
    signedValid (at1 dataP p)∧ordM (at1 leftP p)=ordM (at1 rightP p)∧logicalCutM (at1 dataP p) (at1 leftP p) (at1 rightP p)=p
  rw [pf.1,pf.2.2.2.2.2.1,pf.2.2.2.2.2.2.2.1,pf.2.2.2.2.2.2.2.2]
  have left:l<ₚp:=by unfold p;rw [logicalCutExact];exact coreLeftLt _ _ _ _ _ _ _ _ _ (leSucc (leZ _))
  have right:r<ₚp:=by unfold p;rw [logicalCutExact];exact coreRightLt _ _ _ _ _ _ _ _ _ (leSucc (leZ _))
  exact ⟨rfl,⟨left,hl⟩,⟨right,hr⟩,v,eq,rfl⟩

theorem properInvertIntro (leaf:PR 1)(i B p:M)(h:properCore leaf p)(v:signedValid B)
    (t:viewTag B i=O∨viewTag B i=lit 3∨viewTag B i=lit 5):
    properCore leaf (logicalInvert i B p) := by
  have f:=logicalInvertFields i B p
  have pf:=nodeFields (lit 4:M) (inversionEnd i B (endM p)) (ordM p) (cutM p) O B i p Z
  rw [←logicalInvertExact] at pf
  have old:=properCoreFields _ _ h
  apply (properCoreRoster _ _).mpr
  refine ⟨?_,?_,?_,.inr (.inr (.inr (.inl ?_)))⟩
  · rw [f.2.1];exact old.1
  · rw [f.2.1];exact old.2.1
  · exact .inr f.2.2.2
  simp only [logicalInversionG,holdsM,eqSelf,oneBit]
  unfold at1
  simp only [oneE,Equations.proj,constE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual]
  change at1 tag (logicalInvert i B p)=lit 4∧
    (at1 leftP (logicalInvert i B p)<ₚlogicalInvert i B p∧properCore leaf (at1 leftP (logicalInvert i B p)))∧
    signedValid (at1 dataP (logicalInvert i B p))∧
    (at1 logicalInvTag (logicalInvert i B p)=O∨at1 logicalInvTag (logicalInvert i B p)=lit 3∨at1 logicalInvTag (logicalInvert i B p)=lit 5)∧
    logicalInvert (at1 auxP (logicalInvert i B p)) (at1 dataP (logicalInvert i B p)) (at1 leftP (logicalInvert i B p))=logicalInvert i B p
  rw [pf.1,pf.2.2.2.2.2.1,pf.2.2.2.2.2.2.1,pf.2.2.2.2.2.2.2.1]
  have view:at1 logicalInvTag (logicalInvert i B p)=viewTag B i:=by
    unfold logicalInvTag at1
    simp only [oneE,twoE,fE]
    change viewTag (at1 dataP (logicalInvert i B p)) (at1 auxP (logicalInvert i B p))=_
    rw [pf.2.2.2.2.2.1,pf.2.2.2.2.2.2.1]
  rw [view]
  have le:p<ₚlogicalInvert i B p:=by rw [logicalInvertExact];exact coreLeftLt _ _ _ _ _ _ _ _ _ (leSucc (leZ _))
  exact ⟨rfl,⟨le,h⟩,v,t,rfl⟩

theorem properEliminateIntro (leaf:PR 1)(p:M)(h:properCore leaf p):properCore leaf (eliminate p) := by
  have old:=properCoreFields _ _ h
  have f:=eliminateFields p
  have e:eliminate p=nodeM (lit 6) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z:=by
    unfold eliminate eliminatePR at1 omegaOrdinal
    simp only [nodeExact,constE,oneE,Equations.proj,Equations.zero,incE,pairE,predE]
    rfl
  have pf:=nodeFields (lit 6:M) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z
  rw [←e] at pf
  apply (properCoreRoster _ _).mpr
  refine ⟨?_,?_,?_,.inr (.inr (.inr (.inr (.inr (.inl ?_)))))⟩
  · rw [show ordM (eliminate p)=consN (ordM p) Z from f.2.1];exact singletonValid _ old.1
  · rw [show ordM (eliminate p)=consN (ordM p) Z from f.2.1]
    have nz:ordM p≠Z:=by intro z;rw [z,lessZeroRight] at old;exact Equations.nz _ old.2.1.symm
    exact headLower _ _ _ _ (lessZeroLeft _ nz)
  · exact .inr f.2.2.2
  simp only [logicalEliminationG,holdsM,eqSelf]
  unfold at1
  simp only [oneE,Equations.proj,constE]
  change at1 tag (eliminate p)=lit 6∧
    (at1 leftP (eliminate p)<ₚeliminate p∧properCore leaf (at1 leftP (eliminate p)))∧
    eliminate (at1 leftP (eliminate p))=eliminate p
  rw [pf.1,pf.2.2.2.2.2.2.2.1]
  have le:p<ₚeliminate p:=by rw [e];exact coreLeftLt _ _ _ _ _ _ _ _ _ (leSucc (leZ _))
  exact ⟨rfl,⟨le,h⟩,rfl⟩
#print axioms appendOneValid
#print axioms properCutIntro
#print axioms properInvertIntro
#print axioms properEliminateIntro
end PALogic.Spec.PA.Signed.Preproof
