import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPGenInversion
import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipal
import OrdinalAnalysisAdaptersPAModel436.PAModelSubComposeFree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] checkedPR formHeightPR formValidPR formSubPR safePR

/-- Raw source induction axiom's actual body, variable and guards are
exposed by the same PR field machine as MP/gen. No truth assumption. -/
theorem acceptedInductionMachine (d f:M)(h:VProof d f)(tag:F (G d)=lit 18):
    let x:=sourceField 0 d
    let p:=sourceField 1 d
    VForm p∧at2 safePR (G p) (pairN x zeroN)≠Z∧
      at2 safePR (G p) (pairN x (succN (varN x)))≠Z∧
      G f=impN (substN (G p) x zeroN) (impN (allN x (impN (G p) (substN (G p) x (succN (varN x))))) (allN x (G p)))∧F d=O := by
  dsimp only
  obtain ⟨hd,hr,hf⟩:=proofRead h
  let w:=G (G d)
  have dw:pairN (lit 18) w=G d:=by rw [←tag];exact decodePair _
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 18) w)
  let v:=vec (pairN (lit 18) w) s
  have er:eval (rule 18) v=pairN (F d) (G f):=by
    dsimp [v,s];rw [←rawRowRuleModel 18 (by decide),dw,hr]
  have ok:eval (rule 18) v≠Z:=by
    intro z
    have e:=congrArg F (er.symm.trans z);rw [fstPair,fstZ] at e;exact hd e
  let A:=raw (fld 1:PR 2)
  let X:=fld 0
  let Zt:=PALogic.Spec.PA.Certificate.NumericalCheck.zero (k:=2)
  let St:=PALogic.Spec.PA.Certificate.NumericalCheck.succ (PALogic.Spec.PA.Certificate.NumericalCheck.var X)
  change eval (checked 2 [formOK (fld 1),safe A X Zt,safe A X St] (constant 1)
    (imp (subst A X Zt) (imp (all X (imp A (subst A X St))) (all X A)))) v≠Z at ok
  obtain ⟨len,gs,row⟩:=checkedRawRead 18 2 w s _ _ _ ok
  obtain ⟨x,p,eq⟩:=wordLengthTwo w len
  have ve:v=rowVec 18 [x,p]:=by dsimp [v,s,rowVec,parentCode];rw [eq]
  have pv:VForm p:=by
    have g:=gs (formOK (fld 1)) (by simp)
    change eval (formOK (fld 1)) v≠Z at g
    rw [ve,formOKModel,rowFld] at g;exact canonicalFormNonzero p g
  have zs:at2 safePR (G p) (pairN x zeroN)≠Z:=by
    have g:=gs (safe A X Zt) (by simp)
    change eval (safe A X Zt) v≠Z at g
    unfold safe A X Zt PALogic.Spec.PA.Certificate.NumericalCheck.zero at g
    rw [twoE,pairE,rawModel,taggedModel,Equations.zero,ve,rowFld,rowFld] at g
    exact g
  have ss:at2 safePR (G p) (pairN x (succN (varN x)))≠Z:=by
    have g:=gs (safe A X St) (by simp)
    change eval (safe A X St) v≠Z at g
    unfold safe A X St PALogic.Spec.PA.Certificate.NumericalCheck.succ PALogic.Spec.PA.Certificate.NumericalCheck.var at g
    rw [twoE,pairE,rawModel,taggedModel,taggedModel,ve,rowFld,rowFld] at g
    exact g
  have E:at1 rows (G d)=pairN O (impN (substN (G p) x zeroN) (impN (allN x (impN (G p) (substN (G p) x (succN (varN x))))) (allN x (G p)))):=by
    rw [←dw,eq];exact indRow x p pv zs ss
  rw [hr] at E
  have ff:=congrArg G E;rw [sndPair,sndPair] at ff
  have hh:=congrArg F E;rw [fstPair,fstPair] at hh
  have par:G d=parentCode 18 [x,p]:=by rw [←dw,eq];rfl
  have sx:sourceField 0 d=x:=sourceFieldOn 0 18 _ _ par
  have sp:sourceField 1 d=p:=sourceFieldOn 1 18 _ _ par
  rw [sx,sp]
  exact ⟨pv,zs,ss,ff,hh⟩

/-- The actual raw induction step instantiated at a numerical n is
literally A(n)→A(n+1), not merely semantically equivalent or alpha
renamed. The existing original numerical substitution is used. -/
theorem inductionStepInstance (x a n:M)(ha:at1 formHeightPR a≠Z):
    instRaw x (impN a (substN a x (succN (varN x)))) n=
      impN (instRaw x a n) (instRaw x a (S n)) := by
  have safe:at2 safePR a (pairN x (varN x))≠Z:=by
    have e:=safeSelf x (varN x) a (fun y hy=>by change at2 varPR (pairN Z x) y=Z;rw [varVar,ite_eq_right hy]) ha
    rw [e];exact Equations.nz _
  have comp:=formComposeFree x (succN (varN x)) x (at1 numeralRaw n) a ha (.inl rfl) safe
  have ts:at2 termSubPR (succN (varN x)) (pairN x (at1 numeralRaw n))=at1 numeralRaw (S n):=by
    change at2 termSubPR (pairN (lit 2) (pairN Z x)) (pairN x (at1 numeralRaw n))=_
    rw [subSucc,subVar,ite_eq_left (show x=x from rfl),numeralRawSucc]
  unfold instRaw substN
  rw [subImp,comp,ts]
theorem inductionBaseInstance (x a:M):instRaw x a Z=substN a x zeroN := by
  unfold instRaw substN
  rw [numeralRawZero]
theorem inductionInstanceValidRank (x a n:M)(ha:at1 formHeightPR a≠Z):
    at1 formHeightPR (instRaw x a n)≠Z∧at1 logicalSizePR (instRaw x a n)=at1 logicalSizePR a := by
  exact ⟨principalAllBranchValid x a n ha,logicalSizeSub _ _ _ ha⟩
#print axioms acceptedInductionMachine
#print axioms inductionStepInstance
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
