import OrdinalAnalysisAdaptersPAClockReflection436.OmegaTraceLift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

attribute [local irreducible] dataPR
def parameterCheck :PR 2:=
  let a:=PR.proj (0:Fin 2)
  let dm:=two dataPR a (one first (.proj 1))
  let dn:=two dataPR a (one second (.proj 1))
  eqIf (one first dm) (one first dn)
    (chooseZero (one first dm) (constant 1) (eqIf (one second dm) (one second dn) (constant 1) .zero)) .zero
theorem parameterCheckExact (a m n:M):at2 parameterCheck a (pairN m n)=O↔
    succM a m=succM a n∧(succM a m≠Z→fundM a m=fundM a n) := by
  unfold parameterCheck at2
  rw [eqIfE']
  simp only [twoE,oneE,Equations.proj,fE,gE,constE,Equations.zero]
  change (if succM a (F (pairN m n))=succM a (G (pairN m n)) then _ else (Z:M))=O↔_
  rw [fstPair,sndPair]
  by_cases h:succM a m=succM a n
  · rw [ite_eq_left h,chooseE]
    simp only [oneE,twoE,Equations.proj,fE]
    change cond (succM a (F (pairN m n))) _ _=O↔_
    rw [fstPair]
    by_cases z:succM a m=Z
    · rw [z,condZ,constE];exact ⟨fun _=>⟨z.symm.trans h,fun q=>False.elim (q rfl)⟩,fun _=>rfl⟩
    · rw [condNZ z,eqIfE']
      simp only [oneE,twoE,Equations.proj,gE,constE,Equations.zero]
      change (if fundM a (F (pairN m n))=fundM a (G (pairN m n)) then O else Z)=O↔_
      rw [fstPair,sndPair]
      have hn:succM a n≠Z:=h ▸ z
      by_cases f:fundM a m=fundM a n <;> simp [h,z,hn,f,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [ite_eq_right h]
    simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem succZeroParam (n:M):succM Z n=Z:=by unfold succM;rw [dataZero,fstZ]
theorem succOneParam (n:M):succM (consN Z Z) n=O:=by
  unfold succM
  rw [dataCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_left (show (Z:M)=Z from rfl),fstPair]
theorem succOmegaParam (e n:M)(h:e≠Z):succM (consN e Z) n=Z:=by
  unfold succM
  rw [dataCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_right h,fstPair]
theorem fundOneParam (n:M):fundM (consN Z Z) n=Z:=by
  rw [fundCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_left (show (Z:M)=Z from rfl)]
theorem fundParameterIndependent (a m n:M):
    succM a m=succM a n∧(succM a m≠Z→fundM a m=fundM a n) := by
  apply (parameterCheckExact _ _ _).mp
  apply strongBool parameterCheck (pairN m n)
  intro q ih
  apply (parameterCheckExact _ _ _).mpr
  rcases splitWord q with z|⟨e,r,h⟩
  · rw [z,succZeroParam,succZeroParam,fundZero,fundZero]
    exact ⟨rfl,fun _=>rfl⟩
  · rw [h]
    by_cases rz:r=Z
    · rw [rz]
      by_cases ez:e=Z
      · rw [ez,succOneParam,succOneParam,fundOneParam,fundOneParam]
        exact ⟨rfl,fun _=>rfl⟩
      · rw [succOmegaParam e m ez,succOmegaParam e n ez]
        exact ⟨rfl,fun d=>False.elim (d rfl)⟩
    · have I:=(parameterCheckExact r m n).mp (ih r (h ▸ consGrows e r))
      rw [dataConsRight e r m rz,dataConsRight e r n rz]
      refine ⟨I.1,?_⟩
      intro z
      rw [fundCons,ite_eq_right rz,fundCons,ite_eq_right rz,I.2 z]

theorem terminalAppendSuffix (t p a n:M)(h:fundIter t (appendM p a) n=Z):fundIter t a n=Z := by
  by_contra live
  rw [fundIterPrefixLive _ _ _ _ live] at h
  by_cases z:p=Z
  · rw [z,appendZero] at h;exact live h
  · exact appendNonempty _ _ z h
#print axioms fundParameterIndependent
#print axioms terminalAppendSuffix
end Aperture.PRA.LiteralDiagonal.Model
