import FiniteOrderCollapsing.PRA.LazyPRAGeometryShapeOps
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}

def shapeWPR (x : PR k) := guardAll [bitEq (one shapePR x) (numPR 1),bitLe (field 0 x) (numPR 3)] (numPR 1)
def shapeEnvPR (x : PR k) := guardAll [bitEq (one shapePR x) (numPR 1),bitLe (numPR 4) (field 0 x)] (numPR 1)
def shapeKArgPR : PR 2 := guardAll [shapeEnvPR (field 2 (.proj 0)),bitEq (PRCourse.prev (field 5 (.proj 0))) (numPR 1)] (numPR 1)
def shapeKFnPR : PR 2 := guardAll [shapeWPR (field 1 (field 1 (.proj 0))),bitEq (PRCourse.prev (field 4 (.proj 0))) (numPR 1)] (numPR 1)
def shapeKMorePR : PR 2 := guardAll [shapeWPR (field 3 (.proj 0)),bitEq (PRCourse.prev (field 7 (.proj 0))) (numPR 1)] (numPR 1)
def shapeKStepPR : PR 2 := dispatch (field 0 (.proj 0)) 0 [numPR 1,shapeKArgPR,shapeKFnPR,shapeKMorePR]
def shapeKPR := PRCourse.course shapeKStepPR
def shapeKM (k : M) := PRCourse.courseM shapeKStepPR k
def shapeShadowPR : PR 1 :=
  let s : PR 1 := .proj 0
  dispatch (field 0 s) 0 [
    guardAll [shapeEnvPR (field 2 s),bitEq (one shapeKPR (field 5 s)) (numPR 1)] (numPR 1),
    guardAll [shapeWPR (field 1 s),shapeWPR (field 2 s),bitEq (one shapeKPR (field 6 s)) (numPR 1)] (numPR 1),
    guardAll [shapeWPR (field 1 (field 1 s)),bitEq (one shapeKPR (field 2 s)) (numPR 1)] (numPR 1)]
def shapeShadowM (s : M) := at1 shapeShadowPR s

theorem shapeWE (x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (shapeWPR x) xs=O ↔ shapeW (Aperture.PRA.eval x xs) := by
  unfold shapeWPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitLeE,bitNonzero,numPRE,oneE,fieldE',numPRE]
  rfl
theorem shapeEnvE (x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (shapeEnvPR x) xs=O ↔ shapeEnv (Aperture.PRA.eval x xs) := by
  unfold shapeEnvPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitLeE,bitNonzero,numPRE,oneE,fieldE',numPRE]
  rfl

theorem shapeWNonzero (x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (shapeWPR x) xs≠Z ↔ shapeW (Aperture.PRA.eval x xs) := by
  rw [← shapeWE]
  rcases guardBitM [bitEq (one shapePR x) (numPR 1),bitLe (field 0 x) (numPR 3)] xs with h|h
  · rw [show Aperture.PRA.eval (shapeWPR x) xs=Z from h]
    exact iff_of_false (fun e => e rfl) (fun e => Equations.nz _ e.symm)
  · rw [show Aperture.PRA.eval (shapeWPR x) xs=O from h]
    exact iff_of_true (Equations.nz _) rfl

theorem shapeEnvNonzero (x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (shapeEnvPR x) xs≠Z ↔ shapeEnv (Aperture.PRA.eval x xs) := by
  rw [← shapeEnvE]
  rcases guardBitM [bitEq (one shapePR x) (numPR 1),bitLe (numPR 4) (field 0 x)] xs with h|h
  · rw [show Aperture.PRA.eval (shapeEnvPR x) xs=Z from h]
    exact iff_of_false (fun e => e rfl) (fun e => Equations.nz _ e.symm)
  · rw [show Aperture.PRA.eval (shapeEnvPR x) xs=O from h]
    exact iff_of_true (Equations.nz _) rfl

theorem shapeKSelect (k : M) : shapeKM k=
  selectM (fieldM 0 k) 0 [O,at2 shapeKArgPR k (PRCourse.tableM shapeKStepPR k),
    at2 shapeKFnPR k (PRCourse.tableM shapeKStepPR k),at2 shapeKMorePR k (PRCourse.tableM shapeKStepPR k)] := by
  unfold shapeKM
  rw [PRCourse.courseEqM]
  unfold at2 shapeKStepPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,numPRE,O,lit]
 
theorem shapeKDone : shapeKM (nodeM 0 [] : M)=O := by
  rw [shapeKSelect]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
theorem shapeKArg (x env p post l : M) :
    shapeKM (nodeM 1 [x,env,p,post,l])=O ↔ shapeEnv env ∧ shapeKM l=O := by
  rw [shapeKSelect]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
  unfold shapeKArgPR at2
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [shapeEnvNonzero,bitEqE,bitNonzero,numPRE]
  have h := modelPrevNode shapeKStepPR 1 [x,env,p,post,l] 5 l rfl
  unfold at2 at h
  rw [h]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl
theorem shapeKFn (f p post l : M) :
    shapeKM (nodeM 2 [f,p,post,l])=O ↔ shapeAnswer f ∧ shapeKM l=O := by
  rw [shapeKSelect]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
  unfold shapeKFnPR at2
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [shapeWNonzero,bitEqE,bitNonzero,numPRE]
  have h := modelPrevNode shapeKStepPR 2 [f,p,post,l] 4 l rfl
  unfold at2 at h
  rw [h]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl
theorem shapeKMore (n j f p r post l : M) :
    shapeKM (nodeM 3 [n,j,f,p,r,post,l])=O ↔ shapeW f ∧ shapeKM l=O := by
  rw [shapeKSelect]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
  unfold shapeKMorePR at2
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [shapeWNonzero,bitEqE,bitNonzero,numPRE]
  have h := modelPrevNode shapeKStepPR 3 [n,j,f,p,r,post,l] 7 l rfl
  unfold at2 at h
  rw [h]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

theorem shapeShadowEval (e env p post l : M) :
    shapeShadowM (evalStateM e env p post l)=O ↔ shapeEnv env ∧ shapeKM l=O := by
  unfold shapeShadowM at1 shapeShadowPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,evalStateM,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true,List.map_cons,List.map_nil]
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [shapeEnvNonzero,bitEqE,bitNonzero,numPRE,oneE]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl
theorem shapeShadowCall (f x p r post l : M) :
    shapeShadowM (callStateM f x p r post l)=O ↔ shapeW f ∧ shapeW x ∧ shapeKM l=O := by
  unfold shapeShadowM at1 shapeShadowPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,callStateM,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self,List.map_cons,List.map_nil]
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [shapeWNonzero,shapeWNonzero,bitEqE,bitNonzero,numPRE,oneE]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl
theorem shapeShadowRet (a l : M) :
    shapeShadowM (retStateM a l)=O ↔ shapeAnswer a ∧ shapeKM l=O := by
  unfold shapeShadowM at1 shapeShadowPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,retStateM,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,List.map_cons,List.map_nil]
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [shapeWNonzero,bitEqE,bitNonzero,numPRE,oneE]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

#print axioms shapeKArg
#print axioms shapeKFn
#print axioms shapeKMore
#print axioms shapeShadowEval
#print axioms shapeShadowCall
#print axioms shapeShadowRet
end
end FiniteTrace.LazyNumeric

