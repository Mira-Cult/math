import FiniteOrderCollapsing.PRA.LazyPRASemanticK
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def semEvalStatePR : PR 2 :=
 let m : PR 2 := .proj 0
 let s : PR 2 := .proj 1
 let e := field 1 s
 let env := field 2 s
 let p := field 3 s
 let post := field 4 s
 let k := field 5 s
 let ev := one majorPR env
 let out := two semExpectedPR k m
 guardAll [bitEq (getCostPR (rootPR m) p) (evalCostPR e ev),semEnvPR env,one expressionPR e,
   bitLe (one widthPR e) (one widthCode ev),out,bitEq (two backwardChainPR post (one pred out)) (descPR 1 [e,ev])] (numPR 1)

def semCallStatePR : PR 2 :=
 let m : PR 2 := .proj 0
 let s : PR 2 := .proj 1
 let f := field 1 s
 let x := field 2 s
 let p := field 3 s
 let r := field 4 s
 let post := field 5 s
 let k := field 6 s
 let c0 := getCostPR (rootPR m) p
 let c := one pred c0
 let fd := field 1 c
 let xd := field 2 c
 let fv := one majorPR f
 let xv := one majorPR x
 let out := two semExpectedPR k m
 guardAll [bitEq c0 (callCostPR fd xd),bitEq (two verifyPR (field 1 r) fd) (inc fv),
   bitEq (two verifyPR (field 2 r) xd) (inc xv),semWPR f,semWPR x,out,
   bitEq (two backwardChainPR post (one pred out)) (descPR 3 [fv,xv])] (numPR 1)

def semRetStatePR : PR 2 :=
 let m : PR 2 := .proj 0
 let s : PR 2 := .proj 1
 let a := field 1 s
 let k := field 2 s
 let out := two semExpectedPR k m
 guardAll [out,semOKPR a (one pred out)] (numPR 1)

def semShadowPR : PR 2 := dispatch (field 0 (.proj 1 : PR 2)) 0 [semEvalStatePR,semCallStatePR,semRetStatePR]
def semShadowM (m s : M) := at2 semShadowPR m s

def semEvalStateM (m e env p post k : M) :=
 pathCostM (rootCostM m) p=evalCostM e (majorM env) ∧ semEnv env ∧ exprOKM e ∧
 widthM e≤ₚ width (majorM env) ∧ semExpectedM k m≠Z ∧
 backChainM post (P (semExpectedM k m))=S (nodeM 1 [e,majorM env])
def semCallStateM (m f x p r post k : M) :=
 callPathM (rootCostM m) p r (majorM f) (majorM x) ∧ semW f ∧ semW x ∧ semExpectedM k m≠Z ∧
 backChainM post (P (semExpectedM k m))=S (nodeM 3 [majorM f,majorM x])
def semRetStateM (m a k : M) :=
 semExpectedM k m≠Z ∧ semOK a (P (semExpectedM k m))

theorem semShadowSelectM (m s : M) : semShadowM m s=selectM (fieldM 0 s) 0 [
  at2 semEvalStatePR m s,at2 semCallStatePR m s,at2 semRetStatePR m s] := by
  unfold semShadowM at2 semShadowPR
  simp only [dispatchAllE,List.map_cons,List.map_nil,fieldE',Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]


theorem semEvalStateE (m e env p post k : M) :
    semShadowM m (evalStateM e env p post k)=O ↔ semEvalStateM m e env p post k := by
  rw [semShadowSelectM]
  simp only [evalStateM,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
  unfold at2 semEvalStatePR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,semEnvNE,bitLeE,bitNonzero,bitEqE,bitNonzero]
  simp only [getCostE,rootE,evalCostE,descE,mkPRE,List.map_cons,List.map_nil,twoE,oneE,predE,fieldE',Equations.proj,push,
    Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

theorem semCallStateE (m f x p r post k : M) :
    semShadowM m (callStateM f x p r post k)=O ↔ semCallStateM m f x p r post k := by
  rw [semShadowSelectM]
  simp only [callStateM,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]
  unfold at2 semCallStatePR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitEqE,bitNonzero,bitEqE,bitNonzero,semWNE,semWNE,bitEqE,bitNonzero]
  simp only [getCostE,rootE,callCostE,descE,mkPRE,List.map_cons,List.map_nil,twoE,oneE,predE,incE,fieldE',Equations.proj,push,
    Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  let c := P (pathCostM (rootCostM m) p)
  change pathCostM (rootCostM m) p=callCostM (fieldM 1 c) (fieldM 2 c) ∧
    verifyM (fieldM 1 r) (fieldM 1 c)=S (majorM f) ∧ verifyM (fieldM 2 r) (fieldM 2 c)=S (majorM x) ∧
    semW f ∧ semW x ∧ semExpectedM k m≠Z ∧
    backChainM post (P (semExpectedM k m))=S (nodeM 3 [majorM f,majorM x]) ↔ _
  unfold semCallStateM callPathM
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩;exact ⟨⟨h0,h1,h2⟩,h3,h4,h5,h6⟩
  · rintro ⟨⟨h0,h1,h2⟩,h3,h4,h5,h6⟩;exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

theorem semRetStateE (m a k : M) :
    semShadowM m (retStateM a k)=O ↔ semRetStateM m a k := by
  rw [semShadowSelectM]
  simp only [retStateM,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false]
  unfold at2 semRetStatePR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [semOKNE]
  simp only [twoE,oneE,predE,fieldE',Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,
    fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

#print axioms semEvalStateE
#print axioms semCallStateE
#print axioms semRetStateE
end
end FiniteTrace.LazyNumeric

