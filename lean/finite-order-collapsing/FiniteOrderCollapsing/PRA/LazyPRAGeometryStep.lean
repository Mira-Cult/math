import FiniteOrderCollapsing.PRA.LazyPRAGeometryInvariant
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}

def evalStateM (e env p post l : M) := nodeM 0 [e,env,p,post,l]
def callStateM (f x p r post l : M) := nodeM 1 [f,x,p,r,post,l]
def retStateM (a l : M) := nodeM 2 [a,l]
def posM (p r : M) := nodeM 0 [p,r]
def finishM (post a : M) := at2 finishPR post a
def envGetM (i env : M) := at2 envGetPR i env
def envTakeM (i env : M) := at2 envTakePR i env
def openM (f x r : M) := at3 openPR f (majorM x) r
def answerM (w n : M) := nodeM 0 [w,n]
def shadowStepM (n s : M) := at2 shadowStepPR n s
def markerTagsM (s : M) := at1 literalTagsPR s

theorem shadowEvalE (e env p post l : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (shadowEvalPR e env p post l) xs=S (evalStateM (Aperture.PRA.eval e xs) (Aperture.PRA.eval env xs)
      (Aperture.PRA.eval p xs) (Aperture.PRA.eval post xs) (Aperture.PRA.eval l xs)) := by
  rw [shadowEvalPR,incE,mkPRE];rfl
theorem shadowCallE (f x p r post l : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (shadowCallPR f x p r post l) xs=S (callStateM (Aperture.PRA.eval f xs) (Aperture.PRA.eval x xs)
      (Aperture.PRA.eval p xs) (Aperture.PRA.eval r xs) (Aperture.PRA.eval post xs) (Aperture.PRA.eval l xs)) := by
  rw [shadowCallPR,incE,mkPRE];rfl
theorem shadowRetE (a l : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (shadowRetPR a l) xs=S (retStateM (Aperture.PRA.eval a xs) (Aperture.PRA.eval l xs)) := by
  rw [shadowRetPR,incE,mkPRE];rfl
theorem answerE (w n : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (answerPR w n) xs=answerM (Aperture.PRA.eval w xs) (Aperture.PRA.eval n xs) := by
  rw [answerPR,mkPRE];rfl
theorem posE (p r : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (posPR p r) xs=posM (Aperture.PRA.eval p xs) (Aperture.PRA.eval r xs) := by
  rw [posPR,mkPRE];rfl

theorem ltIfE' (a b u v : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (ltIf a b u v) xs=if Aperture.PRA.eval a xs<ₚ Aperture.PRA.eval b xs then Aperture.PRA.eval u xs else Aperture.PRA.eval v xs := by
  split
  · exact ltIfYes _ _ _ _ _ (by assumption)
  · rename_i h
    rcases leOrLt (Aperture.PRA.eval b xs) (Aperture.PRA.eval a xs) with hh|hh
    · exact ltIfNo _ _ _ _ _ hh
    · exact False.elim (h hh)

def evalOutM (n e env p post k : M) :=
  let b := fieldM 1 e
  let selected := envGetM b env
  selectM (fieldM 0 e) 0 [
    if selected=Z then Z else S (retStateM (finishM post (answerM selected O)) k),
    S (retStateM (finishM post (answerM (nodeM 1 [b,envTakeM (P (widthM b)) env]) O)) k),
    S (evalStateM b env (prefixSlotM p (lit 4) zeroReceiptM) Z (nodeM 1 [fieldM 2 e,env,p,post,k])),
    S (retStateM (finishM post (answerM (nodeM 3 [nodeM 0 [],n,O,nodeM 0 [n]]) O)) k)]

def callOutM (f x p r post k : M) :=
  let o := openM f x r
  let w := fieldM 1 o
  let r' := fieldM 3 o
  let p' := appendM p (fieldM 4 o)
  let post' := appendM (mapM wrapReturnPR (fieldM 5 o)) post
  let a := fieldM 1 w
  let b := fieldM 2 w
  selectM (fieldM 0 w) 0 [
    S (retStateM (finishM post' (answerM (nodeM 2 [a,x]) O)) k),
    S (evalStateM a (nodeM 5 [x,b]) (prefixSlotM p' Z r') (consN (nodeM 1 []) post') k),
    S (retStateM (answerM x O) (nodeM 3 [a,Z,b,p',r',post',k]))]

def retOutM (a k : M) :=
  let aw := fieldM 1 a
  let an := fieldM 2 a
  let kp := fieldM 1 k
  let kq := fieldM 2 k
  let kr := fieldM 3 k
  let ks := fieldM 4 k
  let kt := fieldM 5 k
  let post := fieldM 6 k
  let parent := fieldM 7 k
  let n := kp⊖ₚ kq
  let i := (n⊕ₚ n)⊖ₚ O
  selectM (fieldM 0 k) 0 [
    Z,
    S (evalStateM kp kq (prefixSlotM kr (lit 2) zeroReceiptM) Z (nodeM 2 [a,kr,ks,kt])),
    S (callStateM (fieldM 1 kp) aw (prefixSlotM kq Z zeroReceiptM) (nodeM 0 [fieldM 2 kp,an])
      (consN (nodeM 0 [fieldM 2 kp,an]) kr) ks),
    if kq<ₚ kp then S (callStateM kr aw (prefixSlotM ks i kt) (nodeM 0 [Z,an])
      (consN (nodeM 3 [an]) Z) (nodeM 3 [kp,S kq,kr,ks,kt,post,parent]))
    else S (retStateM (finishM (consN (nodeM 2 []) post) a) parent)]

theorem evalStepM (n e env p post k : M) :
    shadowStepM n (evalStateM e env p post k)=evalOutM n e env p post k := by
  unfold shadowStepM at2 shadowStepPR
  simp only [dispatchAllE,ds,fieldE',Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,evalStateM,fieldNodeListM,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
  unfold stepEvalPR evalOutM
  simp only [dispatchAllE,ds,chooseE,condIf,shadowRetE,shadowEvalE,mkPRE,answerE,slotE,zeroReceiptE,numPRE,
    oneE,twoE,predE,fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,evalStateM,fieldNodeListM,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    envGetM,envTakeM,widthM,finishM,O,lit]
  rfl

theorem callStepM (n f x p r post k : M) :
    shadowStepM n (callStateM f x p r post k)=callOutM f x p r post k := by
  unfold shadowStepM at2 shadowStepPR
  simp only [dispatchAllE,ds,fieldE',Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,callStateM,fieldNodeListM,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
  unfold stepCallPR callOutM
  simp only [dispatchAllE,ds,shadowRetE,shadowEvalE,answerE,slotE,mkPRE,numPRE,threeE,oneE,twoE,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,callStateM,fieldNodeListM,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    envConsPR,consPRE,openM,majorM,appendM,mapM,finishM,O,lit]

theorem retStepM (n a k : M) :
    shadowStepM n (retStateM a k)=retOutM a k := by
  unfold shadowStepM at2 shadowStepPR
  simp only [dispatchAllE,ds,fieldE',Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,retStateM,fieldNodeListM,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,
    show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
  unfold stepRetPR retOutM
  simp only [dispatchAllE,ds,shadowRetE,shadowEvalE,shadowCallE,answerE,slotE,zeroReceiptE,mkPRE,numPRE,oneE,twoE,consPRE,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,retStateM,fieldNodeListM,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ltIfE',subE,addE,incE,
    packE,finishM,O,lit]
  rfl

#print axioms evalStepM
#print axioms callStepM
#print axioms retStepM
end
end FiniteTrace.LazyNumeric

