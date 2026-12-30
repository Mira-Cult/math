import FiniteOrderCollapsing.PRA.LazyPRASemanticEval
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem callChildClosureM (b env x : M) :
    callChildM (nodeM 0 [b,env]) x Z=evalCostM b (consN x env) := by
  rw [callChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,eq_self,ite_true,show (Z:M)=lit 0 from rfl]

theorem backClosureLinkM (b env x : M) :
    backM (nodeM 1 []) (nodeM 3 [nodeM 0 [b,env],x])=S (nodeM 1 [b,consN x env]) := by
  rw [backwardE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self,backClosM,show (lit 0:M)=Z from rfl,show (lit 1:M)≠Z from Equations.nz _]

theorem backIteratorLinkM (n f x : M) :
    backM (nodeM 2 []) (nodeM 3 [nodeM 2 [n,f],x])=S (nodeM 4 [n,f,nodeM 0 [x]]) := by
  rw [backwardE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,backIterM]

theorem backAppLinkM {f x env fv xv i j : M}
    (hf : verifyM i (nodeM 1 [f,env])=S fv) (hx : verifyM j (nodeM 1 [x,env])=S xv) :
    backM (nodeM 0 [i,j]) (nodeM 1 [nodeM 2 [f,x],env])=S (nodeM 3 [fv,xv]) := by
  rw [backwardE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,eq_self,ite_true,backAppM,hf,hx,Equations.nz,ite_false,predS]

theorem backAccumLinkM {n f x y i : M} (hi : verifyM i (nodeM 4 [n,f,nodeM 0 [x]])=S y) :
    backM (nodeM 3 [i]) (nodeM 4 [S n,f,nodeM 0 [x]])=S (nodeM 3 [f,y]) := by
  rw [backwardE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self,
    backAccumM,Equations.nz,show (lit 0:M)=Z from rfl,predS,hi,show (lit 3:M)≠Z from Equations.nz _]

theorem backChainPushM {s p d e t : M} (hp : backChainM p d=S e) (hs : backM s e=S t) :
    backChainM (consN s p) d=S t := by
  rw [backChainCons,backItemE,hp,predS,ite_eq_right (Equations.nz _),hs]

theorem moreCertBuild {m n j f p r post k xv : M}
    (hk : semExpectedM k m≠Z)
    (hp : callPathM (rootCostM m) p r (nodeM 2 [n,majorM f]) xv)
    (hf : semW f) (hj : j≤ₚ n)
    (hb : backChainM post (P (semExpectedM k m))=S (nodeM 3 [nodeM 2 [n,majorM f],xv])) :
    moreCertM m n j f p r post k := by
  have hx : moreX0M m p r=S xv := hp.2.2
  unfold moreCertM
  rw [hx]
  dsimp only
  rw [predS]
  exact ⟨hk,hp,Equations.nz _,hf,hj,hb⟩

theorem semCallStepM (m n f x p r post k : M) (hfShape : shapeW f)
    (h : semCallStateM m f x p r post k) :
    semStepOK m (shadowStepM n (callStateM f x p r post k)) := by
  obtain ⟨hp,hf,hx,hk,hback⟩ := h
  have hopen := semOpenRun hf hp
  have hshape := shapeOpenM f x r hfShape
  rw [callStepM]
  let o := openM f x r
  let w := fieldM 1 o
  let r' := fieldM 3 o
  let p' := appendM p (fieldM 4 o)
  let post' := appendM (mapM wrapReturnPR (fieldM 5 o)) post
  change semOpenState (rootCostM m) p (majorM x) (nodeM 3 [majorM f,majorM x]) o at hopen
  obtain ⟨_,_,hw,hp',hbc⟩ := hopen
  change semW w at hw
  change callPathM (rootCostM m) p' r' (majorM w) (majorM x) at hp'
  have hback' : backChainM post' (P (semExpectedM k m))=S (nodeM 3 [majorM w,majorM x]) := by
    unfold post'
    rw [backChainAppend,hback,predS,ite_eq_right (Equations.nz _)]
    exact hbc
  have htag : fieldM 0 w=lit 0 ∨ fieldM 0 w=lit 1 ∨ fieldM 0 w=lit 2 := hshape.2
  change semStepOK m (selectM (fieldM 0 w) 0 [
    S (retStateM (finishM post' (answerM (nodeM 2 [fieldM 1 w,x]) O)) k),
    S (evalStateM (fieldM 1 w) (nodeM 5 [x,fieldM 2 w]) (prefixSlotM p' Z r') (consN (nodeM 1 []) post') k),
    S (retStateM (answerM x O) (nodeM 3 [fieldM 1 w,Z,fieldM 2 w,p',r',post',k]))])
  generalize hw' : w=w' at hw hp' hback' htag ⊢
  cases semWInv w' hw with
  | num a =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,eq_self,ite_true]
    rw [majorNode0] at hback'
    apply semStepRet (semRetFromFinish hk hback' _)
    apply semOKBuild _ _ _ (semIter _ _ hx)
    rw [majorNode2]
    exact numReceiptM _ _
  | clos b env he hcap =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]
    rw [majorNode1] at hp' hback'
    have hpnew := callPathChild hp' Z
    rw [callChildClosureM,←majorNode5] at hpnew
    have hbnew := backChainPushM hback' (backClosureLinkM b (majorM env) (majorM x))
    rw [←majorNode5] at hbnew
    apply semStepEval
    refine ⟨hpnew,semCons _ _ hx he,hcap.1,?_,hk,hbnew⟩
    rw [majorNode5,widthCons,hcap.2]
    exact predWidthM _
  | iter a child hc =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false]
    rw [majorNode2] at hp' hback'
    let newK := nodeM 3 [a,Z,child,p',r',post',k]
    have hcert := moreCertBuild hk hp' hc (leZ _) hback'
    have hx0 : moreX0M m p' r'=S (majorM x) := hp'.2.2
    have hnew : semExpectedM newK m=S (nodeM 4 [Z,majorM child,nodeM 0 [majorM x]]) :=
      (semKMoreM _ _ _ _ _ _ _ _ _).mpr ⟨hcert,by rw [hx0,predS]⟩
    apply semStepRet
    refine ⟨by rw [hnew];exact Equations.nz _,?_⟩
    rw [hnew,predS]
    exact semOKBuild _ _ _ hx (iterZeroReceiptM _ _)
  | join h i c child hc hrc =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,false_or] at htag

#print axioms semCallStepM
end
end FiniteTrace.LazyNumeric

