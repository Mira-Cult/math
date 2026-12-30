import FiniteOrderCollapsing.PRA.LazyPRASemanticShadow
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem semMajorNonzero (w : M) (hw : semW w) : majorM w≠Z := by
  cases semWInv w hw with
  | num n => rw [majorNode0];exact nodeNonzero _ _
  | clos b e he hc => rw [majorNode1];exact nodeNonzero _ _
  | iter n f hf => rw [majorNode2];exact nodeNonzero _ _
  | join h i n x hx hc => rw [majorNode3];exact nodeNonzero _ _

theorem semRetFromFinish {m k post a d : M} (hk : semExpectedM k m≠Z)
    (hb : backChainM post (P (semExpectedM k m))=S d) (ha : semOK a d) :
    semRetStateM m (finishM post a) k := by
  refine ⟨hk,finishSoundM (by rw [hb];exact Equations.nz _) ?_⟩
  rw [hb,predS];exact ha

theorem appReadM {m p f x ev : M} (hp : pathCostM (rootCostM m) p=evalCostM (nodeM 2 [f,x]) ev) :
    appLeftM m p=f ∧ appRightM m p=x ∧ appEnvM m p=ev := by
  unfold appLeftM appRightM appExprM appEnvM appCostM
  rw [hp,evalCostM,predS]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,and_self]
theorem appReadyBuild {m p f x ev : M} (hp : pathCostM (rootCostM m) p=evalCostM (nodeM 2 [f,x]) ev) : appReadyM m p := by
  obtain ⟨hf,hx,he⟩ := appReadM hp
  unfold appReadyM appTermM
  rw [hf,hx,he];exact hp

theorem appPathChildM {m p f x ev : M} (hp : pathCostM (rootCostM m) p=evalCostM (nodeM 2 [f,x]) ev) (i : M) :
    pathCostM (rootCostM m) (prefixSlotM p i zeroReceiptM)=appChildM (nodeM 2 [f,x]) ev i := by
  unfold pathCostM
  rw [followSlotM]
  change (if pathCostM (rootCostM m) p=Z then Z else nextM (P (pathCostM (rootCostM m) p)) i zeroReceiptM)=_
  rw [hp,evalCostM,predS,ite_eq_right (Equations.nz _),nextE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,zeroReceiptM,addZ,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]

theorem appChildFourM (f x ev : M) : appChildM (nodeM 2 [f,x]) ev (lit 4)=evalCostM f ev := by
  rw [appChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self]
theorem appChildTwoM (f x ev : M) : appChildM (nodeM 2 [f,x]) ev (lit 2)=evalCostM x ev := by
  rw [appChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
theorem appChildZeroM (f x ev : M) : appChildM (nodeM 2 [f,x]) ev Z=callCostM (nodeM 1 [f,ev]) (nodeM 1 [x,ev]) := by
  rw [appChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show (Z:M)=lit 0 from rfl,ite_true,eq_self]

def semStepOK (m out : M) := out=Z ∨ semShadowM m (P out)=O
theorem semStepRet {m a k : M} (h : semRetStateM m a k) : semStepOK m (S (retStateM a k)) :=
  Or.inr (by rw [predS];exact (semRetStateE _ _ _).mpr h)
theorem semStepEval {m e env p post k : M} (h : semEvalStateM m e env p post k) : semStepOK m (S (evalStateM e env p post k)) :=
  Or.inr (by rw [predS];exact (semEvalStateE _ _ _ _ _ _).mpr h)
theorem semStepCall {m f x p r post k : M} (h : semCallStateM m f x p r post k) : semStepOK m (S (callStateM f x p r post k)) :=
  Or.inr (by rw [predS];exact (semCallStateE _ _ _ _ _ _ _).mpr h)

theorem semEvalStepM (m n e env p post k : M) (h : semEvalStateM m e env p post k) :
    semStepOK m (shadowStepM n (evalStateM e env p post k)) := by
  obtain ⟨hp,hv,he,hwidth,hk,hback⟩ := h
  rw [evalStepM]
  cases exprInvM e he with
  | var i =>
    rw [widthNode0] at hwidth
    have hh := semEnvGetM env i hv hwidth
    unfold evalOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,eq_self,ite_true]
    rw [ite_eq_right (semWNonzero _ hh.1)]
    apply semStepRet (semRetFromFinish hk hback _)
    apply semOKBuild _ _ _ hh.1
    rw [hh.2]
    exact varReceiptM _ _ (by rw [← hh.2];exact semMajorNonzero _ hh.1)
  | lam b hb =>
    rw [widthNode1] at hwidth
    have hh := semEnvTakeM env (P (widthM b)) hv
    have hcap : semChecks b (envTakeM (P (widthM b)) env) := ⟨hb,by rw [hh.2,takeWidthM _ _ hwidth]⟩
    unfold evalOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]
    apply semStepRet (semRetFromFinish hk hback _)
    apply semOKBuild _ _ _ (semClos _ _ hh.1 hcap)
    rw [majorNode1,hh.2]
    exact lamReceiptM _ _
  | draw =>
    unfold evalOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false]
    apply semStepRet (semRetFromFinish hk hback _)
    apply semOKBuild
    · apply semJoin _ _ _ _ (semNum _)
      unfold semJoinCheck
      rw [majorNode0];exact numeralMemberM _
    · rw [majorNode3];exact drawReceiptM _
  | app f x hf hx =>
    rw [widthNode2] at hwidth
    unfold evalOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false]
    let newK := nodeM 1 [x,env,p,post,k]
    obtain ⟨hleft,hright,henv⟩ := appReadM hp
    have hcert : argCertM m x env p post k := by
      unfold argCertM appTermM
      rw [hleft,hright,henv]
      exact ⟨hk,appReadyBuild hp,hback,rfl,rfl,hv,hx,leTrans (maxRightM _ _) hwidth⟩
    have hnew : semExpectedM newK m=S (nodeM 1 [f,majorM env]) :=
      (semKArgM _ _ _ _ _ _ _).mpr ⟨hcert,by rw [hleft,henv]⟩
    have hp' := appPathChildM hp (lit 4)
    rw [appChildFourM] at hp'
    apply semStepEval
    exact ⟨hp',hv,hf,leTrans (maxLeftM _ _) hwidth,by rw [hnew];exact Equations.nz _,by rw [hnew,predS,backChainNil]⟩

#print axioms semEvalStepM
end
end FiniteTrace.LazyNumeric

