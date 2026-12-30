import FiniteOrderCollapsing.PRA.LazyPRAModelWH
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def runM (n d k : M) := Aperture.PRA.Packed.run optStepPR n (stateM d k)
def verifyM (n d : M) := at2 verifyPR n d
def resultM (s : M) :=
  if s=Z then Z else if stackM s=Z then if fieldM 0 (taskM s)=lit 0 then S (fieldM 1 (taskM s)) else Z else Z

def Ready (s v : M) : Prop :=
  s≠Z ∧ stackM s=Z ∧ fieldM 0 (taskM s)=lit 0 ∧ fieldM 1 (taskM s)=v

theorem resultE (s : M) : at1 resultPR s=resultM s := by
  unfold at1 resultPR resultM taskM stackM
  simp only [chooseE,condIf,fieldE',oneE,predE,incE,Equations.proj,Equations.zero,push,Fin.cases_zero,lit]
  rfl

theorem verifyE (n d : M) : verifyM n d=resultM (runM n d Z) := by
  unfold verifyM at2 verifyPR
  rw [oneE,twoE,mkPRE]
  simp only [Equations.proj,push,Fin.cases_zero,Equations.zero,List.map_cons,List.map_nil]
  change at1 resultPR (at2 runPR n (nodeM 0 [d,Z]))=_
  rw [resultE]
  unfold at2 runPR
  rw [twoE,incE,Equations.proj,Equations.proj,iterE]
  rfl

theorem resultReady (s v : M) : resultM s=S v ↔ Ready s v := by
  unfold resultM Ready
  constructor
  · intro h
    by_cases hs : s=Z
    · simp [hs] at h
      exact False.elim (Equations.nz _ h.symm)
    · simp only [hs,ite_false] at h
      by_cases hk : stackM s=Z
      · simp only [hk,ite_true] at h
        by_cases hd : fieldM 0 (taskM s)=lit 0
        · simp only [hd,ite_true] at h
          exact ⟨hs,hk,hd,Equations.inj _ _ h⟩
        · simp only [hd,ite_false] at h
          exact False.elim (Equations.nz _ h.symm)
      · simp only [hk,ite_false] at h
        exact False.elim (Equations.nz _ h.symm)
  · rintro ⟨hs,hk,hd,hv⟩
    simp only [hs,ite_false,hk,ite_true,hd,hv]

theorem verifyReady {n d v : M} (h : verifyM n d=S v) : Ready (runM n d Z) v := by rw [verifyE] at h;exact (resultReady _ _).mp h
theorem readyVerify {n d v : M} (h : Ready (runM n d Z) v) : verifyM n d=S v := by rw [verifyE];exact (resultReady _ _).mpr h

theorem readyStop {s v : M} (h : Ready s v) : at1 optStepPR s=Z := by
  rw [optStepRaw h.1,whModelE,h.2.1,h.2.2.1]
  simp only [selectM,eq_self,ite_true,headRuleM]

theorem verifyUniqueM {a b d v w : M} (ha : verifyM a d=S v) (hb : verifyM b d=S w) : a=b ∧ v=w := by
  have ra := verifyReady ha
  have rb := verifyReady hb
  have impossible : ∀ m n x y : M, m<ₚ n → Ready (runM m d Z) x → Ready (runM n d Z) y → False := by
    intro m n x y h h1 h2
    have e := invSub _ _ h
    rw [addSucc,←addS] at e
    have he : runM n d Z=Z := by
      unfold runM
      rw [←e,Aperture.PRA.Packed.runPlus,LazyPRCompare.runFirstM]
      change Aperture.PRA.Packed.run optStepPR (n⊖ₚ S m) (at1 optStepPR (runM m d Z))=Z
      rw [readyStop h1,runStable optZero]
    exact h2.1 he
  rcases leOrLt a b with h|h
  · rcases ltOrEq h with h|rfl
    · exact False.elim (impossible _ _ _ _ h ra rb)
    · exact ⟨rfl,Equations.inj _ _ (ha.symm.trans hb)⟩
  · exact False.elim (impossible _ _ _ _ h rb ra)

theorem prependReceiptM {d d' n v : M}
    (hstep : at1 optStepPR (stateM d Z)=stateM d' Z)
    (h : verifyM n d'=S v) : verifyM (S n) d=S v := by
  rw [verifyE,runM,LazyPRCompare.runFirstM,hstep]
  exact (verifyE n d').symm.trans h

theorem headReceiptM (v : M) : verifyM Z (nodeM 0 [v])=S v := by
  rw [verifyE,runM,runZ]
  apply (resultReady _ _).mpr
  refine ⟨Equations.nz _,stackStateM _ _,?_,?_⟩ <;> rw [taskStateM,fieldNodeListM] <;> rfl

theorem optState (d k : M) : at1 optStepPR (stateM d k)=whM d k := by
  have h : stateM d k≠Z := Equations.nz _
  rw [optStepRaw h,taskStateM,stackStateM]

theorem headToAwaitF {s v x : M} (h : Ready s v) :
    at1 optStepPR (liftM s (consN (nodeM 0 [x]) Z))=stateM x (consN (nodeM 1 [v]) Z) := by
  have hl : liftM s (consN (nodeM 0 [x]) Z)=stateM (taskM s) (consN (nodeM 0 [x]) Z) := by
    simp [liftM,h.1,h.2.1,appendNilM]
  rw [hl,optState,whModelE,h.2.2.1]
  simp only [selectM,eq_self,ite_true,headRuleM,show consN (nodeM 0 [x]) Z≠Z from Equations.nz _,
    ite_false,headCons,tailCons,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,h.2.2.2]

theorem headToAwaitX {s v f : M} (h : Ready s v) :
    at1 optStepPR (liftM s (consN (nodeM 1 [f]) Z))=stateM (nodeM 3 [f,v]) Z := by
  have hl : liftM s (consN (nodeM 1 [f]) Z)=stateM (taskM s) (consN (nodeM 1 [f]) Z) := by
    simp [liftM,h.1,h.2.1,appendNilM]
  rw [hl,optState,whModelE,h.2.2.1]
  simp only [selectM,eq_self,ite_true,headRuleM,show consN (nodeM 1 [f]) Z≠Z from Equations.nz _,
    ite_false,headCons,tailCons,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,h.2.2.2,
    litEqIff,Nat.one_ne_zero]

theorem initialApplyM (f x : M) :
    at1 optStepPR (stateM (nodeM 2 [f,x]) Z)=stateM f (consN (nodeM 0 [x]) Z) := by
  rw [optState,whModelE,fieldNodeListM]
  simp only [selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,applyRuleM,
    fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

theorem runReadyLift {n d v : M} (h : Ready (runM n d Z) v) (k : M) :
    runM n d k=liftM (runM n d Z) k := by
  have hh := runLiftM n (stateM d Z) k h.1
  rw [liftState,appendNilM] at hh
  exact hh

theorem applyReceiptM {f x fv xv yv a b c : M} (hf : verifyM a f=S fv)
    (hx : verifyM b x=S xv) (hc : verifyM c (nodeM 3 [fv,xv])=S yv) :
    verifyM (S (a ⊕ₚ S (b ⊕ₚ S c))) (nodeM 2 [f,x])=S yv := by
  rw [verifyE,runM,LazyPRCompare.runFirstM,initialApplyM,Aperture.PRA.Packed.runPlus]
  change resultM (Aperture.PRA.Packed.run optStepPR (S (b ⊕ₚ S c)) (runM a f (consN (nodeM 0 [x]) Z)))=_
  rw [runReadyLift (verifyReady hf),LazyPRCompare.runFirstM,headToAwaitF (verifyReady hf),Aperture.PRA.Packed.runPlus]
  change resultM (Aperture.PRA.Packed.run optStepPR (S c) (runM b x (consN (nodeM 1 [fv]) Z)))=_
  rw [runReadyLift (verifyReady hx),LazyPRCompare.runFirstM,headToAwaitX (verifyReady hx)]
  exact (verifyE _ _).symm.trans hc

theorem applyCountM (a b c : M) :
    S (S (a ⊕ₚ S (b ⊕ₚ S c))) = ((a ⊕ₚ b) ⊕ₚ c) ⊕ₚ lit 4 := by
  simp only [addS,lit,addZ,addAssoc]

theorem memberStartM (h n x : M) :
    at1 optStepPR (stateM (nodeM 5 [nodeM 1 [h,x],n]) Z) =
      stateM (nodeM 2 [nodeM 5 [h,n],nodeM 0 [x]]) Z := by
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 5≠0 by decide,show 5≠1 by decide,show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,
    ite_false,ite_true,eq_self,memberRuleM,Nat.one_ne_zero]

theorem iterStartM (n f x : M) :
    at1 optStepPR (stateM (nodeM 4 [S n,f,x]) Z)=stateM (nodeM 2 [nodeM 0 [f],nodeM 4 [n,f,x]]) Z := by
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self,iterRuleM,
    Equations.nz,predS]

theorem memberReceiptM {h n x fv yv a c : M} (hm : verifyM a (nodeM 5 [h,n])=S fv)
    (hc : verifyM c (nodeM 3 [fv,x])=S yv) :
    verifyM ((a ⊕ₚ c) ⊕ₚ lit 4) (nodeM 5 [nodeM 1 [h,x],n])=S yv := by
  have ht := prependReceiptM (memberStartM h n x) (applyReceiptM hm (headReceiptM x) hc)
  rw [applyCountM a Z c,addZ] at ht
  exact ht

theorem iterReceiptM {n f x y z a c : M}
    (hi : verifyM a (nodeM 4 [n,f,nodeM 0 [x]])=S y)
    (hc : verifyM c (nodeM 3 [f,y])=S z) :
    verifyM ((a ⊕ₚ c) ⊕ₚ lit 4) (nodeM 4 [S n,f,nodeM 0 [x]])=S z := by
  have ht := prependReceiptM (iterStartM n f (nodeM 0 [x])) (applyReceiptM (headReceiptM f) hi hc)
  rw [applyCountM Z a c,addZero] at ht
  exact ht

theorem evalAppStartM (f x env : M) :
    at1 optStepPR (stateM (nodeM 1 [nodeM 2 [f,x],env]) Z) =
      stateM (nodeM 2 [nodeM 1 [f,env],nodeM 1 [x,env]]) Z := by
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,Nat.one_ne_zero,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,evalRuleM]

theorem evalAppReceiptM {f x env fv xv yv a b c : M}
    (hf : verifyM a (nodeM 1 [f,env])=S fv)
    (hx : verifyM b (nodeM 1 [x,env])=S xv)
    (hc : verifyM c (nodeM 3 [fv,xv])=S yv) :
    verifyM (((a ⊕ₚ b) ⊕ₚ c) ⊕ₚ lit 4) (nodeM 1 [nodeM 2 [f,x],env])=S yv := by
  have h := prependReceiptM (evalAppStartM f x env) (applyReceiptM hf hx hc)
  rw [applyCountM] at h
  exact h

theorem closureStartM (b env x : M) :
    at1 optStepPR (stateM (nodeM 3 [nodeM 0 [b,env],x]) Z)=stateM (nodeM 1 [b,consN x env]) Z := by
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self,invokeRuleM]
theorem iteratorStartM (n f x : M) :
    at1 optStepPR (stateM (nodeM 3 [nodeM 2 [n,f],x]) Z)=stateM (nodeM 4 [n,f,nodeM 0 [x]]) Z := by
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,invokeRuleM]

theorem closureReceiptM {b env x n v : M}
    (h : verifyM n (nodeM 1 [b,consN x env])=S v) :
    verifyM (S n) (nodeM 3 [nodeM 0 [b,env],x])=S v := prependReceiptM (closureStartM _ _ _) h
theorem iteratorReceiptM {n f x c v : M}
    (h : verifyM c (nodeM 4 [n,f,nodeM 0 [x]])=S v) :
    verifyM (S c) (nodeM 3 [nodeM 2 [n,f],x])=S v := prependReceiptM (iteratorStartM _ _ _) h

theorem numReceiptM (n x : M) :
    verifyM O (nodeM 3 [nodeM 1 [n],x])=S (nodeM 2 [n,x]) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,Nat.one_ne_zero,ite_false,ite_true,eq_self,invokeRuleM]

theorem joinReceiptM (h x : M) :
    verifyM O (nodeM 3 [nodeM 3 [h],x])=S (nodeM 3 [nodeM 1 [h,x]]) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self,invokeRuleM]

theorem iterZeroReceiptM (f x : M) :
    verifyM O (nodeM 4 [Z,f,nodeM 0 [x]])=S x := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self,iterRuleM]

theorem drawReceiptM (env : M) :
    verifyM O (nodeM 1 [nodeM 3 [],env])=S (nodeM 3 [nodeM 0 []]) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    Nat.one_ne_zero,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self,evalRuleM]

theorem lamReceiptM (b env : M) :
    verifyM O (nodeM 1 [nodeM 1 [b],env])=S (nodeM 0 [b,takeM (P (widthM b)) env]) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    Nat.one_ne_zero,ite_false,ite_true,eq_self,evalRuleM]

theorem varReceiptM (i env : M) (h : slot i env≠Z) :
    verifyM O (nodeM 1 [nodeM 0 [i],env])=S (slot i env) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    Nat.one_ne_zero,ite_false,ite_true,eq_self,evalRuleM,h]

theorem numeralMemberM (n : M) :
    verifyM O (nodeM 5 [nodeM 0 [],n])=S (nodeM 1 [n]) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 5≠0 by decide,show 5≠1 by decide,show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,ite_false,ite_true,eq_self,memberRuleM]

#print axioms numeralMemberM
#print axioms evalAppReceiptM
#print axioms iterReceiptM
#print axioms memberReceiptM
#print axioms applyReceiptM
#print axioms verifyUniqueM
end
end FiniteTrace.LazyNumeric

