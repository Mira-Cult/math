import FiniteOrderCollapsing.PRA.LazyPRAModelConstructors
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}

def selectM (tag : M) : Nat → List M → M
  | _,[] => Z
  | i,a::as => if tag=lit i then a else selectM tag (i+1) as

theorem dispatchAllE (tag : PR k) (i : Nat) (bs : List (PR k)) (xs : Fin k → M) :
    Aperture.PRA.eval (dispatch tag i bs) xs = selectM (Aperture.PRA.eval tag xs) i (bs.map (fun f => Aperture.PRA.eval f xs)) := by
  induction bs generalizing i with
  | nil => exact Equations.zero _
  | cons a bs ih =>
    simp only [dispatch,eqIfE',numPRE,List.map_cons,selectM,ih]

omit [Model M] in
theorem selectTransport (f : M → M) (tag : M) (i : Nat) (l r : List M)
    (h : ∀ j : Nat, ∀ a b, l[j]?=some a → r[j]?=some b → (a≠Z → b=f a))
    (hl : l.length=r.length)
    (he : selectM tag i l≠Z) :
    selectM tag i r=f (selectM tag i l) := by
  induction l generalizing i r with
  | nil => simp [selectM] at he
  | cons a l ih =>
    cases r with
    | nil => simp at hl
    | cons b r =>
      simp only [selectM] at he ⊢
      split
      · rename_i ht
        exact h 0 a b rfl rfl (by simpa [ht] using he)
      · rename_i ht
        exact ih (i+1) r (fun j a b ha hb => h (j+1) a b ha hb) (by simpa using hl) (by simpa [ht] using he)

def stateM (d stack : M) := S (nodeM 0 [d,stack])
def whM (d stack : M) := at1 whStepPR (nodeM 0 [d,stack])
def taskM (s : M) := fieldM 1 (P s)
def stackM (s : M) := fieldM 2 (P s)
def takeM (n w : M) := at2 takePR n w

theorem statePRE (d stack : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (statePR d stack) xs=stateM (Aperture.PRA.eval d xs) (Aperture.PRA.eval stack xs) := by
  rw [statePR,incE,mkPRE];rfl

theorem lookupE (i w : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (lookupPR i w) xs=slot (Aperture.PRA.eval i xs) (Aperture.PRA.eval w xs) := by
  rw [lookupPR,headE,twoE,iterE]
  rfl

theorem taskStateM (d k : M) : taskM (stateM d k)=d := by
  rw [taskM,stateM,predS,fieldNodeListM];rfl
theorem stackStateM (d k : M) : stackM (stateM d k)=k := by
  rw [stackM,stateM,predS,fieldNodeListM];rfl

def headRuleM (d k : M) :=
  if k=Z then Z else
    selectM (fieldM 0 (head k)) 0 [
      stateM (fieldM 1 (head k)) (consN (nodeM 1 [fieldM 1 d]) (tail k)),
      stateM (nodeM 3 [fieldM 1 (head k),fieldM 1 d]) (tail k)]
def evalRuleM (d k : M) :=
  let e := fieldM 1 d
  let env := fieldM 2 d
  let b := fieldM 1 e
  let selected := slot b env
  selectM (fieldM 0 e) 0 [
    if selected=Z then Z else stateM (nodeM 0 [selected]) k,
    stateM (nodeM 0 [nodeM 0 [b,takeM (P (widthM b)) env]]) k,
    stateM (nodeM 2 [nodeM 1 [b,env],nodeM 1 [fieldM 2 e,env]]) k,
    stateM (nodeM 0 [nodeM 3 [nodeM 0 []]]) k]
def applyRuleM (d k : M) := stateM (fieldM 1 d) (consN (nodeM 0 [fieldM 2 d]) k)
def invokeRuleM (d k : M) :=
  let f := fieldM 1 d
  let x := fieldM 2 d
  let a := fieldM 1 f
  let b := fieldM 2 f
  selectM (fieldM 0 f) 0 [
    stateM (nodeM 1 [a,consN x b]) k,
    stateM (nodeM 0 [nodeM 2 [a,x]]) k,
    stateM (nodeM 4 [a,b,nodeM 0 [x]]) k,
    stateM (nodeM 0 [nodeM 3 [nodeM 1 [a,x]]]) k]
def iterRuleM (d k : M) :=
  let n := fieldM 1 d
  let f := fieldM 2 d
  let x := fieldM 3 d
  if n=Z then stateM x k
  else stateM (nodeM 2 [nodeM 0 [f],nodeM 4 [P n,f,x]]) k
def memberRuleM (d k : M) :=
  let h := fieldM 1 d
  let n := fieldM 2 d
  selectM (fieldM 0 h) 0 [
    stateM (nodeM 0 [nodeM 1 [n]]) k,
    stateM (nodeM 2 [nodeM 5 [fieldM 1 h,n],nodeM 0 [fieldM 2 h]]) k]

theorem condIf (a b c : M) : cond a b c=if a=Z then b else c := by
  split
  · rename_i h; rw [h,condZ]
  · rename_i h; exact condNZ h _ _

theorem headRuleE (d k : M) :
    at1 whHeadPR (nodeM 0 [d,k])=headRuleM d k := by
  unfold at1 whHeadPR headRuleM
  simp only [chooseE,dispatchAllE,statePRE,consPRE,mkPRE,headE,tailE,fieldE',argP,taskP,stackP,fieldNodeListM,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    condIf,Equations.zero]
theorem evalRuleE (d k : M) :
    at1 whEvalPR (nodeM 0 [d,k])=evalRuleM d k := by
  unfold at1 whEvalPR evalRuleM
  simp only [chooseE,dispatchAllE,statePRE,mkPRE,lookupE,oneE,twoE,predE,fieldE',argP,taskP,stackP,fieldNodeListM,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    condIf,Equations.zero,widthM,takeM]
theorem applyRuleE (d k : M) :
    at1 whApplyPR (nodeM 0 [d,k])=applyRuleM d k := by
  unfold at1 whApplyPR applyRuleM
  simp only [statePRE,consPRE,mkPRE,fieldE',argP,taskP,stackP,fieldNodeListM,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
theorem invokeRuleE (d k : M) :
    at1 whInvokePR (nodeM 0 [d,k])=invokeRuleM d k := by
  unfold at1 whInvokePR invokeRuleM
  simp only [dispatchAllE,statePRE,consPRE,mkPRE,fieldE',argP,taskP,stackP,fieldNodeListM,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
theorem iterRuleE (d k : M) :
    at1 whIterPR (nodeM 0 [d,k])=iterRuleM d k := by
  unfold at1 whIterPR iterRuleM
  simp only [chooseE,condIf,statePRE,mkPRE,oneE,predE,fieldE',argP,taskP,stackP,fieldNodeListM,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
theorem memberRuleE (d k : M) :
    at1 whMemberPR (nodeM 0 [d,k])=memberRuleM d k := by
  unfold at1 whMemberPR memberRuleM
  simp only [dispatchAllE,statePRE,mkPRE,fieldE',argP,taskP,stackP,fieldNodeListM,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
theorem whModelE (d k : M) :
    whM d k = selectM (fieldM 0 d) 0 [headRuleM d k,evalRuleM d k,applyRuleM d k,invokeRuleM d k,iterRuleM d k,memberRuleM d k] := by
  unfold whM at1 whStepPR
  simp only [dispatchAllE,fieldE',taskP,fieldNodeListM,Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  change selectM (fieldM 0 d) 0 [at1 whHeadPR (nodeM 0 [d,k]),at1 whEvalPR (nodeM 0 [d,k]),at1 whApplyPR (nodeM 0 [d,k]),
    at1 whInvokePR (nodeM 0 [d,k]),at1 whIterPR (nodeM 0 [d,k]),at1 whMemberPR (nodeM 0 [d,k])]=_
  rw [headRuleE,evalRuleE,applyRuleE,invokeRuleE,iterRuleE,memberRuleE]

omit [Model M] in
theorem selectMap (f : M → M) (hf : f Z=Z) (tag : M) (i : Nat) (l : List M) :
    selectM tag i (l.map f)=f (selectM tag i l) := by
  induction l generalizing i with
  | nil => exact hf.symm
  | cons a l ih => simp only [List.map_cons,selectM,ih]; split <;> rfl

def liftM (s suffix : M) :=
  if s=Z then Z else stateM (taskM s) (appendM (stackM s) suffix)

def liftPR : PR 2 :=
  let s : PR 2 := .proj 0
  let suffix : PR 2 := .proj 1
  let m := one pred s
  chooseZero s .zero (statePR (field 1 m) (two appendPR (field 2 m) suffix))

theorem liftE (s k : M) : at2 liftPR s k=liftM s k := by
  unfold at2 liftPR liftM
  simp only [chooseE,condIf,Equations.zero,statePRE,fieldE',oneE,predE,twoE,Equations.proj,push,Fin.cases_zero]
  rfl

theorem liftZero (k : M) : liftM Z k=Z := by simp [liftM]
theorem liftState (d k suffix : M) :
    liftM (stateM d k) suffix=stateM d (appendM k suffix) := by
  unfold liftM
  have h : stateM d k≠Z := Equations.nz _
  rw [ite_eq_right (fun e => False.elim (h e)),taskStateM,stackStateM]

theorem headRuleLift (d k suf : M) (h : headRuleM d k≠Z) :
    headRuleM d (appendM k suf)=liftM (headRuleM d k) suf := by
  rcases splitWord k with hk|⟨a,rest,hk⟩
  · subst k; simp [headRuleM] at h
  · subst k
    rw [appendConsM]
    simp only [headRuleM,show consN a rest≠Z from Equations.nz _,show consN a (appendM rest suf)≠Z from Equations.nz _,ite_false,
      headCons,tailCons]
    rw [←selectMap (fun s => liftM s suf) (liftZero suf)]
    simp only [List.map_cons,List.map_nil,liftState,appendConsM]
theorem evalRuleLift (d k suf : M) :
    evalRuleM d (appendM k suf)=liftM (evalRuleM d k) suf := by
  unfold evalRuleM
  rw [←selectMap (fun s => liftM s suf) (liftZero suf)]
  simp only [List.map_cons,List.map_nil,liftState]
  split <;> simp [liftZero,liftState]
theorem applyRuleLift (d k suf : M) :
    applyRuleM d (appendM k suf)=liftM (applyRuleM d k) suf := by
  rw [applyRuleM,applyRuleM,liftState,appendConsM]
theorem invokeRuleLift (d k suf : M) :
    invokeRuleM d (appendM k suf)=liftM (invokeRuleM d k) suf := by
  unfold invokeRuleM
  rw [←selectMap (fun s => liftM s suf) (liftZero suf)]
  simp only [List.map_cons,List.map_nil,liftState]
theorem iterRuleLift (d k suf : M) :
    iterRuleM d (appendM k suf)=liftM (iterRuleM d k) suf := by
  unfold iterRuleM
  dsimp only
  split <;> rw [liftState]
theorem memberRuleLift (d k suf : M) :
    memberRuleM d (appendM k suf)=liftM (memberRuleM d k) suf := by
  unfold memberRuleM
  rw [←selectMap (fun s => liftM s suf) (liftZero suf)]
  simp only [List.map_cons,List.map_nil,liftState]

theorem whLift (d k suf : M) (h : whM d k≠Z) :
    whM d (appendM k suf)=liftM (whM d k) suf := by
  rw [whModelE] at h
  rw [whModelE,whModelE]
  simp only [selectM] at h ⊢
  by_cases h0 : fieldM 0 d=lit 0
  · simp only [h0,ite_true] at h ⊢
    exact headRuleLift _ _ _ h
  · simp only [h0,ite_false] at h ⊢
    by_cases h1 : fieldM 0 d=lit 1
    · simp only [h1,ite_true]
      exact evalRuleLift _ _ _
    · simp only [h1,ite_false] at h ⊢
      by_cases h2 : fieldM 0 d=lit 2
      · simp only [h2,ite_true]
        exact applyRuleLift _ _ _
      · simp only [h2,ite_false] at h ⊢
        by_cases h3 : fieldM 0 d=lit 3
        · simp only [h3,ite_true]
          exact invokeRuleLift _ _ _
        · simp only [h3,ite_false] at h ⊢
          by_cases h4 : fieldM 0 d=lit 4
          · simp only [h4,ite_true]
            exact iterRuleLift _ _ _
          · simp only [h4,ite_false] at h ⊢
            by_cases h5 : fieldM 0 d=lit 5
            · simp only [h5,ite_true]
              exact memberRuleLift _ _ _
            · simp only [h5,ite_false] at h
              exact False.elim (h rfl)

theorem headRuleRaw (m : M) :
    at1 whHeadPR m=headRuleM (fieldM 1 m) (fieldM 2 m) := by
  unfold at1 whHeadPR headRuleM
  simp only [chooseE,dispatchAllE,statePRE,consPRE,mkPRE,headE,tailE,fieldE',argP,taskP,stackP,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,
    condIf,Equations.zero]
theorem evalRuleRaw (m : M) :
    at1 whEvalPR m=evalRuleM (fieldM 1 m) (fieldM 2 m) := by
  unfold at1 whEvalPR evalRuleM
  simp only [chooseE,dispatchAllE,statePRE,mkPRE,lookupE,oneE,twoE,predE,fieldE',argP,taskP,stackP,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil,
    condIf,Equations.zero,widthM,takeM]
theorem applyRuleRaw (m : M) :
    at1 whApplyPR m=applyRuleM (fieldM 1 m) (fieldM 2 m) := by
  unfold at1 whApplyPR applyRuleM
  simp only [statePRE,consPRE,mkPRE,fieldE',argP,taskP,stackP,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil]
theorem invokeRuleRaw (m : M) :
    at1 whInvokePR m=invokeRuleM (fieldM 1 m) (fieldM 2 m) := by
  unfold at1 whInvokePR invokeRuleM
  simp only [dispatchAllE,statePRE,consPRE,mkPRE,fieldE',argP,taskP,stackP,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil]
theorem iterRuleRaw (m : M) :
    at1 whIterPR m=iterRuleM (fieldM 1 m) (fieldM 2 m) := by
  unfold at1 whIterPR iterRuleM
  simp only [chooseE,condIf,statePRE,mkPRE,oneE,predE,fieldE',argP,taskP,stackP,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil]
theorem memberRuleRaw (m : M) :
    at1 whMemberPR m=memberRuleM (fieldM 1 m) (fieldM 2 m) := by
  unfold at1 whMemberPR memberRuleM
  simp only [dispatchAllE,statePRE,mkPRE,fieldE',argP,taskP,stackP,
    Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil]

theorem whRawE (m : M) :
    at1 whStepPR m=whM (fieldM 1 m) (fieldM 2 m) := by
  rw [whModelE]
  unfold at1 whStepPR
  simp only [dispatchAllE,fieldE',taskP,Equations.proj,push,Fin.cases_zero,List.map_cons,List.map_nil]
  change selectM (fieldM 0 (fieldM 1 m)) 0 [at1 whHeadPR m,at1 whEvalPR m,at1 whApplyPR m,at1 whInvokePR m,
    at1 whIterPR m,at1 whMemberPR m]=_
  rw [headRuleRaw,evalRuleRaw,applyRuleRaw,invokeRuleRaw,iterRuleRaw,memberRuleRaw]

theorem optZero : at1 optStepPR (Z:M)=Z := by
  unfold at1 optStepPR
  rw [chooseE,Equations.proj,Equations.zero]
  change cond Z Z _=Z
  rw [condZ]

theorem optStepRaw {s : M} (h : s≠Z) : at1 optStepPR s=whM (taskM s) (stackM s) := by
  unfold at1 optStepPR
  rw [chooseE,Equations.proj]
  change cond s _ _ = _
  rw [condNZ h,oneE,oneE,predE,Equations.proj]
  change at1 whStepPR (P s)=_
  exact whRawE _

theorem optLift {s suf : M} (h : at1 optStepPR s≠Z) :
    at1 optStepPR (liftM s suf)=liftM (at1 optStepPR s) suf := by
  have hs : s≠Z := by intro e; exact h (e ▸ optZero)
  rw [optStepRaw hs] at h ⊢
  have hl : liftM s suf=stateM (taskM s) (appendM (stackM s) suf) := by simp [liftM,hs]
  have hnon : liftM s suf≠Z := by rw [hl];exact Equations.nz _
  rw [optStepRaw hnon,hl,taskStateM,stackStateM]
  exact whLift _ _ _ h

theorem runLiftM (n s suf : M) (h : Aperture.PRA.Packed.run optStepPR n s≠Z) :
    Aperture.PRA.Packed.run optStepPR n (liftM s suf)=liftM (Aperture.PRA.Packed.run optStepPR n s) suf := by
  revert h
  refine Model.induction (fun n => Aperture.PRA.Packed.run optStepPR n s≠Z → Aperture.PRA.Packed.run optStepPR n (liftM s suf)=liftM (Aperture.PRA.Packed.run optStepPR n s) suf)
    (by simp only [←liftE];pra_matrix) ?_ ?_ n
  · intro _
    rw [runZ,runZ]
  · intro n ih h
    rw [runS] at h
    have hs : Aperture.PRA.Packed.run optStepPR n s≠Z := by intro e;exact h (e ▸ optZero)
    rw [runS,runS,ih hs,optLift h]

#print axioms runLiftM
#print axioms whLift
#print axioms whModelE
end
end FiniteTrace.LazyNumeric

