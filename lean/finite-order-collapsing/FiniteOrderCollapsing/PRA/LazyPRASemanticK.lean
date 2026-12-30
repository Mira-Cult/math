import FiniteOrderCollapsing.PRA.LazyPRAParamCourse
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}

def semWPR (x : PR k) := guardAll [bitEq (one semPR x) (numPR 1),bitLe (field 0 x) (numPR 3)] (numPR 1)
def semEnvPR (x : PR k) := guardAll [bitEq (one semPR x) (numPR 1),bitLe (numPR 4) (field 0 x)] (numPR 1)
def semOKPR (a d : PR k) := guardAll [
   semWPR (field 1 a),bitEq (two verifyPR (field 2 a) d) (inc (one majorPR (field 1 a)))] (numPR 1)

theorem semWNE (x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (semWPR x) xs≠Z ↔ semW (Aperture.PRA.eval x xs) := by
  have h : Aperture.PRA.eval (semWPR x) xs≠Z ↔ Aperture.PRA.eval (semWPR x) xs=O := by
    rcases guardBitM _ xs with h|h
    · change Aperture.PRA.eval (semWPR x) xs=Z at h
      rw [h];exact iff_of_false (fun e => e rfl) (fun e => Equations.nz _ e.symm)
    · change Aperture.PRA.eval (semWPR x) xs=O at h
      rw [h];exact iff_of_true (Equations.nz _) rfl
  rw [h,semWPR,guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitLeE,bitNonzero]
  simp only [oneE,numPRE,fieldE']
  rfl
theorem semEnvNE (x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (semEnvPR x) xs≠Z ↔ semEnv (Aperture.PRA.eval x xs) := by
  have h : Aperture.PRA.eval (semEnvPR x) xs≠Z ↔ Aperture.PRA.eval (semEnvPR x) xs=O := by
    rcases guardBitM _ xs with h|h
    · change Aperture.PRA.eval (semEnvPR x) xs=Z at h
      rw [h];exact iff_of_false (fun e => e rfl) (fun e => Equations.nz _ e.symm)
    · change Aperture.PRA.eval (semEnvPR x) xs=O at h
      rw [h];exact iff_of_true (Equations.nz _) rfl
  rw [h,semEnvPR,guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitLeE,bitNonzero]
  simp only [oneE,numPRE,fieldE']
  rfl

theorem semOKNE (a d : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (semOKPR a d) xs≠Z ↔ semOK (Aperture.PRA.eval a xs) (Aperture.PRA.eval d xs) := by
  have h : Aperture.PRA.eval (semOKPR a d) xs≠Z ↔ Aperture.PRA.eval (semOKPR a d) xs=O := by
    rcases guardBitM _ xs with h|h
    · change Aperture.PRA.eval (semOKPR a d) xs=Z at h
      rw [h];exact iff_of_false (fun e => e rfl) (fun e => Equations.nz _ e.symm)
    · change Aperture.PRA.eval (semOKPR a d) xs=O at h
      rw [h];exact iff_of_true (Equations.nz _) rfl
  rw [h,semOKPR,guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [semWNE,bitEqE,bitNonzero]
  simp only [twoE,oneE,incE,fieldE']
  rfl

theorem guardSuccE (checks : List (PR k)) (out : PR k) (xs : Fin k → M) (d : M) :
    Aperture.PRA.eval (guardAll checks (inc out)) xs=S d ↔
    (∀ p∈checks, Aperture.PRA.eval p xs≠Z) ∧ Aperture.PRA.eval out xs=d := by
  induction checks with
  | nil =>
    simp only [guardAll,List.foldr_nil,incE,List.not_mem_nil,False.elim,forall_const,true_and]
    constructor
    · intro h;exact ⟨fun p hp => False.elim hp,Equations.inj _ _ h⟩
    · intro h;exact congrArg S h.2
  | cons a l ih =>
    unfold guardAll
    rw [List.foldr_cons,chooseE,Equations.zero]
    change cond (Aperture.PRA.eval a xs) Z (Aperture.PRA.eval (guardAll l (inc out)) xs)=S d ↔ _
    by_cases h : Aperture.PRA.eval a xs=Z
    · rw [h,condZ]
      constructor
      · intro e;exact False.elim (Equations.nz _ e.symm)
      · intro e;exact False.elim ((e.1 a (by simp)) h)
    · rw [condNZ h,ih]
      constructor
      · rintro ⟨hl,ho⟩;exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl|hh;exact h;exact hl _ hh,ho⟩
      · rintro ⟨hl,ho⟩;exact ⟨fun q hq => hl _ (List.mem_cons_of_mem _ hq),ho⟩

def appFrameSemanticPR (isArg : Bool) : PR 3 :=
  let k : PR 3 := .proj 0
  let m : PR 3 := .proj 2
  let parent := field (if isArg then 5 else 4) k
  let out := PRCourse.prevParam parent
  let p := field (if isArg then 3 else 2) k
  let post := field (if isArg then 4 else 3) k
  let c0 := getCostPR (rootPR m) p
  let c := one pred c0
  let e := field 1 c
  let ev := field 2 c
  let f := field 1 e
  let x := field 2 e
  let app := mkPR 2 [f,x]
  let wanted := if isArg then mkPR 1 [f,ev] else mkPR 1 [x,ev]
  let more := if isArg then [
    bitEq x (field 1 k),bitEq ev (one majorPR (field 2 k)),semEnvPR (field 2 k),
    one expressionPR x,bitLe (one widthPR x) (one widthCode ev)]
    else [semOKPR (field 1 k) (mkPR 1 [f,ev])]
  guardAll ([out,bitEq c0 (evalCostPR app ev),bitEq (two backwardChainPR post (one pred out)) (descPR 1 [app,ev])]++more) (inc wanted)

def moreFrameSemanticPR : PR 3 :=
  let k : PR 3 := .proj 0
  let m : PR 3 := .proj 2
  let parent := field 7 k
  let out := PRCourse.prevParam parent
  let n := field 1 k
  let j := field 2 k
  let f := field 3 k
  let p := field 4 k
  let r := field 5 k
  let post := field 6 k
  let c0 := getCostPR (rootPR m) p
  let c := one pred c0
  let fd := field 1 c
  let xd := field 2 c
  let fv := one majorPR f
  let fx := mkPR 2 [n,fv]
  let x0 := two verifyPR (field 2 r) xd
  guardAll [out,bitEq c0 (callCostPR fd xd),
    bitEq (two verifyPR (field 1 r) fd) (inc fx),x0,semWPR f,bitLe j n,
    bitEq (two backwardChainPR post (one pred out)) (descPR 3 [fx,one pred x0])]
    (descPR 4 [j,fv,mkPR 0 [one pred x0]])

def semKStepPR : PR 3 :=
  dispatch (field 0 (.proj 0)) 0 [descPR 1 [.proj 2,.zero],appFrameSemanticPR true,appFrameSemanticPR false,moreFrameSemanticPR]
def semExpectedPR := PRCourse.courseParam semKStepPR
def semExpectedM (k m : M) := PRCourse.courseParamM semKStepPR k m

def appCostM (m p : M) := P (pathCostM (rootCostM m) p)
def appExprM (m p : M) := fieldM 1 (appCostM m p)
def appEnvM (m p : M) := fieldM 2 (appCostM m p)
def appLeftM (m p : M) := fieldM 1 (appExprM m p)
def appRightM (m p : M) := fieldM 2 (appExprM m p)
def appTermM (m p : M) := nodeM 2 [appLeftM m p,appRightM m p]
def appReadyM (m p : M) := pathCostM (rootCostM m) p=evalCostM (appTermM m p) (appEnvM m p)

def argCertM (m x env p post k : M) :=
  let out := semExpectedM k m
  out≠Z ∧ appReadyM m p ∧
    backChainM post (P out)=S (nodeM 1 [appTermM m p,appEnvM m p]) ∧
    appRightM m p=x ∧ appEnvM m p=majorM env ∧ semEnv env ∧ exprOKM x ∧ widthM x≤ₚ width (appEnvM m p)
def fnCertM (m f p post k : M) :=
  let out := semExpectedM k m
  out≠Z ∧ appReadyM m p ∧
    backChainM post (P out)=S (nodeM 1 [appTermM m p,appEnvM m p]) ∧ semOK f (nodeM 1 [appLeftM m p,appEnvM m p])
def moreX0M (m p r : M) := verifyM (fieldM 2 r) (fieldM 2 (P (pathCostM (rootCostM m) p)))
def moreCertM (m n j f p r post k : M) :=
  let out := semExpectedM k m
  let x0 := moreX0M m p r
  out≠Z ∧ callPathM (rootCostM m) p r (nodeM 2 [n,majorM f]) (P x0) ∧ x0≠Z ∧
  semW f ∧ j≤ₚ n ∧ backChainM post (P out)=S (nodeM 3 [nodeM 2 [n,majorM f],P x0])

theorem semKSelectM (k m : M) : semExpectedM k m=selectM (fieldM 0 k) 0 [
    S (nodeM 1 [m,Z]),at3 (appFrameSemanticPR true) k (PRCourse.tableParamM semKStepPR k m) m,
    at3 (appFrameSemanticPR false) k (PRCourse.tableParamM semKStepPR k m) m,
    at3 moreFrameSemanticPR k (PRCourse.tableParamM semKStepPR k m) m] := by
  unfold semExpectedM
  rw [PRCourse.courseParamEq]
  unfold at3 semKStepPR
  simp only [dispatchAllE,descE,List.map_cons,List.map_nil,fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]

theorem semKDoneM (m : M) : semExpectedM (nodeM 0 []) m=S (nodeM 1 [m,Z]) := by
  rw [semKSelectM];simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]


theorem getCostE (root p : PR k) (xs : Fin k → M) : Aperture.PRA.eval (getCostPR root p) xs=pathCostM (Aperture.PRA.eval root xs) (Aperture.PRA.eval p xs) := by
  rw [getCostPR,twoE,incE];rfl
theorem rootE (e : PR k) (xs : Fin k → M) : Aperture.PRA.eval (rootPR e) xs=rootCostM (Aperture.PRA.eval e xs) := by
  rw [rootPR,mkPRE,List.map_cons,List.map_nil];rfl

theorem semKArgM (m x env p post k d : M) :
    semExpectedM (nodeM 1 [x,env,p,post,k]) m=S d ↔
    argCertM m x env p post k ∧ d=nodeM 1 [appLeftM m p,appEnvM m p] := by
  rw [semKSelectM]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]
  unfold at3 appFrameSemanticPR
  simp only [ite_true,List.cons_append,List.nil_append]
  rw [guardSuccE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitEqE,bitNonzero,bitEqE,bitNonzero,bitEqE,bitNonzero,semEnvNE,bitLeE,bitNonzero]
  have h := modelPrevParamNode semKStepPR 1 [x,env,p,post,k] 5 k m rfl
  unfold at3 at h
  rw [h]
  simp only [getCostE,rootE,evalCostE,descE,mkPRE,List.map_cons,List.map_nil,twoE,oneE,predE,
    fieldE',Equations.proj,push,Fin.cases_zero,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,
    fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rw [h]
  change (semExpectedM k m≠Z ∧ appReadyM m p ∧
    backChainM post (P (semExpectedM k m))=S (nodeM 1 [appTermM m p,appEnvM m p]) ∧
    appRightM m p=x ∧ appEnvM m p=majorM env ∧ semEnv env ∧ exprOKM (appRightM m p) ∧
    widthM (appRightM m p)≤ₚ width (appEnvM m p)) ∧ nodeM 1 [appLeftM m p,appEnvM m p]=d ↔ _
  unfold argCertM
  constructor
  · rintro ⟨⟨ho,hp,hb,hx,he,hv,hec,hw⟩,hd⟩
    rw [hx] at hec hw
    exact ⟨⟨ho,hp,hb,hx,he,hv,hec,hw⟩,hd.symm⟩
  · rintro ⟨⟨ho,hp,hb,hx,he,hv,hec,hw⟩,hd⟩
    rw [←hx] at hec hw
    exact ⟨⟨ho,hp,hb,hx,he,hv,hec,hw⟩,hd.symm⟩

theorem semKFnM (m f p post k d : M) :
    semExpectedM (nodeM 2 [f,p,post,k]) m=S d ↔
    fnCertM m f p post k ∧ d=nodeM 1 [appRightM m p,appEnvM m p] := by
  rw [semKSelectM]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false]
  unfold at3 appFrameSemanticPR
  simp only [Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
  rw [guardSuccE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitEqE,bitNonzero,semOKNE]
  have h := modelPrevParamNode semKStepPR 2 [f,p,post,k] 4 k m rfl
  unfold at3 at h
  rw [h]
  simp only [getCostE,rootE,evalCostE,descE,mkPRE,List.map_cons,List.map_nil,twoE,oneE,predE,
    fieldE',Equations.proj,push,Fin.cases_zero,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,
    fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rw [h]
  change fnCertM m f p post k ∧ nodeM 1 [appRightM m p,appEnvM m p]=d ↔ _
  exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩

theorem semKMoreM (m n j f p r post k d : M) :
    semExpectedM (nodeM 3 [n,j,f,p,r,post,k]) m=S d ↔
    moreCertM m n j f p r post k ∧ d=nodeM 4 [j,majorM f,nodeM 0 [P (moreX0M m p r)]] := by
  rw [semKSelectM]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false]
  unfold at3 moreFrameSemanticPR descPR
  rw [guardSuccE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero,bitEqE,bitNonzero,semWNE,bitLeE,bitNonzero,bitEqE,bitNonzero]
  have h := modelPrevParamNode semKStepPR 3 [n,j,f,p,r,post,k] 7 k m rfl
  unfold at3 at h
  rw [h]
  simp only [getCostE,rootE,evalCostE,callCostE,descE,mkPRE,List.map_cons,List.map_nil,twoE,oneE,predE,incE,
    fieldE',Equations.proj,push,Fin.cases_zero,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,
    fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rw [h]
  let root := rootCostM m
  let c := P (pathCostM root p)
  let x0 := moreX0M m p r
  change (semExpectedM k m≠Z ∧ pathCostM root p=callCostM (fieldM 1 c) (fieldM 2 c) ∧
    verifyM (fieldM 1 r) (fieldM 1 c)=S (nodeM 2 [n,majorM f]) ∧ x0≠Z ∧ semW f ∧ j≤ₚ n ∧
    backChainM post (P (semExpectedM k m))=S (nodeM 3 [nodeM 2 [n,majorM f],P x0])) ∧
    nodeM 4 [j,majorM f,nodeM 0 [P x0]]=d ↔ _
  unfold moreCertM callPathM
  change _ ↔ (semExpectedM k m≠Z ∧ (pathCostM root p=callCostM (fieldM 1 c) (fieldM 2 c) ∧
    verifyM (fieldM 1 r) (fieldM 1 c)=S (nodeM 2 [n,majorM f]) ∧ x0=S (P x0)) ∧ x0≠Z ∧ semW f ∧ j≤ₚ n ∧
    backChainM post (P (semExpectedM k m))=S (nodeM 3 [nodeM 2 [n,majorM f],P x0])) ∧ d=_
  constructor
  · rintro ⟨⟨ho,hp,hv,hx,hf,hj,hb⟩,hd⟩
    exact ⟨⟨ho,⟨hp,hv,(pos hx).symm⟩,hx,hf,hj,hb⟩,hd.symm⟩
  · rintro ⟨⟨ho,⟨hp,hv,_⟩,hx,hf,hj,hb⟩,hd⟩
    exact ⟨⟨ho,hp,hv,hx,hf,hj,hb⟩,hd.symm⟩

#print axioms semKArgM
#print axioms semKFnM
#print axioms semKMoreM

#print axioms semOKNE
#print axioms guardSuccE
#print axioms semKDoneM
end
end FiniteTrace.LazyNumeric

