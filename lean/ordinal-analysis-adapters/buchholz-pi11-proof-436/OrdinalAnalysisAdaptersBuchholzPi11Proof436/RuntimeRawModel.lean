import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeModelCore
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (runtimePR field tag mk evalPR retPR callPR loopPR numPR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
local notation "m#" n => modelNumeral n
theorem mkMList {n : Nat} (i : Nat) (ps : List (PR n)) (v : Fin n→M) :
    eval (mk i ps) v=packM (modelNumeral i::ps.map (fun p=>eval p v)) := mkM i ps v
theorem numeralEqM (i j : Nat) : (modelNumeral (M:=M) i=modelNumeral j) ↔ i=j :=
  ⟨numeralMInj i j,congrArg modelNumeral⟩

theorem numeralZeroM (i : Nat) : (modelNumeral (M:=M) i=Z) ↔ i=0 := numeralEqM i 0
theorem zeroNumeralM (i : Nat) : (Z=modelNumeral (M:=M) i) ↔ 0=i := numeralEqM 0 i
omit [Ops M] [Model M] in
theorem finCasesOneM (c d : M) : Fin.cases c (push d Fin.elim0) (1 : Fin 2)=d := rfl

macro "runtime_model_simp" : tactic => `(tactic|
  simp only [runtimePR,eqIfE',constantM,tag,fieldM,slotPackM,switchStepModel,
    Equations.proj,finCasesOneM,push,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Option.getD_none,
    List.map_cons,List.map_nil,evalPR,retPR,callPR,loopPR,numPR,incE,mkMList,
    chooseE,oneE,predE,pairE,condZ,condNZ,Equations.zero,numeralEqM,numeralZeroM,zeroNumeralM,Equations.nz,not_false_eq_true,
    ite_eq_left,ite_eq_right, Nat.reduceEqDiff])

theorem terminalRM (p : PR 3) (v d : M) :
    at2 (runtimePR p) (packM [m# 1,v,packM [m# 0]]) d=Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
  · runtime_model_simp
    rw [condNZ hd]

theorem numeralEvalRM (p : PR 3) (n e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 1,n],e,k]) d =
      if d=Z then S (packM [m# 1,packM [m# 0,n],k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
  · runtime_model_simp
    rw [condNZ hd,ite_eq_right hd]

theorem drawEvalRM (p : PR 3) (e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 6],e,k]) d= S (packM [m# 1,packM [m# 0,d],k]) := by
  unfold at2
  runtime_model_simp

theorem appEvalRM (p : PR 3) (f x e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 3,f,x],e,k]) d=
      if d=Z then S (packM [m# 0,f,e,packM [m# 1,x,e,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem appArgRM (p : PR 3) (v x e k d : M) :
    at2 (runtimePR p) (packM [m# 1,v,packM [m# 1,x,e,k]]) d=
      if d=Z then S (packM [m# 0,x,e,packM [m# 2,v,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem appFnRM (p : PR 3) (v a k d : M) :
    at2 (runtimePR p) (packM [m# 1,a,packM [m# 2,v,k]]) d=
      if d=Z then S (packM [m# 2,v,a,k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem lamEvalRM (p : PR 3) (t e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 2,t],e,k]) d=
      if d=Z then S (packM [m# 1,packM [m# 1,t,e],k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem lamCallRM (p : PR 3) (t e a k d : M) :
    at2 (runtimePR p) (packM [m# 2,packM [m# 1,t,e],a,k]) d=
      if d=Z then S (packM [m# 0,t,consN a e,k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem recEvalRM (p : PR 3) (n z s e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 7,n,z,s],e,k]) d =
      if d=Z then S (packM [m# 0,n,e,packM [m# 4,z,s,e,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem recNRM (p : PR 3) (n z s e k d : M) :
    at2 (runtimePR p) (packM [m# 1,packM [m# 0,n],packM [m# 4,z,s,e,k]]) d =
      if d=Z then S (packM [m# 0,z,e,packM [m# 5,n,s,e,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem recZRM (p : PR 3) (v n s e k d : M) :
    at2 (runtimePR p) (packM [m# 1,v,packM [m# 5,n,s,e,k]]) d =
      if d=Z then S (packM [m# 0,s,e,packM [m# 6,n,v,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem recSRM (p : PR 3) (f n z k d : M) :
    at2 (runtimePR p) (packM [m# 1,f,packM [m# 6,n,z,k]]) d =
      if d=Z then S (packM [m# 3,m# 0,n,z,f,k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem loopZeroRM (p : PR 3) (i z f k d : M) :
    at2 (runtimePR p) (packM [m# 3,i,m# 0,z,f,k]) d =
      if d=Z then S (packM [m# 1,z,k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    change cond Z _ _ = _
    rw [condZ]
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem loopSuccRM (p : PR 3) (i n z f k d : M) :
    at2 (runtimePR p) (packM [m# 3,i,S n,z,f,k]) d =
      if d=Z then S (packM [m# 2,f,packM [m# 0,i],packM [m# 7,i,n,z,f,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    rw [condNZ (Equations.nz n),predS]
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem recAtRM (p : PR 3) (g i n z f k d : M) :
    at2 (runtimePR p) (packM [m# 1,g,packM [m# 7,i,n,z,f,k]]) d =
      if d=Z then S (packM [m# 2,g,z,packM [m# 8,i,n,f,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem recNextRM (p : PR 3) (z i n f k d : M) :
    at2 (runtimePR p) (packM [m# 1,z,packM [m# 8,i,n,f,k]]) d =
      if d=Z then S (packM [m# 3,S i,n,z,f,k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem genEvalRM (p : PR 3) (t e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 4,t],e,k]) d=
      if d=Z then S (packM [m# 1,packM [m# 2,t,e],k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem specEvalRM (p : PR 3) (t e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 5,t],e,k]) d=
      if d=Z then S (packM [m# 0,t,e,packM [m# 3,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem openReturnRM (p : PR 3) (v k d : M) :
    at2 (runtimePR p) (packM [m# 1,v,packM [m# 3,k]]) d=
      if d=Z ∧ slot (m# 0) v=m# 2 then S (packM [m# 0,slot (m# 1) v,slot (m# 2) v,k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem primEvalRM (p : PR 3) (c t u e k d : M) :
    at2 (runtimePR p) (packM [m# 0,packM [m# 8,c,t,u],e,k]) d =
      if d=Z then S (packM [m# 0,t,e,packM [m# 9,c,u,e,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

theorem primLeftRM (p : PR 3) (c v u e k d : M) :
    at2 (runtimePR p) (packM [m# 1,v,packM [m# 9,c,u,e,k]]) d =
      if d=Z ∧ slot (m# 0) v=m# 0 then S (packM [m# 0,u,e,packM [m# 10,c,slot (m# 1) v,k]]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    try simp only [eq_self, true_and,condZ,ite_eq_left,Equations.nz,predS] at *
    try rfl
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]

#print axioms numeralEvalRM
end ParameterFreeReaders.Buchholz.ID.Candidates
