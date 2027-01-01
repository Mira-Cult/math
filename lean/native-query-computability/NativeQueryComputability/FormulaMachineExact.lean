import NativeQueryComputability.FormulaMachine

namespace NativeQuery.FormulaMachine
open Aperture Aperture.Batch Aperture.KB Aperture.Bridge
open Aperture.Graded.PrimitiveDescent.Walk (form num)
open Aperture.Graded.PrimitiveDescent.Index (serial)
open Aperture.ComputabilityBridge NativeQuery.FormulaNumerics
open Nat.Partrec.Code Z3Source
noncomputable section
set_option maxRecDepth 10000

theorem argsOfFn {n : Nat} (xs : Fin n→Nat) (y : Nat) :
    args (env (List.ofFn xs) y)=List.ofFn xs := argsEnv _ _
theorem getVec {n : Nat} (xs : Fin n→Nat) (i : Fin n) :
    (List.ofFn xs).getD i.val 0=xs i := by
  simp [List.getD,i.isLt]

theorem rangeSucc (n : Nat) : (List.range n).map Nat.succ=List.ofFn (fun i : Fin n=>i.val+1) := by
  apply List.ext_getElem
  · simp
  · intros; simp

theorem argEnvExact {n : Nat} (m i y : Nat) (xs : Fin n→Nat) :
    argumentEnv m i (env (List.ofFn xs) y)=
      env (List.ofFn fun j=>shiftToken m (xs j)) (i+1) := by
  simp [argumentEnv,argsEnv,List.map_ofFn,Function.comp_def]
theorem funEnvExact {n : Nat} (m y : Nat) (xs : Fin n→Nat) :
    functionEnv m (env (List.ofFn xs) y)=
      env (List.ofFn fun i : Fin m=>i.val+1) (shiftToken m y) := by
  rw [functionEnv,outEnv,rangeSucc]
theorem baseEnvExact {n : Nat} (y : Nat) (xs : Fin (n+1)→Nat) :
    baseEnv (env (List.ofFn xs) y)=env (List.ofFn fun j=>shiftToken 1 (xs j.succ)) 1 := by
  simp [baseEnv,argsEnv,List.ofFn_succ,List.map_ofFn,Function.comp_def]
theorem stepEnvExact {n : Nat} (y : Nat) (xs : Fin (n+1)→Nat) :
    stepEnv (env (List.ofFn xs) y)=env (List.ofFn (cons 2 (cons 3 (fun j=>shiftToken 3 (xs j.succ))))) 1 := by
  simp [stepEnv,argsEnv,List.ofFn_succ,List.map_ofFn,cons,Function.comp_def]

theorem recHelperEval (b f x y : Nat) :
    eval recHelper (Nat.pair b (Nat.pair f (Nat.pair x y)))=Part.some (recPart b f x y) := by
  unfold recHelper
  rw [helperEval,Nat.unpair_pair,Nat.unpair_pair,Nat.unpair_pair]

theorem recMachineEval (b f : Machine) (e u v : Nat)
    (hb : eval b (baseEnv e)=Part.some u) (hf : eval f (stepEnv e)=Part.some v) :
    eval (recMachine b f) e=Part.some (recPart u v ((args e).getD 0 0) (out e)) := by
  exact evalComp (evalPair (evalComp (helperEval _ _ _) hb)
    (evalPair (evalComp (helperEval _ _ _) hf)
      (evalPair (helperEval _ _ _) (helperEval _ _ _)))) (recHelperEval _ _ _ _)

theorem compMachineEval (m : Nat) (f : Machine) (gs : Fin m→Machine) (e : Nat)
    (F : Fm) (G : Fin m→Fm)
    (hf : eval f (functionEnv m e)=Part.some (form F))
    (hg : ∀ i : Fin m, eval (gs i) (argumentEnv m i.val e)=Part.some (form (G i))) :
    eval (compMachine m f (List.ofFn gs)) e=Part.some (form (Formula.exVec m (.and (Formula.conjunction m G) F))) := by
  have h := conjunctionMachineEval gs G e hg
  have hf' : eval (.comp f (curry (binaryHelper functionEnv functionEnvPR) m)) e=Part.some (form F) := by
    apply evalComp _ hf
    rw [eval_curry]
    exact binaryHelperEval _ _ _ _
  have e' := andPairEval h hf'
  unfold compMachine
  apply evalComp e'
  rw [eval_curry,binaryHelperEval]
  exact congrArg Part.some (wrapEx_eq m (.and (Formula.conjunction m G) F))

attribute [local irreducible] Aperture.Batch.encode
theorem directExact {n : Nat} (p : PR n) (xs : Fin n→Nat) (y : Nat) :
    eval (formulaOps.direct p) (env (List.ofFn xs) y)=
      Part.some (form (Formula.represent p (fun i=>token (xs i)) (token y))) := by
  induction p generalizing y with
  | zero =>
    change eval (helper baseZero baseZeroPR) _=_
    rw [helperEval]
    simp [baseZero,outEnv,tokenCode_eq,Formula.represent,eqCode_eq]
  | succ =>
    change eval (helper baseSucc baseSuccPR) _=_
    rw [helperEval]
    simp [baseSucc,outEnv,argsEnv,tokenCode_eq,Formula.represent]
    rfl
  | proj i =>
    change eval (curry (binaryHelper baseProj baseProjPR) i.val) _=_
    rw [eval_curry,binaryHelperEval]
    simp [baseProj,outEnv,argsEnv,tokenCode_eq,Formula.represent,eqCode_eq]
  | @comp n m f gs hf hg =>
    rw [Formula.represent]
    change eval (compMachine m (formulaOps.direct f) (List.ofFn fun i=>formulaOps.direct (gs i))) _=_
    apply compMachineEval
    · rw [funEnvExact,hf]
      simp only [tokenShift]; rfl
    · intro i
      rw [argEnvExact,hg]
      simp only [tokenShift]; rfl
  | @recN n b f hb hf =>
    change eval (recMachine (formulaOps.direct b) (formulaOps.direct f)) _=_
    have hB := hb (fun j=>shiftToken 1 (xs j.succ)) 1
    have hF := hf (cons 2 (cons 3 (fun j=>shiftToken 3 (xs j.succ)))) 1
    rw [←baseEnvExact y xs] at hB
    rw [←stepEnvExact y xs] at hF
    have q : (List.ofFn xs).getD 0 0=xs 0 := by simp [List.getD]
    rw [recMachineEval _ _ _ _ _ hB hF,argsEnv,outEnv,q,Formula.represent]
    have e : (fun i=>token (cons 2 (cons 3 (fun j=>shiftToken 3 (xs j.succ))) i)) =
        Formula.terms (.var 1) (Formula.terms (.var 2) (fun j=>Formula.shift 3 (token (xs j.succ)))) := by
      funext i
      refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>tokenShift _ _) j) i
    rw [e]
    simp only [tokenShift]
    unfold recPart basePart stepPart allCode impCode andCode
    rw [tokenCode_eq,tokenCode_eq,graphCode_eq]
    simp only [form]
    rfl

theorem compileExact (p : PR 2) :
    eval (compile (serial p)) (env [1,2] 0)=Part.some (form (Formula.formula p)) := by
  rw [compile,FoldOps.fold_serial]
  have h := directExact p (cons 1 (cons 2 Fin.elim0)) 0
  have e : (fun i=>token (cons 1 (cons 2 Fin.elim0) i)) = Formula.terms (.var 0) (Formula.terms (.var 1) Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>k.elim0) j) i
  rw [e] at h
  exact h

#print axioms compileExact
end
end NativeQuery.FormulaMachine
