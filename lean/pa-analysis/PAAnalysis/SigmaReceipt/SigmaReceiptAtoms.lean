import PAAnalysis.SigmaReceipt.SigmaReceiptSemanticBase
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness BeeperPA.CutElim PALogic.PATrace

theorem atomicSound (k r : Nat) (l n : Bool) (h : (atomic k l n).holds (fun j=>unary checkPR j=1) I r) : Good r := by
  let a := unary (F (payload I)) r
  let b := unary (T (payload I)) r
  let e := envN r
  change (atomic k l n).holds _ I r at h
  cases l <;> cases n <;>
    simp only [atomic,both,holds,unlessSyntax,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
      termOK,runI,runC,termHeightEval,valueEval,modeEval,formEval,envEval,atom,neg,runP,runIncE,true_and,and_true] at h
  all_goals
    obtain ⟨_,hf,ha,hb,ht⟩ := h
    obtain ⟨t,et,_⟩ := termHeightSound a (Nat.ne_of_gt ha)
    obtain ⟨u,eu,_⟩ := termHeightSound b (Nat.ne_of_gt hb)
    change termCode t=a at et
    change termCode u=b at eu
  · refine ⟨.eq t u,?_,?_⟩
    · simpa [Body.form,formCode,et,eu,a,b] using hf.symm
    · intro hm
      rcases ht with h0|hv
      · omega
      · change test termEvalPR a e=test termEvalPR b e at hv
        rw [←et,←eu,evalRaw,evalRaw] at hv
        exact hv
  · refine ⟨.negEq t u,?_,?_⟩
    · simpa [Body.form,formCode,et,eu,a,b] using hf.symm
    · intro hm
      rcases ht with h0|hv
      · omega
      · change test termEvalPR a e<test termEvalPR b e ∨ test termEvalPR b e<test termEvalPR a e at hv
        rw [←et,←eu,evalRaw,evalRaw] at hv
        exact fun he=>hv.elim (fun h=>Nat.ne_of_lt h he) (fun h=>Nat.ne_of_gt h he)
  · refine ⟨.lt t u,?_,?_⟩
    · simpa [Body.form,formCode,et,eu,a,b] using hf.symm
    · intro hm
      rcases ht with h0|hv
      · omega
      · change test termEvalPR a e<test termEvalPR b e at hv
        rw [←et,←eu,evalRaw,evalRaw] at hv
        exact hv
  · refine ⟨.negLt t u,?_,?_⟩
    · simpa [Body.form,formCode,et,eu,a,b] using hf.symm
    · intro hm
      rcases ht with h0|hv
      · omega
      · change test termEvalPR b e<test termEvalPR a e+1 at hv
        rw [←et,←eu,evalRaw,evalRaw] at hv
        exact Nat.not_lt.mpr (Nat.lt_succ_iff.mp hv)


end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
