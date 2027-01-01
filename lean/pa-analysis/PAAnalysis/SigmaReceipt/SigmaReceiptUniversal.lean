import PAAnalysis.SigmaReceipt.SigmaReceiptAtoms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness BeeperPA.CutElim PALogic.PATrace

theorem universalSound (r : Nat) (ih : ∀ j<r,unary checkPR j=1→Good j)
    (h : universal.holds (fun j=>unary checkPR j=1) I r) : Good r := by
  let x := unary (F (payload I)) r
  let b := unary (F (T (payload I))) r
  let a := unary (F (T (T (payload I)))) r
  let rows := unary (T (T (T (payload I)))) r
  simp only [universal,both,holds,unlessSyntax,runC,runI,termOK,termHeightEval,varEval,
    formEval,modeEval,envEval,boundedE,forallE,implies,atom,runP,valueEval,runLen,true_and,and_true] at h
  obtain ⟨_,hb,fr,⟨ha,ha'⟩,hf,ht⟩ := h
  obtain ⟨bound,eb,_⟩ := termHeightSound b (Nat.ne_of_gt hb)
  have fresh : x∉bound.vars := by
    apply (varAbsent bound x).mp
    rw [eb]
    exact fr
  obtain ⟨p,hp,_⟩ := ih a ha ha'
  refine ⟨.bAll x bound p fresh,?_,?_⟩
  · change encode 5 (encode x (encode 3 (encode (encode 1 (encode (encode 0 x) (termCode bound))) (formCode p.form))))=formN r
    rw [eb,hp]
    exact hf.symm
  · intro hm
    rcases ht with bad|⟨len,each⟩
    · exact False.elim (Nat.zero_ne_one (bad.symm.trans hm))
    · apply (bAll_holds _ _ _ _ fresh).mpr
      intro i hi
      have hi' : i<test termEvalPR b (envN r) := by rw [←eb,evalRaw];exact hi
      have hh := each i hi'
      let j := termEnv (unpack rows) i
      -- The binder's owner remains the original receipt, not its paired context.
      simp only [runGet,runF,runI,decoded,runUp,formEval,modeEval] at hh
      have ho : unary (one I second) (encode i r)=r := runUp I i r
      have ea : (decode (unary (T (T (payload I))) r)).1=a := (runF _ _).symm
      rw [ho,ea] at hh
      obtain ⟨⟨hj,hj'⟩,mj,fj,ej⟩ := hh
      obtain ⟨q,hq,tq⟩ := ih j hj hj'
      have fEq : q.form=p.form := formCodeInj (hq.trans (fj.trans hp.symm))
      have eq := (envCheckExact _ _ _ _ _ _ _).mp ej
      simp only [runUp,runF,runI,decoded,envEval,runGet] at eq
      have ex : (decode (unary (payload I) r)).1=x := (runF _ _).symm
      rw [ex] at eq
      change termEnv (unpack (envN j))=(termEnv (unpack (envN r))).update x i at eq
      rw [←fEq,←eq]
      exact tq mj


end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
