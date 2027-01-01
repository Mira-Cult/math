import PAAnalysis.SigmaReceipt.SigmaReceiptAtoms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness BeeperPA.CutElim PALogic.PATrace

theorem binarySound (k r : Nat) (disj : Bool)
    (ih : ∀ j<r,unary checkPR j=1→Good j)
    (h : (binary k disj).holds (fun j=>unary checkPR j=1) I r) : Good r := by
  let a := unary (F (payload I)) r
  let b := unary (T (payload I)) r
  let e := envN r
  cases disj <;>
    simp only [binary,both,holds,unlessSyntax,truth,runC,runI,formEval,modeEval,envEval,
      orE,andE,neg,implies,runP,Bool.false_eq_true,ite_true,ite_false,true_and,and_true] at h
  all_goals
    obtain ⟨_,⟨ha,ha'⟩,⟨hb,hb'⟩,hf,ht⟩ := h
    obtain ⟨p,hp,tp⟩ := ih a ha ha'
    obtain ⟨q,hq,tq⟩ := ih b hb hb'
  · refine ⟨.and p q,?_,?_⟩
    · change encode 4 (encode 3 (encode (formCode p.form) (encode 4 (formCode q.form)))) = formN r
      rw [hp,hq]
      exact hf.symm
    · intro hm
      rcases ht with bad|⟨⟨ma,ea⟩,⟨mb,eb⟩⟩
      · exact False.elim (Nat.zero_ne_one (bad.symm.trans hm))
      · apply (and_holds _ _ _).mpr
        change envN a=envN r at ea
        change envN b=envN r at eb
        exact ⟨ea ▸ tp ma,eb ▸ tq mb⟩
  · refine ⟨.or p q,?_,?_⟩
    · change encode 3 (encode (encode 4 (formCode p.form)) (formCode q.form))=formN r
      rw [hp,hq]
      exact hf.symm
    · intro hm
      rcases ht with bad|⟨ma,ea⟩|⟨mb,eb⟩
      · exact False.elim (Nat.zero_ne_one (bad.symm.trans hm))
      · change envN a=envN r at ea
        exact (or_holds _ _ _).mpr (.inl (ea ▸ tp ma))
      · change envN b=envN r at eb
        exact (or_holds _ _ _).mpr (.inr (eb ▸ tq mb))

theorem existentialSound (r : Nat) (ih : ∀ j<r,unary checkPR j=1→Good j)
    (h : existential.holds (fun j=>unary checkPR j=1) I r) : Good r := by
  let x := unary (F (payload I)) r
  let v := unary (F (T (payload I))) r
  let a := unary (T (T (payload I))) r
  simp only [existential,both,holds,unlessSyntax,runC,runI,formEval,modeEval,envEval,existsE,forallE,neg,runP,true_and,and_true] at h
  obtain ⟨_,⟨ha,ha'⟩,hf,ht⟩ := h
  obtain ⟨p,hp,tp⟩ := ih a ha ha'
  refine ⟨.ex x p,?_,?_⟩
  · change encode 4 (encode 5 (encode x (encode 4 (formCode p.form))))=formN r
    rw [hp]
    exact hf.symm
  · intro hm
    rcases ht with bad|⟨ma,ea⟩
    · exact False.elim (Nat.zero_ne_one (bad.symm.trans hm))
    · have eq := (envCheckExact _ _ _ _ _ _ _).mp ea
      simp only [envEval,runI] at eq
      change termEnv (unpack (envN a))=(termEnv (unpack (envN r))).update x v at eq
      apply (ex_holds _ _ _).mpr
      refine ⟨v,?_⟩
      rw [←eq]
      exact tp ma


end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
