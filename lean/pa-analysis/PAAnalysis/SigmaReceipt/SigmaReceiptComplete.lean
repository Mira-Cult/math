import PAAnalysis.SigmaReceipt.SigmaReceiptBuildConnectives
import PAAnalysis.SigmaReceipt.SigmaReceiptBuildUniversal
import PAAnalysis.SigmaReceipt.SigmaReceiptSound
import PAAnalysis.SigmaReceipt.SigmaSyntaxTop
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness BeeperPA.CutElim PALogic.PATrace

private theorem noTruth (P : Prop) : 0=1→P := fun h=>False.elim (Nat.zero_ne_one h)

/-- Actual PR checker has a syntax witness independently of truth, and
has a truth witness whenever the original PA formula is true. -/
theorem build (b : Body) (w : Word) : Has b w 0 ∧
    (b.form.holds (termEnv w)→Has b w 1) := by
  induction b generalizing w with
  | eq t u => exact ⟨buildAtom false false t u w 0 (.inl rfl) (noTruth _),
      fun h=>buildAtom false false t u w 1 (.inr rfl) (fun _=>h)⟩
  | lt t u => exact ⟨buildAtom true false t u w 0 (.inl rfl) (noTruth _),
      fun h=>buildAtom true false t u w 1 (.inr rfl) (fun _=>h)⟩
  | negEq t u => exact ⟨buildAtom false true t u w 0 (.inl rfl) (noTruth _),
      fun h=>buildAtom false true t u w 1 (.inr rfl) (fun _=>h)⟩
  | negLt t u => exact ⟨buildAtom true true t u w 0 (.inl rfl) (noTruth _),
      fun h=>buildAtom true true t u w 1 (.inr rfl) (fun _=>h)⟩
  | and p q ip iq =>
    refine ⟨buildBinary p q false w 0 0 0 (.inl rfl) (ip w).1 (iq w).1 (noTruth _),?_⟩
    intro h
    obtain ⟨hp,hq⟩ := (and_holds _ _ _).mp h
    exact buildBinary p q false w 1 1 1 (.inr rfl) ((ip w).2 hp) ((iq w).2 hq) (fun _=>⟨rfl,rfl⟩)
  | or p q ip iq =>
    refine ⟨buildBinary p q true w 0 0 0 (.inl rfl) (ip w).1 (iq w).1 (noTruth _),?_⟩
    intro h
    rcases (or_holds _ _ _).mp h with hp|hq
    · exact buildBinary p q true w 1 1 0 (.inr rfl) ((ip w).2 hp) (iq w).1 (fun _=>.inl rfl)
    · exact buildBinary p q true w 1 0 1 (.inr rfl) (ip w).1 ((iq w).2 hq) (fun _=>.inr rfl)
  | ex x p ip =>
    refine ⟨buildExists p x 0 w 0 (.inl rfl) (ip (setAt w x 0)).1,?_⟩
    intro h
    obtain ⟨v,hv⟩ := (ex_holds _ _ _).mp h
    have hp : p.form.holds (termEnv (setAt w x v)) := by rw [setAtExact];exact hv
    exact buildExists p x v w 1 (.inr rfl) ((ip (setAt w x v)).2 hp)
  | bAll x bound p fresh ip =>
    refine ⟨buildAll p x bound fresh w [] 0 (.inl rfl) (ip w).1 (noTruth _),?_⟩
    intro h
    classical
    let N := bound.eval (termEnv w)
    have hAll (i : Fin N) : Has p (setAt w x i.val) 1 := by
      apply (ip _).2
      rw [setAtExact]
      exact (bAll_holds _ _ _ _ fresh).mp h i.val i.isLt
    let selected (i : Fin N) : Nat := (hAll i).choose
    let rows : Word := List.ofFn selected
    have hl : rows.length=N := List.length_ofFn
    apply buildAll p x bound fresh w rows 1 (.inr rfl) (ip w).1
    intro _
    refine ⟨hl,fun i hi=>?_⟩
    have hi' : i<N := hl ▸ hi
    have eq : termEnv rows i=selected ⟨i,hi'⟩ := by
      change rows[i]?.getD 0=selected ⟨i,hi'⟩
      rw [List.getElem?_eq_getElem hi]
      simp [rows]
    rw [eq]
    exact (hAll ⟨i,hi'⟩).choose_spec

/-- Exact arithmetical truth predicate using the original, *canonical*
formula code. Invalid codes have no accepted receipt. -/
theorem truthReceiptExact (f e : Nat) : (∃ r,test3 verifyPR f e r=1) ↔
    ∃ q : Form,encodeFormula q=f ∧ Sigma1Form q ∧ q.holds (termEnv (unpack e)) := by
  constructor
  · rintro ⟨r,h⟩;exact verifySound f e r h
  · rintro ⟨q,rfl,hq,ht⟩
    obtain ⟨b,hb⟩ := (sigmaExact q).mp hq
    have bh : b.form.holds (termEnv (unpack e)) := hb.symm ▸ ht
    obtain ⟨r,ok,hm,hf,he⟩ := (build b (unpack e)).2 bh
    refine ⟨r,(verifyExact _ _ _).mpr ⟨⟨q,rfl⟩,?_,?_,?_,ok⟩⟩
    · simpa only [modeEval,runI] using hm
    · simp only [formEval,runI,encodeFormula,decoded,hf,hb]
    · simpa only [envEval,runI,pack_unpack] using he

/-- Syntax receipts do not require any true instance of the formula.
In particular false Σ₁ statements also satisfy this antecedent. -/
theorem syntaxReceiptExact (f e : Nat) : (∃ r,test3 syntaxPR f e r=1) ↔
    ∃ q : Form,encodeFormula q=f ∧ Sigma1Form q := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨⟨q,hq⟩,_,hf,_,ok⟩ := (syntaxExact _ _ _).mp h
    obtain ⟨b,hb,_⟩ := sound r ok
    have eq : b.form=q := formCodeInj (hb.trans (hf.trans (by rw [←hq,encodeFormula,decoded])))
    exact ⟨q,hq,eq ▸ b.sigma⟩
  · rintro ⟨q,rfl,hq⟩
    obtain ⟨b,hb⟩ := (sigmaExact q).mp hq
    obtain ⟨r,ok,hm,hf,he⟩ := (build b (unpack e)).1
    refine ⟨r,(syntaxExact _ _ _).mpr ⟨⟨q,rfl⟩,hm,?_,?_,ok⟩⟩
    · simp only [encodeFormula,decoded,hf,hb]
    · simpa only [pack_unpack] using he

#print axioms build
#print axioms truthReceiptExact
#print axioms syntaxReceiptExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
