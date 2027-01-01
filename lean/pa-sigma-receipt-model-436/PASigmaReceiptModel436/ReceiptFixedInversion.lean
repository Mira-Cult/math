import PASigmaReceiptModel436.ReceiptTruthView
import PASigmaReceiptModel436.ReceiptCompleteness

/-! Invert a receipt against the exact fixed original Σ1 body. The
constructor checks work over arbitrary model codes, with no appeal to
standard-model reflection or full induction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge SigmaWitness
open PALogic.Spec.PA.NumericSyntax.Model (literalPair fixedTermValue termValueM)
open PALogic.Spec.PA.NumericSyntax.Model.General
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n
attribute [local instance] Classical.propDecidable

private theorem pairEqM (a b c d : M) : pairN a b=pairN c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨by simpa only [fstPair] using congrArg Aperture.PRA.Packed.F h,
      by simpa only [sndPair] using congrArg Aperture.PRA.Packed.G h⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem litEqM (a b : Nat) : ((lit a:M)=lit b) ↔ a=b :=
  ⟨litInjective _ _,fun h=>congrArg lit h⟩

private theorem atomViewOnly (l n : Bool) (t u : Term) (e : M)
    (h : TruthView (lit (formCode (atomBody l n t u).form)) e) :
    atomTruth l n (at2 termEvalPR (lit (termCode t)) e) (at2 termEvalPR (lit (termCode u)) e) := by
  cases h with
  | atom l' n' a b hf ht =>
    cases l <;> cases n <;> cases l' <;> cases n' <;>
      simp [atomBody,Body.form,formCode,literalPair,atomM,negM,pairEqM,litEqM] at hf
    all_goals
      obtain ⟨rfl,rfl⟩:=hf
      exact ht
  | binary d a b hf ha hb ht =>
    cases l <;> cases n <;> cases d <;>
      simp [atomBody,Body.form,formCode,literalPair,atomM,negM,impM,andM,orM,pairEqM,litEqM] at hf
  | existential x v a hf ha hm hu =>
    cases l <;> cases n <;>
      simp [atomBody,Body.form,formCode,literalPair,atomM,negM,allM,exM,pairEqM,litEqM] at hf
  | universal x b a rows hf hc =>
    cases l <;> cases n <;>
      simp [atomBody,Body.form,formCode,literalPair,atomM,negM,allM,boundedM,pairEqM,litEqM] at hf

private theorem binaryViewOnly (d : Bool) (p q : Body) (e : M)
    (h : TruthView (lit (formCode (binaryBody d p q).form)) e) :
    if d then HasM p e O∨HasM q e O else HasM p e O∧HasM q e O := by
  cases h with
  | atom l n a b hf ht =>
    cases d <;> cases l <;> cases n <;>
      simp [binaryBody,atomBody,Body.form,Form.and,Form.or,formCode,literalPair,atomM,negM,pairEqM,litEqM] at hf
  | binary d' a b hf ha hb ht =>
    cases d <;> cases d' <;>
      simp [binaryBody,Body.form,Form.and,Form.or,formCode,literalPair,andM,orM,impM,negM,pairEqM,litEqM] at hf
    · simp only [runIM] at hf
      obtain ⟨af,bf⟩:=hf
      exact ⟨⟨a,ht.1.1,ht.1.2.1,af.symm,ht.1.2.2⟩,⟨b,ht.2.1,ht.2.2.1,bf.symm,ht.2.2.2⟩⟩
    · simp only [runIM] at hf
      obtain ⟨af,bf⟩:=hf
      exact ht.imp (fun h=>⟨a,h.1,h.2.1,af.symm,h.2.2⟩) (fun h=>⟨b,h.1,h.2.1,bf.symm,h.2.2⟩)
  | existential x v a hf ha hm hu =>
    cases d <;>
      simp [binaryBody,Body.form,Form.and,Form.or,formCode,literalPair,negM,allM,exM,pairEqM,litEqM] at hf
  | universal x b a rows hf hc =>
    cases d <;>
      simp [binaryBody,Body.form,Form.and,Form.or,formCode,literalPair,negM,allM,boundedM,pairEqM,litEqM] at hf

private theorem exViewOnly (x : Nat) (p : Body) (e : M)
    (h : TruthView (lit (formCode (Body.ex x p).form)) e) :
    ∃ v a : M, acceptedM a ∧ ⟦mode I,a⟧=O ∧ ⟦form I,a⟧=lit (formCode p.form) ∧ envRel (lit x) v e ⟦env I,a⟧ := by
  cases h with
  | atom l n a b hf ht =>
    cases l <;> cases n <;> simp [Body.form,Form.ex,formCode,literalPair,atomM,negM,pairEqM,litEqM] at hf
  | binary d a b hf ha hb ht =>
    cases d <;> simp [Body.form,Form.ex,formCode,literalPair,andM,orM,impM,negM,pairEqM,litEqM] at hf
  | existential x' v a hf ha hm hu =>
    simp [Body.form,Form.ex,formCode,literalPair,exM,allM,negM,pairEqM,litEqM] at hf
    simp only [runIM] at hf
    obtain ⟨rfl,af⟩:=hf
    exact ⟨v,a,ha,hm,af.symm,hu⟩
  | universal x' b a rows hf hc =>
    simp [Body.form,Form.ex,formCode,literalPair,boundedM,allM,negM,pairEqM,litEqM] at hf

private theorem allViewOnly (x : Nat) (bound : Term) (p : Body) (fresh : x∉bound.vars) (e : M)
    (h : TruthView (lit (formCode (Body.bAll x bound p fresh).form)) e) :
    ∀ i : M, i<ₚ at2 termEvalPR (lit (termCode bound)) e →
      ∃ a : M, acceptedM a ∧ ⟦mode I,a⟧=O ∧ ⟦form I,a⟧=lit (formCode p.form) ∧ envRel (lit x) i e ⟦env I,a⟧ := by
  cases h with
  | atom l n a b hf ht =>
    cases l <;> cases n <;> simp [Body.form,Form.bAll,formCode,literalPair,atomM,negM,pairEqM,litEqM] at hf
  | binary d a b hf ha hb ht =>
    cases d <;> simp [Body.form,Form.bAll,formCode,literalPair,andM,orM,impM,negM,pairEqM,litEqM] at hf
  | existential x' v a hf ha hm hu =>
    simp [Body.form,Form.bAll,formCode,literalPair,exM,allM,negM,pairEqM,litEqM] at hf
  | universal x' b a rows hf hc =>
    simp [Body.form,Form.bAll,formCode,termCode,literalPair,boundedM,allM,atomM,impM,pairEqM,litEqM] at hf
    simp only [runIM] at hf
    obtain ⟨rfl,hbound,af⟩:=hf
    obtain ⟨_,rfl⟩:=hbound
    intro i hi
    let c:=at2 wordGetDPR i rows
    obtain ⟨ca,cm,cf,cu⟩:=hc i hi
    exact ⟨c,ca,cm,cf.trans af.symm,cu⟩

private theorem envRelUpdate (x : Nat) (v e f : M) (h : envRel (lit x) v e f) :
    packedEnv f=packedEnv (setM x v e) := by
  funext i;unfold packedEnv
  rw [setMExact];exact h (lit i)

private theorem atomTruthElim (l n:Bool)(t u:Term)(e:M) :
    atomTruth l n (at2 termEvalPR (lit (termCode t)) e) (at2 termEvalPR (lit (termCode u)) e) →
      truthM (atomBody l n t u) e := by
  rw [fixedTermValue,fixedTermValue]
  cases l <;> cases n <;> simp only [atomBody,atomTruth,truthM,Body.form,PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
  · exact id
  · intro h eq
    change termValueM (fun x=>at2 wordGetDPR (lit x) e) t=termValueM (fun x=>at2 wordGetDPR (lit x) e) u at eq
    rcases h with lt|lt
    · exact notLT _ (eq ▸ lt)
    · exact notLT _ (eq ▸ lt)
  · exact id
  · intro h lt
    exact notLT _ (leTrans lt (lePred h))

/-- Actual arbitrary-model soundness for each fixed original Σ1 body.
The model need only satisfy PRA; full arithmetic induction and
comprehension are not used. -/
theorem fixedReceiptSound (p : Body) (e : M) (h : HasM p e O) : truthM p e := by
  induction p generalizing e with
  | eq t u =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    exact atomTruthElim false false t u e (atomViewOnly false false t u e hv)
  | lt t u =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    exact atomTruthElim true false t u e (atomViewOnly true false t u e hv)
  | negEq t u =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    exact atomTruthElim false true t u e (atomViewOnly false true t u e hv)
  | negLt t u =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    exact atomTruthElim true true t u e (atomViewOnly true true t u e hv)
  | and p q ih jh =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    obtain ⟨a,b⟩:=binaryViewOnly false p q e hv
    exact (andTruth p q e).mpr ⟨ih _ a,jh _ b⟩
  | or p q ih jh =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    have ab:=binaryViewOnly true p q e hv
    exact (orTruth p q e).mpr (ab.imp (ih _) (jh _))
  | ex x p ih =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    obtain ⟨v,a,ca,cm,cf,cu⟩:=exViewOnly x p e hv
    apply (exTruth p x e).mpr
    refine ⟨v,?_⟩
    have res := ih _ ⟨a,ca,cm,cf,rfl⟩
    unfold truthM at res ⊢
    rwa [envRelUpdate _ _ _ _ cu] at res
  | bAll x b p fresh ih =>
    obtain ⟨r,ha,hm,hf,he⟩:=h
    have hv:=truthView r ha hm
    rw [hf,he] at hv
    apply (allTruth p x b fresh e).mpr
    intro i hi
    obtain ⟨a,ca,cm,cf,cu⟩:=allViewOnly x b p fresh e hv i hi
    have res := ih _ ⟨a,ca,cm,cf,rfl⟩
    unfold truthM at res ⊢
    rwa [envRelUpdate _ _ _ _ cu] at res

theorem verifyFixedSound (p : Body) (e r : M) (h : at3 verifyPR (lit (encodeFormula p.form)) e r=O) :
    truthM p e := by
  obtain ⟨m,f,en,a⟩ := (verifyFixed p.form e r).mp h
  exact fixedReceiptSound p e ⟨r,a,m,f,en⟩

#print axioms verifyFixedSound
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
