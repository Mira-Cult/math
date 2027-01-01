import PASigmaReceiptModel436.BoundedCollection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge SigmaWitness
open Aperture.Graded.ArrowFloor.Model (FullInduction)
open PALogic.Spec.PA.NumericSyntax.Model (fixedTermValue termValueM)
open PALogic.Spec.PA.NumericSyntax.Model.General
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

def packedEnv (e:M):PALogic.Spec.PA.NumericSyntax.Model.General.Env M := fun i=>at2 wordGetDPR (lit i) e

theorem updateEnvExact (x:Nat)(v e:M) : packedEnv (setM x v e)=(packedEnv e).update x v := by
  funext i
  unfold packedEnv PALogic.Spec.PA.NumericSyntax.Model.General.Env.update
  rw [setMExact]
  by_cases h:i=x
  · subst i;rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (fun h'=>h (litInjective _ _ h')),ite_eq_right h]

def truthM (p:Body) (e:M) := PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds (packedEnv e) p.form

omit [Aperture.PRA.Model M] in
theorem andTruth (p q:Body)(e:M) : truthM (.and p q) e↔truthM p e∧truthM q e := by
  classical
  change (¬(truthM p e→¬truthM q e)) ↔ _
  by_cases a:truthM p e <;> by_cases b:truthM q e <;> simp [a,b]

omit [Aperture.PRA.Model M] in
theorem orTruth (p q:Body)(e:M) : truthM (.or p q) e↔truthM p e∨truthM q e := by
  classical
  change ((¬truthM p e)→truthM q e) ↔ _
  by_cases a:truthM p e <;> by_cases b:truthM q e <;> simp [a,b]

theorem exTruth (p:Body)(x:Nat)(e:M) : truthM (.ex x p) e↔∃ v,truthM p (setM x v e) := by
  classical
  change (¬∀ v,¬PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x v) p.form)↔_
  rw [Classical.not_forall_not]
  exact exists_congr fun v=>by unfold truthM;rw [updateEnvExact]

theorem allTruth (p:Body)(x:Nat)(b:Term)(fresh:x∉b.vars)(e:M) :
    truthM (.bAll x b p fresh) e↔∀ v,v<ₚ at2 termEvalPR (lit (termCode b)) e→truthM p (setM x v e) := by
  change (∀ v,termValueM ((packedEnv e).update x v) (.var x)<ₚ termValueM ((packedEnv e).update x v) b→PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds ((packedEnv e).update x v) p.form) ↔ _
  rw [fixedTermValue]
  apply forall_congr' fun v=>?_
  rw [eval_update_of_not_mem _ _ _ _ fresh]
  simp only [termValueM,PALogic.Spec.PA.NumericSyntax.Model.General.Env.update,ite_true,truthM,updateEnvExact]
  rfl

theorem atomTruthIntro (l n:Bool)(t u:Term)(e:M) : truthM (atomBody l n t u) e→
    atomTruth l n (at2 termEvalPR (lit (termCode t)) e) (at2 termEvalPR (lit (termCode u)) e) := by
  rw [fixedTermValue,fixedTermValue]
  cases l <;> cases n <;> simp only [atomBody,atomTruth,truthM,Body.form,PALogic.Spec.PA.NumericSyntax.Model.General.Form.holds,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
  · exact id
  · intro h
    rcases leOrLt (termValueM (packedEnv e) t) (termValueM (packedEnv e) u) with le|lt
    · rcases ltOrEq le with lt'|eq
      · exact .inl lt'
      · exact False.elim (h eq)
    · exact .inr lt
  · exact id
  · intro h
    rcases leOrLt (termValueM (packedEnv e) u) (termValueM (packedEnv e) t) with le|lt
    · exact leSucc le
    · exact False.elim (h lt)

theorem atomComplete (l n:Bool)(t u:Term)(e:M) : HasM (atomBody l n t u) e Z ∧ (truthM (atomBody l n t u) e→HasM (atomBody l n t u) e O) :=
  ⟨buildAtomM l n t u e Z (.inl rfl) (fun h=>False.elim (Equations.nz Z h.symm)),fun h=>buildAtomM l n t u e O (.inr rfl) (fun _=>atomTruthIntro l n t u e h)⟩

/-- Every fixed original Σ₁ body has syntax-only receipts, and every true
body has an actual truth receipt even in nonstandard models. The bounded
universal case uses the literal arithmetic induction formula collectFormula. -/
theorem completeM (B:Nat→M→Prop) (ind:FullInduction B) (p:Body) :
    ∀ e:M,HasM p e Z ∧ (truthM p e→HasM p e O) := by
  induction p with
  | eq t u => exact atomComplete false false t u
  | lt t u => exact atomComplete true false t u
  | negEq t u => exact atomComplete false true t u
  | negLt t u => exact atomComplete true true t u
  | and p q ih jh=>
    intro e
    refine ⟨buildBinaryM false p q e Z Z Z (.inl rfl) (ih e).1 (jh e).1 (fun h=>False.elim (Equations.nz Z h.symm)),?_⟩
    intro h
    obtain ⟨a,b⟩:=(andTruth p q e).mp h
    exact buildBinaryM false p q e O O O (.inr rfl) ((ih e).2 a) ((jh e).2 b) (fun _=>⟨rfl,rfl⟩)
  | or p q ih jh=>
    intro e
    refine ⟨buildBinaryM true p q e Z Z Z (.inl rfl) (ih e).1 (jh e).1 (fun h=>False.elim (Equations.nz Z h.symm)),?_⟩
    intro h
    rcases (orTruth p q e).mp h with a|b
    · exact buildBinaryM true p q e O O Z (.inr rfl) ((ih e).2 a) (jh e).1 (fun _=>.inl rfl)
    · exact buildBinaryM true p q e O Z O (.inr rfl) (ih e).1 ((jh e).2 b) (fun _=>.inr rfl)
  | ex x p ih=>
    intro e
    refine ⟨buildExM p x e Z Z (.inl rfl) (ih (setM x Z e)).1,?_⟩
    intro h
    obtain ⟨v,hv⟩ := (exTruth p x e).mp h
    exact buildExM p x e O v (.inr rfl) ((ih (setM x v e)).2 hv)
  | bAll x b p fresh ih=>
    intro e
    refine ⟨buildAllM p x b fresh e Z Z (.inl rfl) (ih e).1 (fun h=>False.elim (Equations.nz Z h.symm)),?_⟩
    intro h
    let N := at2 termEvalPR (lit (termCode b)) e
    have each (i:M) (hi:i<ₚ N) : ∃ r,at3 (childReqPR p x) i r e=O := by
      obtain ⟨r,hr⟩ := (ih (setM x i e)).2 ((allTruth p x b fresh e).mp h i hi)
      exact ⟨r,(childReqExact p x i r e).mpr hr⟩
    obtain ⟨w,wl,hw⟩ := collectRows B ind (childReqPR p x) N e each
    exact buildAllM p x b fresh e w O (.inr rfl) (ih e).1 (fun _=>⟨wl,fun i hi=>hw i (wl ▸ hi)⟩)

theorem fixedReceiptIntro (B:Nat→M→Prop)(ind:FullInduction B)(p:Body)(e:M)(h:truthM p e) :
    ∃ r,at3 verifyPR (lit (encodeFormula p.form)) e r=O := by
  obtain ⟨r,a,b,c,d⟩ := (completeM B ind p e).2 h
  exact ⟨r,(verifyFixed p.form e r).mpr ⟨b,c,d,a⟩⟩
#print axioms fixedReceiptIntro
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
