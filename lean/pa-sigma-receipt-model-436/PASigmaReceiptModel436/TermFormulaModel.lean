import PRALogic.ModelAutomation.ParametricRow
import PALogic.NumericCheck.PATermPR
import PRALogic.ModelAutomation.StandardNumerals
import PALogic.FormulaSemantics


/-! Exact original PA term-evaluation PR equations in every PRA model.
The term code itself may be nonstandard in the individual constructor laws. -/
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE
@[local simp] theorem evalLitEq (a b:Nat) : ((lit a:M)=lit b) ↔ a=b := ⟨litInjective _ _,fun h=>congrArg lit h⟩
private theorem litNZ' (n:Nat) (h:n≠0) : (lit n:M)≠Z := fun e=>h ((evalLitEq n 0).mp e)
private def valueStep := chooseZero pK (two wordGetDPR pA pParam)
    (eqIf pK (constant 1) .zero
      (eqIf pK (constant 2) (inc (pLook pA))
        (eqIf pK (constant 3) (add (pLook pL) (pLook pR))
          (eqIf pK (constant 4) (two mulPR (pLook pL) (pLook pR)) .zero))))
private theorem valueStepEq : valueStep=termEvalStep := rfl
private theorem termValue (i e : M) : at2 termEvalPR i e=Aperture.PRA.eval valueStep (pRow termEvalStep i e) := by
  rw [termEvalPR,paramCourseExact,valueStepEq];rfl

theorem evalVar (x e:M) : at2 termEvalPR (pairN Z x) e=at2 wordGetDPR x e := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condZ,twoE,rowPA,rowParam]

theorem evalZero (e:M) : at2 termEvalPR (pairN (lit 1) Z) e=Z := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 1 (by decide)),eqIfE',rowPK,constE,ite_eq_left rfl,Equations.zero]

theorem evalSucc (a e:M) : at2 termEvalPR (pairN (lit 2) a) e=S (at2 termEvalPR a e) := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 2 (by decide))]
  simp only [eqIfE',rowPK,constE,evalLitEq,show ¬(2:Nat)=1 by decide,ite_false,ite_true,incE]
  rw [paramLookA _ _ _ _ (litNZ' 2 (by decide))]
  rfl

theorem evalAdd (a b e:M) : at2 termEvalPR (pairN (lit 3) (pairN a b)) e=at2 termEvalPR a e ⊕ₚ at2 termEvalPR b e := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 3 (by decide))]
  simp only [eqIfE',rowPK,constE,evalLitEq,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,ite_false,ite_true,addE]
  rw [paramLookL _ _ _ _ _ (litNZ' 3 (by decide)),paramLookR _ _ _ _ _ (litNZ' 3 (by decide))]
  rfl

theorem evalMul (a b e:M) : at2 termEvalPR (pairN (lit 4) (pairN a b)) e=at2 mulPR (at2 termEvalPR a e) (at2 termEvalPR b e) := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 4 (by decide))]
  simp only [eqIfE',rowPK,constE,evalLitEq,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true,twoE]
  rw [paramLookL _ _ _ _ _ (litNZ' 4 (by decide)),paramLookR _ _ _ _ _ (litNZ' 4 (by decide))]
  rfl
theorem literalPair (a b:Nat) : (lit (pair a b):M)=pairN (lit a) (lit b) := by
  let p:PR 2 := Aperture.Code.pair (.proj 0) (.proj 1)
  have h := evalStandard (M:=M) p (Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0))
  unfold p at h
  rw [pairE,Equations.proj,Equations.proj] at h
  rw [runPair] at h
  exact h.symm

def termValueM (v:Nat→M) : PALogic.Spec.PA.Term→M
  | .var x => v x
  | .zero => Z
  | .succ a => S (termValueM v a)
  | .add a b => termValueM v a ⊕ₚ termValueM v b
  | .mul a b => at2 mulPR (termValueM v a) (termValueM v b)

theorem fixedTermValue (t:PALogic.Spec.PA.Term) (e:M) :
    at2 termEvalPR (lit (termCode t)) e=termValueM (fun x=>at2 wordGetDPR (lit x) e) t := by
  induction t with
  | var x => rw [termCode,literalPair];exact evalVar _ _
  | zero => rw [termCode,literalPair];exact evalZero _
  | succ t ih=>rw [termCode,literalPair,evalSucc,ih];rfl
  | add a b ih jh=>rw [termCode,literalPair,literalPair,evalAdd,ih,jh];rfl
  | mul a b ih jh=>rw [termCode,literalPair,literalPair,evalMul,ih,jh];rfl
#print axioms fixedTermValue
#print axioms evalAdd
#print axioms evalMul
end PALogic.Spec.PA.NumericSyntax.Model

set_option warningAsError true
set_option autoImplicit false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
namespace General
abbrev Env (M:Type) := Nat→M
def Env.update (env:Env M) (x:Nat) (v:M) : Env M := fun y=>if y=x then v else env y
abbrev Term.eval (env:Env M) (t:PALogic.Spec.PA.Term) := termValueM env t

def Form.holds (env:Env M) : PALogic.Spec.PA.Form→Prop
  | .eq a b => Term.eval env a=Term.eval env b
  | .lt a b => Term.eval env a<ₚ Term.eval env b
  | .imp p q => Form.holds env p→Form.holds env q
  | .neg p => ¬Form.holds env p
  | .all x p => ∀ a,Form.holds (env.update x a) p
omit [Aperture.PRA.Model M] in
theorem eval_update_of_not_mem (env : Env M) (t : PALogic.Spec.PA.Term) (x : Nat) (v : M)
    (hx : x ∉ t.vars) : termValueM (env.update x v) t = termValueM env t := by
  induction t with
  | var i =>
    have hne : i ≠ x := by
      intro h; apply hx; subst h; simp [PALogic.Spec.PA.Term.vars]
    simp [termValueM, Env.update, hne]
  | zero => rfl
  | succ t ih =>
    simp only [PALogic.Spec.PA.Term.vars] at hx
    simp [termValueM, ih hx]
  | add t u iht ihu =>
    simp only [PALogic.Spec.PA.Term.vars, List.mem_append, not_or] at hx
    simp [termValueM, iht hx.1, ihu hx.2]
  | mul t u iht ihu =>
    simp only [PALogic.Spec.PA.Term.vars, List.mem_append, not_or] at hx
    simp [termValueM, iht hx.1, ihu hx.2]

omit [Aperture.PRA.Model M] in
theorem eval_subst (env : Env M) (t : PALogic.Spec.PA.Term) (x : Nat) (s : PALogic.Spec.PA.Term) :
    termValueM env (t.subst x s) = termValueM (env.update x (termValueM env s)) t := by
  induction t with
  | var j =>
    by_cases hj : j = x <;> simp [PALogic.Spec.PA.Term.subst, termValueM, Env.update, hj]
  | zero => rfl
  | succ t ih => simp [PALogic.Spec.PA.Term.subst, termValueM, ih]
  | add t u iht ihu => simp [PALogic.Spec.PA.Term.subst, termValueM, iht, ihu]
  | mul t u iht ihu => simp [PALogic.Spec.PA.Term.subst, termValueM, iht, ihu]

omit [Ops M] [Aperture.PRA.Model M] in
theorem env_update_idem (env : Env M) (x : Nat) (v w : M) :
    (env.update x v).update x w = env.update x w := by
  funext y
  by_cases hy : y = x <;> simp [Env.update, hy]

omit [Ops M] [Aperture.PRA.Model M] in
theorem env_update_comm (env : Env M) {x y : Nat} (hxy : x ≠ y) (v w : M) :
    (env.update x v).update y w = (env.update y w).update x v := by
  funext z
  by_cases hx : z = x
  · subst hx
    simp [Env.update, hxy]
  · by_cases hy : z = y
    · subst hy
      simp [Env.update, hxy.symm]
    · simp [Env.update, hx, hy]

omit [Aperture.PRA.Model M] in
theorem holds_update_of_not_mem (p : PALogic.Spec.PA.Form) (x : Nat) (v : M)
    (hx : x ∉ p.freeVars) : ∀ env : Env M, Form.holds (env.update x v) p ↔ Form.holds env p := by
  induction p with
  | eq t u =>
    intro env
    simp only [PALogic.Spec.PA.Form.freeVars, List.mem_append, not_or] at hx
    simp [Form.holds, eval_update_of_not_mem env t x v hx.1,
          eval_update_of_not_mem env u x v hx.2]
  | lt t u =>
    intro env
    simp only [PALogic.Spec.PA.Form.freeVars, List.mem_append, not_or] at hx
    simp [Form.holds, eval_update_of_not_mem env t x v hx.1,
          eval_update_of_not_mem env u x v hx.2]
  | imp p q ihp ihq =>
    intro env
    simp only [PALogic.Spec.PA.Form.freeVars, List.mem_append, not_or] at hx
    change (Form.holds (env.update x v) p → Form.holds (env.update x v) q) ↔ (Form.holds env p → Form.holds env q)
    rw [ihp hx.1 env, ihq hx.2 env]
  | neg p ih =>
    intro env
    simp only [PALogic.Spec.PA.Form.freeVars] at hx
    change (¬ Form.holds (env.update x v) p) ↔ (¬ Form.holds env p)
    rw [ih hx env]
  | all y p ih =>
    intro env
    change (∀ w : M, Form.holds ((env.update x v).update y w) p) ↔
           (∀ w : M, Form.holds (env.update y w) p)
    by_cases hyx : y = x
    · subst hyx
      simp only [env_update_idem]
    · have hx' : x ∉ p.freeVars := by
        intro hmem
        apply hx
        simp [PALogic.Spec.PA.Form.freeVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hyx]
      constructor
      · intro h w
        have hw := h w
        rw [env_update_comm env (Ne.symm hyx) v w] at hw
        exact (ih hx' (env.update y w)).mp hw
      · intro h w
        rw [env_update_comm env (Ne.symm hyx) v w]
        exact (ih hx' (env.update y w)).mpr (h w)

omit [Aperture.PRA.Model M] in
theorem holds_subst (p : PALogic.Spec.PA.Form) (x : Nat) (s : PALogic.Spec.PA.Term) (hs : SafeSubst x s p) :
    ∀ env : Env M, Form.holds env (p.subst x s) ↔ Form.holds (env.update x (termValueM env s)) p := by
  induction p with
  | eq t u =>
    intro env
    simp [PALogic.Spec.PA.Form.subst, Form.holds, eval_subst]
  | lt t u =>
    intro env
    simp [PALogic.Spec.PA.Form.subst, Form.holds, eval_subst]
  | imp p q ihp ihq =>
    intro env
    obtain ⟨hsp, hsq⟩ := hs
    change (Form.holds env (p.subst x s) → Form.holds env (q.subst x s)) ↔
           (Form.holds (env.update x (termValueM env s)) p → Form.holds (env.update x (termValueM env s)) q)
    rw [ihp hsp env, ihq hsq env]
  | neg p ih =>
    intro env
    change (¬ Form.holds env (p.subst x s)) ↔ (¬ Form.holds (env.update x (termValueM env s)) p)
    rw [ih hs env]
  | all y p ih =>
    intro env
    by_cases hyx : y = x
    · subst hyx
      simp only [PALogic.Spec.PA.Form.subst, ite_true]
      change (∀ w : M, Form.holds (env.update y w) p) ↔
             (∀ w : M, Form.holds ((env.update y (termValueM env s)).update y w) p)
      simp only [env_update_idem]
    · rcases hs with heq | ⟨hynot, hsp⟩
      · exact False.elim (hyx heq)
      · simp only [PALogic.Spec.PA.Form.subst, ite_eq_right hyx]
        change (∀ w : M, Form.holds (env.update y w) (p.subst x s)) ↔
               (∀ w : M, Form.holds ((env.update x (termValueM env s)).update y w) p)
        constructor
        · intro h w
          have hw := (ih hsp (env.update y w)).mp (h w)
          rw [eval_update_of_not_mem env s y w hynot,
              env_update_comm env hyx w (termValueM env s)] at hw
          exact hw
        · intro h w
          apply (ih hsp (env.update y w)).mpr
          rw [eval_update_of_not_mem env s y w hynot,
              env_update_comm env hyx w (termValueM env s)]
          exact h w


#print axioms holds_subst
end General
end PALogic.Spec.PA.NumericSyntax.Model
