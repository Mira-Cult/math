import PARemap
/-! Replacing the extra predicate in an arbitrary proof by a formula
which may itself use that predicate. All old proof names move first;
no syntactic or semantic assumption about the arithmetic in Q is made. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Remap

def repl (k : Nat) (Q : Form) : Form → Form
  | .probe t => Q.subst 20 (term (vars k) t)
  | .eq t u => .eq (term (vars k) t) (term (vars k) u)
  | .lt t u => .lt (term (vars k) t) (term (vars k) u)
  | .neg p => .neg (repl k Q p)
  | .imp p q => .imp (repl k Q p) (repl k Q q)
  | .all x p => .all (vars k x) (repl k Q p)

variable {k : Nat} {Q : Form} (h : scope Q ≤ k)
theorem arithmetic (k : Nat) (Q : Form) (p : PA.Form) :
    repl k Q (lift p) = lift (expr (vars k) p) := by
  induction p <;> simp [repl,lift,expr, *]

include h
theorem safe {x : Nat} {t : Term} {p : Form} (g : SafeSubst x t p) :
    SafeSubst (vars k x) (term (vars k) t) (repl k Q p) := by
  induction p with
  | all y p ih =>
    rcases g with a|⟨n,b⟩
    · exact .inl (congrArg _ a)
    refine .inr ⟨?_,ih b⟩
    intro w
    obtain ⟨i,r,o⟩ := freeTerm w
    have : i = y := Nat.add_left_cancel o
    exact n (this ▸ r)
  | imp _ _ a b => exact ⟨a g.1,b g.2⟩
  | neg _ a => exact a g
  | probe _ => exact safeLow h (raised _ _)
  | _ => trivial

theorem vacuous {x : Nat} {p : Form} (n : x ∉ p.freeVars) :
    vars k x ∉ (repl k Q p).freeVars := by
  have v (t : Term) (u : x ∉ t.vars) : vars k x ∉ (term (vars k) t).vars := by
    intro w
    obtain ⟨i,r,o⟩ := freeTerm w
    have : i = x := Nat.add_left_cancel o
    exact u (this ▸ r)
  induction p with
  | eq _ _ | lt _ _ =>
    simp [Form.freeVars] at n
    simp only [repl,Form.freeVars,List.mem_append,not_or]
    exact ⟨v _ n.1,v _ n.2⟩
  | probe t => exact fun w => absent h (Nat.le_add_right _ _) (freeSub _ w (v _ n))
  | imp _ _ a b =>
    simp [Form.freeVars] at n
    simp only [repl,Form.freeVars,List.mem_append,not_or]
    exact ⟨a n.1,b n.2⟩
  | neg _ a => exact a n
  | all y _ a =>
    by_cases e : x = y
    · simp [repl,Form.freeVars,e]
    simp [Form.freeVars,e] at n
    simp [repl,Form.freeVars,a n]

theorem lifted (x : Nat) (p : Form) (t : Term) :
    repl k Q (p.subst x t) =
      (repl k Q p).subst (vars k x) (term (vars k) t) := by
  induction p with
  | eq _ _ | lt _ _ => simp [Form.subst,repl,raisedSubst]
  | probe _ =>
    simp only [Form.subst,repl,raisedSubst]
    exact (composed _ _ h (Nat.le_add_right k x)).symm
  | imp _ _ a b => simp [Form.subst,repl,a,b]
  | neg _ a => exact congrArg Form.neg a
  | all y _ a =>
    by_cases e : y=x
    · simp [Form.subst,e,repl]
    simp [Form.subst,e,repl,vars] at a ⊢
    exact a

omit h in
def reprove (h : scope Q ≤ k) : {p : Form} → Cert p → Cert (repl k Q p)
  | _, .mp l r => .mp (reprove h l) (reprove h r)
  | _, .gen x p => .gen (vars k x) (reprove h p)
  | _, .k1 a b => .k1 (repl k Q a) (repl k Q b)
  | _, .k2 a b c => .k2 (repl k Q a) (repl k Q b) (repl k Q c)
  | _, .k3 a b => .k3 (repl k Q a) (repl k Q b)
  | _, .allDist x a b => .allDist (vars k x) (repl k Q a) (repl k Q b)
  | _, .allVacuous x p n => .allVacuous _ _ (vacuous h n)
  | _, .allElim x t p s => by
    rw [repl,lifted h]
    exact .allElim _ _ _ (safe h s)
  | _, .eqRefl t => .eqRefl (term (vars k) t)
  | _, .eqSubst x t u p l r => by
    simp only [repl,lifted h]
    exact .eqSubst _ _ _ _ (safe h l) (safe h r)
  | _, .pa1 t => .pa1 (term (vars k) t)
  | _, .pa2 t u => .pa2 (term (vars k) t) (term (vars k) u)
  | _, .pa3 t => .pa3 (term (vars k) t)
  | _, .pa4 t u => .pa4 (term (vars k) t) (term (vars k) u)
  | _, .pa5 t => .pa5 (term (vars k) t)
  | _, .pa6 t u => .pa6 (term (vars k) t) (term (vars k) u)
  | _, .ltZero t => .ltZero (term (vars k) t)
  | _, .ltSucc t u => .ltSucc (term (vars k) t) (term (vars k) u)
  | _, .ind x p z s => by
    simp only [inductionAx,repl,lifted h]
    exact .ind (vars k x) (repl k Q p) (safe h z) (safe h s)

#print axioms reprove
end Remap
end PALogic.Spec.PA.Unary.Fib
