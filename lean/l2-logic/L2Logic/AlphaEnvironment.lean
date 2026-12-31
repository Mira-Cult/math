import L2Logic.AlphaEquivalence

/-! Environment-based locally nameless normalization. Numeric source
binder names are interpreted by a lexical environment, allowing a
canonical comparison independent of any original name allocation.
The object-level alpha proof connects it to the original calculus
whenever the canonical binder floor is fresh. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls

def renameTerm (env : Nat→Term) : Term→Term
  | .var x=>env x
  | .zero=>.zero
  | .succ a=>.succ (renameTerm env a)
  | .add a b=>.add (renameTerm env a) (renameTerm env b)
  | .mul a b=>.mul (renameTerm env a) (renameTerm env b)

def updateEnv (env : Nat→Term) (x : Nat) (t : Term) : Nat→Term :=
  fun v=>if v=x then t else env v

def alphaEnv (env : Nat→Term) : L2.Form→Nat→L2.Form
  | .eq a b,_=>.eq (renameTerm env a) (renameTerm env b)
  | .lt a b,_=>.lt (renameTerm env a) (renameTerm env b)
  | .mem a X,_=>.mem (renameTerm env a) X
  | .imp p q,n=>.imp (alphaEnv env p n) (alphaEnv env q n)
  | .neg p,n=>.neg (alphaEnv env p n)
  | .all1 X p,n=>.all1 X (alphaEnv env p n)
  | .all0 x p,n=>.all0 n (alphaEnv (updateEnv env x (.var n)) p (n+1))

theorem renameTermCongr {env env' : Nat→Term} (t : Term)
    (e : ∀ v∈t.vars,env v=env' v) : renameTerm env t=renameTerm env' t := by
  induction t with
  | var v=>exact e v (by simp [Term.vars])
  | zero=>rfl
  | succ a ih=>exact congrArg Term.succ (ih e)
  | add a b ih jh=>
    simp only [Term.vars,List.mem_append] at e
    simp [renameTerm,ih (fun v h=>e v (.inl h)),jh (fun v h=>e v (.inr h))]
  | mul a b ih jh=>
    simp only [Term.vars,List.mem_append] at e
    simp [renameTerm,ih (fun v h=>e v (.inl h)),jh (fun v h=>e v (.inr h))]

theorem renameTermId (t : Term) : renameTerm Term.var t=t := by
  induction t <;> simp_all [renameTerm]

theorem renameTermSubst (env : Nat→Term) (a : Term) (x : Nat) (t : Term) :
    renameTerm (fun v=>(env v).subst x t) a=(renameTerm env a).subst x t := by
  induction a <;> simp_all [renameTerm,Term.subst]

theorem renameTermInputSubst (env : Nat→Term) (a : Term) (x : Nat) (t : Term) :
    renameTerm env (a.subst x t)=renameTerm (updateEnv env x (renameTerm env t)) a := by
  induction a with
  | var v=>by_cases e : v=x <;> simp [renameTerm,updateEnv,Term.subst,e]
  | zero=>rfl
  | succ a ih=>simp [renameTerm,Term.subst,ih]
  | add a b ih jh=>simp [renameTerm,Term.subst,ih,jh]
  | mul a b ih jh=>simp [renameTerm,Term.subst,ih,jh]

theorem alphaEnvSubst (env : Nat→Term) (p : L2.Form) (n x : Nat) (t : Term) (xn : x<n) :
    alphaEnv (fun v=>(env v).subst x t) p n=(alphaEnv env p n).subst0 x t := by
  induction p generalizing n env with
  | eq a b=>simp [alphaEnv,L2.Form.subst0,renameTermSubst]
  | lt a b=>simp [alphaEnv,L2.Form.subst0,renameTermSubst]
  | mem a X=>simp [alphaEnv,L2.Form.subst0,renameTermSubst]
  | imp p q ih jh=>simp [alphaEnv,L2.Form.subst0,ih env n xn,jh env n xn]
  | neg p ih=>simp [alphaEnv,L2.Form.subst0,ih env n xn]
  | all1 X p ih=>simp [alphaEnv,L2.Form.subst0,ih env n xn]
  | all0 z p ih=>
    simp only [alphaEnv,L2.Form.subst0,ite_eq_right (Nat.ne_of_gt xn)]
    have e : updateEnv (fun v=>(env v).subst x t) z (.var n)=
        fun v=>(updateEnv env z (.var n) v).subst x t := by
      funext v
      by_cases h : v=z <;> simp [updateEnv,h,Term.subst,Nat.ne_of_gt xn]
    rw [e,ih (updateEnv env z (.var n)) (n+1) (Nat.lt_succ_of_lt xn)]

theorem alphaEnvIdentity (p : L2.Form) (n : Nat) (fresh : NamesBelow p n) :
    alphaEnv Term.var p n=alphaNormalize p n := by
  induction p generalizing n with
  | eq a b=>simp [alphaEnv,alphaNormalize,renameTermId]
  | lt a b=>simp [alphaEnv,alphaNormalize,renameTermId]
  | mem a X=>simp [alphaEnv,alphaNormalize,renameTermId]
  | imp p q ih jh=>simp [alphaEnv,alphaNormalize,ih n (namesBelowImpLeft fresh),jh n (namesBelowImpRight fresh)]
  | neg p ih=>simp [alphaEnv,alphaNormalize,ih n fresh]
  | all1 X p ih=>simp [alphaEnv,alphaNormalize,ih n fresh]
  | all0 z p ih=>
    have zn : z<n:=fresh z (by simp [boundNums])
    have hp := namesBelowAllBody fresh
    simp only [alphaEnv,alphaNormalize]
    have e : updateEnv Term.var z (.var n)=fun v=>(Term.var v).subst z (.var n) := by
      funext v
      rfl
    rw [e,alphaEnvSubst Term.var p (n+1) z (.var n) (Nat.lt_succ_of_lt zn),
      ih (n+1) (fun v h=>Nat.lt_succ_of_lt (hp v h))]

#print axioms alphaEnvIdentity
end L2Logic.ACA0.Context
