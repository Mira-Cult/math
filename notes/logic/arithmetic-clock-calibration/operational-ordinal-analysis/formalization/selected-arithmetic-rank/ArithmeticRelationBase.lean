import ArithmeticReplay
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedTactic false
namespace SelectedArithmetic
open Aperture Aperture.Tree Aperture.InfinitaryTyped
open Aperture.Pure.Oracle (Data Dialogue Has Eval Job initial)
abbrev Cont (a:STy) := Denote (K a)
abbrev Value (a:STy) := Denote (V a)
abbrev Computation (a:STy) := Denote (C a)

theorem weakenEval {Γ a b}(t:Term Γ a)(ρ:Env Γ)(v:Denote b):
 (t.weaken (b:=b)).eval (ρ.cons v)=t.eval ρ := by
 rw [Term.weaken,Term.evalRename];rfl

theorem pureEval {Γ a}(v:@Val Γ a)(ρ:Env Γ)(κ:Cont a):
 (pureT v).eval ρ κ=κ (v.eval ρ) := by
 simp only [pureT,Term.eval,Env.cons,weakenEval]

theorem bindEval {Γ a b}(m:@Comp Γ a)(k:@Comp (V a::Γ) b)(ρ:Env Γ)(κ:Cont b):
 (bindT m k).eval ρ κ=m.eval ρ (fun v=>k.eval (ρ.cons v) κ) := by
 simp only [bindT,Term.eval,weakenEval,Env.cons]
 apply congrArg (m.eval ρ)
 funext v
 rw [Term.evalRename]
 apply congrArg (fun E : Env (V a::Γ) => k.eval E κ)
 funext a x
 cases x <;> rfl

theorem choiceEval {Γ a}(f:Nat→@Comp Γ a)(ρ:Env Γ)(κ:Cont a):
 (choiceT f).eval ρ κ=.node (fun n=>(f n).eval ρ κ) := by
 simp only [choiceT,Term.eval,weakenEval,Env.cons]

theorem delayEval {Γ a}(n:Nat)(t:@Comp Γ a)(ρ:Env Γ)(κ:Cont a):
 (delayT n t).eval ρ κ=waitTree n (t.eval ρ κ) := by
 simp only [delayT,Term.eval,waitEval,weakenEval,Env.cons]

def iterSem {a:STy}(z:Value a)(h:Value (.arr .ground (.arr a a))):Nat→Computation a
 | 0 => fun κ=>κ z
 | n+1=>fun κ=>iterSem z h n (fun v=>h (.leaf) (fun f=>f v κ))

theorem iterEval {Γ a}(z:@Val Γ a)(h:@Val Γ (.arr .ground (.arr a a)))
 (n:Nat)(ρ:Env Γ)(κ:Cont a):
 (iterT z h n).eval ρ κ=iterSem (z.eval ρ) (h.eval ρ) n κ:=by
 induction n generalizing κ with
 | zero=>exact pureEval z ρ κ
 | succ n ih=>
   rw [iterT,bindEval,iterSem,ih]
   apply congrArg (iterSem (z.eval ρ) (h.eval ρ) n)
   funext v
   rw [bindEval]
   change h.weaken.eval (ρ.cons v) .leaf (fun f=>f v κ)=h.eval ρ .leaf (fun f=>f v κ)
   rw [weakenEval]

def Rel (e:Nat→Nat→Nat): (a:STy)→Data→Value a→Prop
 | .ground,d,_=>∃ n,d=.num n
 | .arr a b,f,F=>∀ d v,Rel e a d v→∀ t,Eval (.invoke f d) t→
     ∀ (k:Data→List Nat→Tree)(κ:Cont b),
       (∀ x,Has x t→∀ v,Rel e b x v→∀ q,k x q≼κ v)→∀ p,replay e t p k≼F v κ
 | _,_,_=>False

def GoodEnv (e:Nat→Nat→Nat)(Γ:List STy)(ρ:Aperture.Pure.Oracle.Env)(η:Env (VCtx Γ)):Prop :=
 ∀ {i a}(h:Γ[i]?=some a),Rel e a (ρ i) (η (lookup h))

theorem envExtend {e Γ ρ η a d v} (h:GoodEnv e Γ ρ η)(hv:Rel e a d v):
 GoodEnv e (a::Γ) (Aperture.Pure.extend d ρ) (η.cons v):=by
 intro i b j
 cases i with
 | zero=>
   have e':a=b:=Option.some.inj j
   subst b
   exact hv
 | succ i=>
   exact h (by simpa using j)


end SelectedArithmetic
