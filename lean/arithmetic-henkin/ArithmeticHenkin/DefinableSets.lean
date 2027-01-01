import L2Logic.ACA0Theory

/-! The arithmetic definable-set expansion, on an arbitrary number
carrier. Its set domain is not the full powerset. The syntax of definability
is independent of proof codes or the particular comparator. -/
set_option autoImplicit false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2
open PALogic.Spec.PA (Term)
universe u
structure Arithmetic (M : Type u) where
  zero : M
  succ : M→M
  add : M→M→M
  mul : M→M→M
  less : M→M→Prop

variable {M : Type u}
def upd {A : Type u} (a : Nat→A) (i : Nat) (v : A) : Nat→A :=
  fun j=>if j=i then v else a j

inductive Expr (M : Type u) (n : Nat) where
  | at : Fin n→Expr M n
  | constant : M→Expr M n
  | zero : Expr M n
  | succ : Expr M n→Expr M n
  | add : Expr M n→Expr M n→Expr M n
  | mul : Expr M n→Expr M n→Expr M n

def Expr.eval (A : Arithmetic M) {n : Nat} : Expr M n→(Fin n→M)→M
  | .at i,a=>a i
  | .constant x,_=>x
  | .zero,_=>A.zero
  | .succ t,a=>A.succ (t.eval A a)
  | .add t v,a=>A.add (t.eval A a) (v.eval A a)
  | .mul t v,a=>A.mul (t.eval A a) (v.eval A a)

def Expr.rename {n m : Nat} (f : Fin n→Fin m) : Expr M n→Expr M m
  | .at i=>.at (f i)
  | .constant x=>.constant x
  | .zero=>.zero
  | .succ t=>.succ (t.rename f)
  | .add t v=>.add (t.rename f) (v.rename f)
  | .mul t v=>.mul (t.rename f) (v.rename f)

theorem Expr.renameEval (A : Arithmetic M) {n m : Nat} (f : Fin n→Fin m) (t : Expr M n) (a : Fin m→M) :
    (t.rename f).eval A a=t.eval A (a∘f) := by
  induction t <;> simp [Expr.rename,Expr.eval, *]

def termExpr {n : Nat} (a : Nat→Expr M n) : Term→Expr M n
  | .var x=>a x
  | .zero=>.zero
  | .succ t=>.succ (termExpr a t)
  | .add t v=>.add (termExpr a t) (termExpr a v)
  | .mul t v=>.mul (termExpr a t) (termExpr a v)

def termEval (A : Arithmetic M) (a : Nat→M) : Term→M
  | .var x=>a x
  | .zero=>A.zero
  | .succ t=>A.succ (termEval A a t)
  | .add t v=>A.add (termEval A a t) (termEval A a v)
  | .mul t v=>A.mul (termEval A a t) (termEval A a v)

theorem termExprEval (A : Arithmetic M) {n : Nat} (a : Nat→Expr M n) (e : Fin n→M) (t : Term) :
    (termExpr a t).eval A e=termEval A (fun i=>(a i).eval A e) t := by
  induction t <;> simp [termExpr,termEval,Expr.eval, *]

/-- Exactly the closure operations for arithmetical formulas with two
fixed predicate constants and number parameters. Precomposition is an
explicit finite arithmetic term substitution. -/
inductive Def (A : Arithmetic M) (P Q : M→Prop) : (n : Nat)→((Fin n→M)→Prop)→Prop
  | eq {n : Nat} (t u : Expr M n) : Def A P Q n (fun a=>t.eval A a=u.eval A a)
  | less {n : Nat} (t u : Expr M n) : Def A P Q n (fun a=>A.less (t.eval A a) (u.eval A a))
  | left {n : Nat} (t : Expr M n) : Def A P Q n (fun a=>P (t.eval A a))
  | right {n : Nat} (t : Expr M n) : Def A P Q n (fun a=>Q (t.eval A a))
  | imp {n : Nat} {p q : (Fin n→M)→Prop} : Def A P Q n p→Def A P Q n q→Def A P Q n (fun a=>p a→q a)
  | neg {n : Nat} {p : (Fin n→M)→Prop} : Def A P Q n p→Def A P Q n (fun a=>¬p a)
  | all {n : Nat} {p : (Fin (n+1)→M)→Prop} : Def A P Q (n+1) p→Def A P Q n (fun a=>∀ v,p (Fin.cases v a))
  | subst {n m : Nat} {p : (Fin n→M)→Prop} (ts : Fin n→Expr M m) :
      Def A P Q n p→Def A P Q m (fun a=>p (fun i=>(ts i).eval A a))

def DSet (A : Arithmetic M) (P Q : M→Prop) :=
  {s : M→Prop // Def A P Q 1 (fun a=>s (a 0))}

def holds (A : Arithmetic M) {P Q : M→Prop} :
    Form→(Nat→M)→(Nat→DSet A P Q)→Prop
  | .eq t u,a,_=>termEval A a t=termEval A a u
  | .lt t u,a,_=>A.less (termEval A a t) (termEval A a u)
  | .mem t X,a,s=>(s X).val (termEval A a t)
  | .imp p q,a,s=>holds A p a s→holds A q a s
  | .neg p,a,s=>¬holds A p a s
  | .all0 x p,a,s=>∀ v,holds A p (upd a x v) s
  | .all1 X p,a,s=>∀ S : DSet A P Q,holds A p a (upd s X S)

theorem arithDef (A : Arithmetic M) (P Q : M→Prop) (p : Form) (h : IsArith p) {n : Nat}
    (a : Nat→Expr M n) (s : Nat→DSet A P Q) :
    Def A P Q n (fun e=>holds A p (fun i=>(a i).eval A e) s) := by
  induction p generalizing n with
  | eq t u=>simpa only [holds,←termExprEval, *] using Def.eq (P:=P) (Q:=Q) (termExpr a t) (termExpr a u)
  | lt t u=>simpa only [holds,←termExprEval, *] using Def.less (P:=P) (Q:=Q) (termExpr a t) (termExpr a u)
  | mem t X=>
    have hd:=Def.subst (fun _ : Fin 1=>termExpr a t) (s X).property
    simpa only [holds,termExprEval, *] using hd
  | imp p q ih jh=>exact Def.imp (ih h.1 a) (jh h.2 a)
  | neg p ih=>exact Def.neg (ih h a)
  | all1=>contradiction
  | all0 x p ih=>
    let b : Nat→Expr M (n+1):=upd (fun j=>(a j).rename Fin.succ) x (.at 0)
    have hb:=ih h b
    have e : (fun z=>∀ v,holds A p (fun i=>(b i).eval A (Fin.cases v z)) s)=
        (fun z=>holds A (.all0 x p) (fun i=>(a i).eval A z) s) := by
      funext z
      apply propext
      change (∀ v,_) ↔ ∀ v,holds A p (upd (fun i=>(a i).eval A z) x v) s
      apply forall_congr'
      intro v
      have he : (fun i=>(b i).eval A (Fin.cases v z))=upd (fun i=>(a i).eval A z) x v := by
        funext i
        by_cases hi:i=x
        · simp [b,upd,hi,Expr.eval]
        · simp only [b,upd,hi,ite_false,Expr.renameEval]
          rfl
      rw [he]
    rw [←e]
    exact Def.all hb

theorem comprehension (A : Arithmetic M) (P Q : M→Prop) (p : Form) (h : IsArith p)
    (a : Nat→M) (s : Nat→DSet A P Q) (x : Nat) :
    ∃ S : DSet A P Q, ∀ v,S.val v↔holds A p (upd a x v) s := by
  let b : Nat→Expr M 1:=upd (fun i=>Expr.constant (a i)) x (.at 0)
  have hd:=arithDef A P Q p h b s
  have e : (fun z=>holds A p (fun i=>(b i).eval A z) s)=
      (fun z=>holds A p (upd a x (z 0)) s) := by
    funext z
    congr 1
    funext i
    by_cases hi:i=x <;> simp [b,upd,hi,Expr.eval]
  rw [e] at hd
  exact ⟨⟨fun v=>holds A p (upd a x v) s,hd⟩,fun _=>Iff.rfl⟩

#print axioms arithDef
#print axioms comprehension
end L2Logic.ACA0.DefinableSets
