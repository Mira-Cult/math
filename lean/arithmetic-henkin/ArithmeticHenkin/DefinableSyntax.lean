import ArithmeticHenkin.DefinableSoundness

/-! Finite syntax for Def. The substitution constructor of Def is a
derived operation, eliminated by structural term/formula substitution. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2
universe u
variable {M : Type u}
def Expr.subst {n m : Nat} (f : Fin n→Expr M m) : Expr M n→Expr M m
  | .at i=>f i
  | .constant x=>.constant x
  | .zero=>.zero
  | .succ t=>.succ (t.subst f)
  | .add t s=>.add (t.subst f) (s.subst f)
  | .mul t s=>.mul (t.subst f) (s.subst f)

theorem Expr.substEval (A : Arithmetic M) {n m : Nat} (f : Fin n→Expr M m) (t : Expr M n) (a : Fin m→M) :
    (t.subst f).eval A a=t.eval A (fun i=>(f i).eval A a) := by
  induction t <;> simp [Expr.subst,Expr.eval, *]

inductive Syntax (M : Type u) : Nat→Type u
  | eq {n : Nat} : Expr M n→Expr M n→Syntax M n
  | less {n : Nat} : Expr M n→Expr M n→Syntax M n
  | left {n : Nat} : Expr M n→Syntax M n
  | right {n : Nat} : Expr M n→Syntax M n
  | imp {n : Nat} : Syntax M n→Syntax M n→Syntax M n
  | neg {n : Nat} : Syntax M n→Syntax M n
  | all {n : Nat} : Syntax M (n+1)→Syntax M n

def Syntax.truth (A : Arithmetic M) (P Q : M→Prop) : {n : Nat}→Syntax M n→(Fin n→M)→Prop
  | _,.eq t s,e=>t.eval A e=s.eval A e
  | _,.less t s,e=>A.less (t.eval A e) (s.eval A e)
  | _,.left t,e=>P (t.eval A e)
  | _,.right t,e=>Q (t.eval A e)
  | _,.imp p q,e=>truth A P Q p e→truth A P Q q e
  | _,.neg p,e=>¬truth A P Q p e
  | _,.all p,e=>∀ v,truth A P Q p (Fin.cases v e)

def liftExpr {n m : Nat} (f : Fin n→Expr M m) : Fin (n+1)→Expr M (m+1):=
  Fin.cases (.at 0) (fun i=>(f i).rename Fin.succ)

def Syntax.subst : {n m : Nat}→(Fin n→Expr M m)→Syntax M n→Syntax M m
  | _,_,f,.eq t s=>.eq (t.subst f) (s.subst f)
  | _,_,f,.less t s=>.less (t.subst f) (s.subst f)
  | _,_,f,.left t=>.left (t.subst f)
  | _,_,f,.right t=>.right (t.subst f)
  | _,_,f,.imp p q=>.imp (subst f p) (subst f q)
  | _,_,f,.neg p=>.neg (subst f p)
  | _,_,f,.all p=>.all (subst (liftExpr f) p)

theorem Syntax.substTruth (A : Arithmetic M) (P Q : M→Prop) {n m : Nat} (f : Fin n→Expr M m) (p : Syntax M n) (e : Fin m→M) :
    (p.subst f).truth A P Q e↔p.truth A P Q (fun i=>(f i).eval A e) := by
  induction p generalizing m with
  | eq | less | left | right=>simp only [Syntax.subst,Syntax.truth,Expr.substEval]
  | imp p q ih jh=>simp only [Syntax.subst,Syntax.truth,ih,jh]
  | neg p ih=>simp only [Syntax.subst,Syntax.truth,ih]
  | all p ih=>
    simp only [Syntax.subst,Syntax.truth,ih]
    apply forall_congr'
    intro v
    have h:(fun i=>(liftExpr f i).eval A (Fin.cases v e))=Fin.cases v (fun i=>(f i).eval A e) := by
      funext i
      cases i using Fin.cases with
      | zero=>rfl
      | succ i=>exact Expr.renameEval A Fin.succ (f i) (Fin.cases v e)
    rw [h]

theorem Def.syntax {A : Arithmetic M} {P Q : M→Prop} {n : Nat} {p : (Fin n→M)→Prop}
    (h : Def A P Q n p) : ∃ s : Syntax M n,∀ e,s.truth A P Q e↔p e := by
  induction h with
  | eq t s=>exact ⟨.eq t s,fun _=>Iff.rfl⟩
  | less t s=>exact ⟨.less t s,fun _=>Iff.rfl⟩
  | left t=>exact ⟨.left t,fun _=>Iff.rfl⟩
  | right t=>exact ⟨.right t,fun _=>Iff.rfl⟩
  | imp hp hq ih jh=>
    obtain ⟨p,hp⟩:=ih
    obtain ⟨q,hq⟩:=jh
    exact ⟨.imp p q,fun e=>by simp only [Syntax.truth,hp,hq]⟩
  | neg hp ih=>
    obtain ⟨p,hp⟩:=ih
    exact ⟨.neg p,fun e=>by simp only [Syntax.truth,hp]⟩
  | all hp ih=>
    obtain ⟨p,hp⟩:=ih
    exact ⟨.all p,fun e=>by simp only [Syntax.truth,hp]⟩
  | subst ts hp ih=>
    obtain ⟨p,hp⟩:=ih
    exact ⟨p.subst ts,fun e=>(p.substTruth A P Q ts e).trans (hp _)⟩

#print axioms Def.syntax
end L2Logic.ACA0.DefinableSets
