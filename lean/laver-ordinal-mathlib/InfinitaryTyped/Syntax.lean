import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import TreeOrdinalInterpretation

/-! Intrinsic infinitary simply typed lambda terms with product views and
countable branching only at ground type. This is a proof-predicate-free
term algebra used to bound all legal physical clock histories. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
namespace Aperture.InfinitaryTyped
open Ordinal Aperture.Tree NativeQuery.TreeOrdinalInterpretation
open scoped Ordinal

inductive Ty where
 | o
 | arr (a b:Ty)
 | prod (a b:Ty)
 deriving DecidableEq

def Ty.level : Ty→Nat
 | .o=>0
 | .arr a b | .prod a b=>max a.level b.level+1

@[reducible] def Denote : Ty→Type
 | .o=>Tree Nat
 | .arr a b=>Denote a→Denote b
 | .prod a b=>Denote a×Denote b

inductive Var : List Ty→Ty→Type where
 | zero {Γ a}:Var (a::Γ) a
 | succ {Γ a b}:Var Γ a→Var (b::Γ) a

inductive Term : List Ty→Ty→Type where
 | var {Γ a}:Var Γ a→Term Γ a
 | lam {Γ a b}:Term (a::Γ) b→Term Γ (.arr a b)
 | app {Γ a b}:Term Γ (.arr a b)→Term Γ a→Term Γ b
 | pair {Γ a b}:Term Γ a→Term Γ b→Term Γ (.prod a b)
 | fst {Γ a b}:Term Γ (.prod a b)→Term Γ a
 | snd {Γ a b}:Term Γ (.prod a b)→Term Γ b
 | leaf {Γ}:Term Γ .o
 | node {Γ}:(Nat→Term Γ .o)→Term Γ .o

@[reducible] def Env (Γ:List Ty):Type:=∀ {a},Var Γ a→Denote a
def Env.cons {Γ a}(e:Env Γ)(v:Denote a):Env (a::Γ)
 | _,.zero=>v
 | _,.succ x=>e x

def Term.eval {Γ a}:Term Γ a→Env Γ→Denote a
 | .var v,e=>e v
 | .lam b,e=>fun v=>b.eval (e.cons v)
 | .app f x,e=>(f.eval e) (x.eval e)
 | .pair x y,e=>(x.eval e,y.eval e)
 | .fst p,e=>(p.eval e).1
 | .snd p,e=>(p.eval e).2
 | .leaf,_=>.leaf
 | .node f,e=>.node fun n=>(f n).eval e

abbrev Ren (Γ Δ:List Ty):Type:=∀ {a},Var Γ a→Var Δ a

def Ren.lift {Γ Δ a}(r:Ren Γ Δ):Ren (a::Γ) (a::Δ)
 | _,.zero=>.zero
 | _,.succ x=>.succ (r x)

def Term.rename {Γ Δ a}(r:Ren Γ Δ):Term Γ a→Term Δ a
 | .var v=>.var (r v)
 | .lam b=>.lam (b.rename r.lift)
 | .app f x=>.app (f.rename r) (x.rename r)
 | .pair x y=>.pair (x.rename r) (y.rename r)
 | .fst p=>.fst (p.rename r)
 | .snd p=>.snd (p.rename r)
 | .leaf=>.leaf
 | .node f=>.node fun n=>(f n).rename r

def Term.weaken {Γ a b}(t:Term Γ a):Term (b::Γ) a:=t.rename (fun x=>.succ x)

theorem Term.evalRename {Γ Δ a}(t:Term Γ a)(r:Ren Γ Δ)(e:Env Δ):
    (t.rename r).eval e=t.eval (fun x=>e (r x)):=by
  induction t generalizing Δ with
  | var=>rfl
  | lam b ih=>
    funext v
    change (b.rename r.lift).eval (e.cons v)=b.eval (Env.cons (fun x=>e (r x)) v)
    rw [ih]
    congr 1
    funext _ x
    cases x <;> rfl
  | app f x ih jh=>simp only [rename,eval,ih,jh]
  | pair x y ih jh=>simp only [rename,eval,ih,jh]
  | fst p ih=>simp only [rename,eval,ih]
  | snd p ih=>simp only [rename,eval,ih]
  | leaf=>rfl
  | node f ih=>simp only [rename,eval,ih]

abbrev Sub (Γ Δ:List Ty):Type:=∀ {a},Var Γ a→Term Δ a

def Sub.lift {Γ Δ a}(r:Sub Γ Δ):Sub (a::Γ) (a::Δ)
 | _,.zero=>.var .zero
 | _,.succ x=>(r x).weaken

def Term.subst {Γ Δ a}(r:Sub Γ Δ):Term Γ a→Term Δ a
 | .var v=>r v
 | .lam b=>.lam (b.subst r.lift)
 | .app f x=>.app (f.subst r) (x.subst r)
 | .pair x y=>.pair (x.subst r) (y.subst r)
 | .fst p=>.fst (p.subst r)
 | .snd p=>.snd (p.subst r)
 | .leaf=>.leaf
 | .node f=>.node fun n=>(f n).subst r

theorem Term.evalSubst {Γ Δ a}(t:Term Γ a)(r:Sub Γ Δ)(e:Env Δ):
    (t.subst r).eval e=t.eval (fun x=>(r x).eval e):=by
  induction t generalizing Δ with
  | var=>rfl
  | lam b ih=>
    funext v
    change (b.subst r.lift).eval (e.cons v)=b.eval (Env.cons (fun x=>(r x).eval e) v)
    rw [ih]
    congr 1
    funext _ x
    cases x with
    | zero=>rfl
    | succ x=>exact (r x).evalRename (fun v=>.succ v) (e.cons v)
  | app f x ih jh=>simp only [subst,eval,ih,jh]
  | pair x y ih jh=>simp only [subst,eval,ih,jh]
  | fst p ih=>simp only [subst,eval,ih]
  | snd p ih=>simp only [subst,eval,ih]
  | leaf=>rfl
  | node f ih=>simp only [subst,eval,ih]

def Sub.head {Γ a}(u:Term Γ a):Sub (a::Γ) Γ
 | _,.zero=>u
 | _,.succ v=>.var v

def Term.beta {Γ a b}(t:Term (a::Γ) b)(u:Term Γ a):Term Γ b:=t.subst (Sub.head u)

theorem Term.evalBeta {Γ a b}(t:Term (a::Γ) b)(u:Term Γ a)(e:Env Γ):
    (t.beta u).eval e=(Term.app (.lam t) u).eval e:=by
  rw [beta,evalSubst]
  change t.eval (fun x=>(Sub.head u x).eval e)=t.eval (e.cons (u.eval e))
  congr 1
  funext _ x
  cases x <;> rfl

noncomputable def Term.rank {Γ a}:Term Γ a→Ordinal.{0}
 | .var _ | .leaf=>0
 | .lam b=>b.rank+1
 | .app f x | .pair f x=>max f.rank x.rank+1
 | .fst p | .snd p=>p.rank+1
 | .node f=>⨆ n,(f n).rank+1

theorem Term.rankRename {Γ Δ a}(t:Term Γ a)(r:Ren Γ Δ):
    (t.rename r).rank=t.rank:=by
  induction t generalizing Δ with
  | var=>rfl
  | lam b ih=>simp only [rename,rank,ih]
  | app f x ih jh=>simp only [rename,rank,ih,jh]
  | pair f x ih jh=>simp only [rename,rank,ih,jh]
  | fst p ih=>simp only [rename,rank,ih]
  | snd p ih=>simp only [rename,rank,ih]
  | leaf=>rfl
  | node f ih=>simp only [rename,rank,ih]

#print axioms Term.evalBeta
#print axioms Term.rankRename
end Aperture.InfinitaryTyped
