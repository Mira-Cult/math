import ArithmeticCoding.RegisterCompiler
/-! A simply typed language of elementary functionals: arbitrary finite
arrows and lambda/application, but only number-valued recursion. The
oracle is indexed, not the sequential draw of a reader language.
Pointwise elementary recursors at higher result types are lambda
abbreviations for this actual ground recursion. The compiler uses
higher-order syntax-directed closures only at compile time and returns
plain finite RPR terms (no function values or proof search at runtime). -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary
open Aperture.Bridge

inductive Ty where
  | nat
  | arr (a b : Ty)
  deriving DecidableEq

inductive Var : List Ty→Ty→Type where
  | here {Γ A} : Var (A::Γ) A
  | there {Γ A B} : Var Γ A→Var (B::Γ) A

inductive Term : List Ty→Ty→Type where
  | var {Γ A} : Var Γ A→Term Γ A
  | zero {Γ} : Term Γ .nat
  | succ {Γ} : Term Γ (.arr .nat .nat)
  | ask {Γ} : Term Γ (.arr .nat .nat)
  | prim {Γ} {n : Nat} : PR n→(Fin n→Term Γ .nat)→Term Γ .nat
  | lam {Γ A B} : Term (A::Γ) B→Term Γ (.arr A B)
  | app {Γ A B} : Term Γ (.arr A B)→Term Γ A→Term Γ B
  | recN {Γ} : Term Γ .nat→Term Γ .nat→Term Γ (.arr .nat (.arr .nat .nat))→Term Γ .nat

@[reducible] def Denote : Ty→Type
  | .nat=>Nat
  | .arr a b=>Denote a→Denote b

abbrev DEnv (Γ : List Ty) := ∀ {A},Var Γ A→Denote A
def extendD {Γ A} (e : DEnv Γ) (v : Denote A) : DEnv (A::Γ) :=
  fun {_} i=>match i with | .here=>v | .there j=>e j

def Term.den {Γ A} (t : Term Γ A) (f : Nat→Nat) (e : DEnv Γ) : Denote A :=
  match t with
  | .var i=>e i
  | .zero=>(0:Nat)
  | .succ=>Nat.succ
  | .ask=>f
  | .prim p ts=>p.eval (fun i=>(ts i).den f e)
  | .lam b=>fun v=>b.den f (extendD e v)
  | .app a b=>a.den f e (b.den f e)
  | .recN n z s=>Nat.rec (motive:=fun _=>Nat) (z.den f e)
      (fun i a=>s.den f e a i) (n.den f e)

/-- At compile time, a function value accepts an arbitrary substitution
into a new numeric register context. Its base result is ordinary RPR
syntax, rather than a semantic natural-number expression. -/
@[reducible] def Sem (A : Ty) (n : Nat) : Type :=
  match A with
  | .nat=>RPR n
  | .arr a b=>∀ m : Nat,(Fin n→RPR m)→Sem a m→Sem b m

def substSem {n m : Nat} : (A : Ty)→Sem A n→(Fin n→RPR m)→Sem A m
  | .nat,t,σ=>RPR.comp t σ
  | .arr _ _,t,σ=>fun l τ u=>t l (fun i=>.comp (σ i) τ) u

abbrev CEnv (Γ : List Ty) (n : Nat) := ∀ {A},Var Γ A→Sem A n
def extendC {Γ A n} (e : CEnv Γ n) (v : Sem A n) : CEnv (A::Γ) n :=
  fun {_} i=>match i with | .here=>v | .there j=>e j

def substEnv {Γ n m} (e : CEnv Γ n) (σ : Fin n→RPR m) : CEnv Γ m :=
  fun {A} i=>substSem A (e i) σ

def idArgs (n : Nat) : Fin n→RPR n := RPR.proj

def call {a b : Ty} {n : Nat} (p : Sem (.arr a b) n) (q : Sem a n) : Sem b n :=
  p n (idArgs n) q

/-- Use registers 0 and 1 for the running value and loop index; all
other registers are the original numeric context. -/
def recStep {n : Nat} (s : Sem (.arr .nat (.arr .nat .nat)) n) : RPR (n+2) :=
  call (s (n+2) (fun i=>.proj i.succ.succ) (.proj 0)) (.proj 1)

def recCode {n : Nat} (count base : RPR n) (s : Sem (.arr .nat (.arr .nat .nat)) n) : RPR n :=
  .comp (.recN base (recStep s)) (Fin.cases count RPR.proj)

def Term.compile {Γ A n} (t : Term Γ A) (e : CEnv Γ n) : Sem A n :=
  match t with
  | .var i=>e i
  | .zero=>RPR.zero
  | .succ=>fun _ _ u=>RPR.comp .succ (fun _=>u)
  | .ask=>fun _ _ u=>RPR.comp .ask (fun _=>u)
  | .prim p ts=>RPR.comp (RPR.embed p) (fun i=>(ts i).compile e)
  | .lam b=>fun _ σ u=>b.compile (extendC (substEnv e σ) u)
  | .app a b=>call (a.compile e) (b.compile e)
  | .recN n z s=>recCode (n.compile e) (z.compile e) (s.compile e)

def emptyD : DEnv [] := fun {_} i=>nomatch i
def emptyC (n : Nat) : CEnv [] n := fun {_} i=>nomatch i

def emit (t : Term [] .nat) : RPR 0 := t.compile (emptyC 0)

end Ground.Elementary
