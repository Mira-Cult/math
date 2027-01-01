import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalTuples
import ArithmeticCoding.PrimitiveOps
import L2Logic.Syntax
/-! The literal Dialectica matrix grammar for the negative presentation.
Individual witness and counterexample components are finite arrow types;
the final matrix is an elementary numerical test. The matrix compiler is
syntax-directed and independent of proofs or theorem enumeration. This
module alone does not supply witnesses to proof obligations. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open Aperture.Bridge Aperture.Code
open L2Logic.L2
abbrev NumTerm := PALogic.Spec.PA.Term
abbrev FTy := Ty.arr .nat .nat

structure Shape where
  witness : List Ty
  counter : List Ty

def implShape (a b : Shape) : Shape :=
  ⟨b.witness.map (arrows a.witness) ++ a.counter.map (arrows (a.witness++b.counter)),
    a.witness++b.counter⟩
def negShape (a : Shape) : Shape :=
  ⟨a.counter.map (arrows a.witness),a.witness⟩
def forallShape (A : Ty) (a : Shape) : Shape :=
  ⟨a.witness.map (arrows [A]),A::a.counter⟩

def shape : Form→Shape
  | .eq .. | .lt .. | .mem .. =>⟨[],[]⟩
  | .imp p q=>implShape (shape p) (shape q)
  | .neg p=>negShape (shape p)
  | .all0 _ p=>forallShape .nat (shape p)
  | .all1 _ p=>forallShape FTy (shape p)

structure Env (Γ : List Ty) where
  num : Nat→Term Γ .nat
  set : Nat→Term Γ FTy

def Env.withNum {Γ : List Ty} (e : Env Γ) (x : Nat) (t : Term Γ .nat) : Env Γ :=
  ⟨fun y=>if x=y then t else e.num y,e.set⟩
def Env.withSet {Γ : List Ty} (e : Env Γ) (X : Nat) (t : Term Γ FTy) : Env Γ :=
  ⟨e.num,fun Y=>if X=Y then t else e.set Y⟩

def bin {Γ : List Ty} (f : PR 2) (a b : Term Γ .nat) : Term Γ .nat :=
  .prim f (Fin.cases a (fun _=>b))
def unary {Γ : List Ty} (f : PR 1) (a : Term Γ .nat) : Term Γ .nat :=
  .prim f (fun _=>a)
def times : PR 2 := .recN .zero (add (.proj 0) (.proj 2))

def term {Γ : List Ty} (e : Env Γ) : NumTerm→Term Γ .nat
  | .zero=>.zero
  | .var x=>e.num x
  | .succ a=>.app .succ (term e a)
  | .add a b=>bin plus (term e a) (term e b)
  | .mul a b=>bin times (term e a) (term e b)

def eqTest : PR 2 := eqIf (.proj 0) (.proj 1) .zero (inc .zero)
def ltTest : PR 2 := ltIf (.proj 0) (.proj 1) .zero (inc .zero)
def impTest : PR 2 := chooseZero (.proj 0) (.proj 1) .zero
def negTest : PR 1 := chooseZero (.proj 0) (inc .zero) .zero

/-- Zero means the quantifier-free matrix is true. All variables of
positive type occur via elementary applications; no hidden recursion
over a functional value is introduced. -/
def matrix {Γ : List Ty} (e : Env Γ) :
    (p : Form)→Pack Γ (shape p).witness→Pack Γ (shape p).counter→Term Γ .nat
  | .eq t u,_,_=>bin eqTest (term e t) (term e u)
  | .lt t u,_,_=>bin ltTest (term e t) (term e u)
  | .mem t X,_,_=>.app (e.set X) (term e t)
  | .imp p q,w,c=>
    let a:=shape p
    let b:=shape q
    let fg:=Pack.split (b.witness.map (arrows a.witness)) w
    let xY:=Pack.split a.witness c
    let y:=Pack.call a.witness b.witness fg.1 xY.1
    let X:=Pack.call (a.witness++b.counter) a.counter fg.2 c
    bin impTest (matrix e p xY.1 X) (matrix e q y xY.2)
  | .neg p,w,c=>
    let a:=shape p
    let X:=Pack.call a.witness a.counter w c
    unary negTest (matrix e p c X)
  | .all0 x p,w,.cons t rest=>
    matrix (e.withNum x t) p (Pack.call [.nat] (shape p).witness w (Pack.one t)) rest
  | .all1 X p,w,.cons t rest=>
    matrix (e.withSet X t) p (Pack.call [FTy] (shape p).witness w (Pack.one t)) rest

#print axioms shape
#print axioms matrix
end Ground.Elementary.Functional
