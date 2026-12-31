import GradedClocks.ArrowFloor.Terms
import GradedClocks.ArrowFloor.Rank

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open Aperture.Tree

abbrev Ren (Γ Δ : List STy) := ∀ {A : STy},Var Γ A→Var Δ A

def liftRen {Γ Δ : List STy} {B : STy} (r : Ren Γ Δ) : Ren (B::Γ) (B::Δ)
  | _,.zero=>.zero
  | _,.succ v=>.succ (r v)

def Tm.rename {Γ Δ : List STy} {A : STy} (t : Tm Γ A) (r : Ren Γ Δ) : Tm Δ A :=
  match t with
  | .var v=>.var (r v)
  | .lam b=>.lam (rename b (liftRen r))
  | .app f x=>.app (rename f r) (rename x r)
  | .endView=>.endView
  | .queryView A=>.queryView A

def Tm.weaken {Γ : List STy} {A B : STy} (t : Tm Γ A) : Tm (B::Γ) A :=
  t.rename (fun v=>.succ v)

theorem evalRename {Γ Δ : List STy} {A : STy} (t : Tm Γ A) (r : Ren Γ Δ)
    (e : Env Γ) (f : Env Δ) (h : ∀ {B : STy} (v : Var Γ B),Env.get (r v) f=Env.get v e) :
    (t.rename r).eval f=t.eval e := by
  induction t generalizing Δ with
  | var v=>exact h v
  | lam b ih=>
    funext a
    exact ih (liftRen r) (a,e) (a,f) (fun v=>by cases v with | zero=>rfl | succ v=>exact h v)
  | app u v ihu ihv=>simp [Tm.rename,Tm.eval,ihu r e f h,ihv r e f h]
  | endView=>rfl
  | queryView=>rfl

@[simp] theorem evalWeaken {Γ : List STy} {A B : STy}
    (t : Tm Γ A) (e : Env Γ) (b : Denote B) :
    (t.weaken (B:=B)).eval (b,e)=t.eval e :=
  evalRename t (fun v=>.succ v) e (b,e) (fun _=>rfl)

def pointwise : (A : STy)→(Nat→Denote A)→Denote A
  | .o,f=>.node f
  | .arr _A B,f=>fun a=>pointwise B (fun n=>f n a)

/-- Delay the query under every arrow, including the ground dummy
argument. The numeral is supplied at the fixed requested type R. -/
def askPointwise {Γ : List STy} (A R : STy) (k : Tm Γ (.arr (Num R) A)) : Tm Γ A :=
  match A with
  | .o=>.app (.queryView R) k
  | .arr _U V=>
    .lam (askPointwise V R (.lam (.app (.app k.weaken.weaken (.var .zero)) (.var (.succ .zero)))))

theorem askPointwiseEval {Γ : List STy} (A R : STy) (k : Tm Γ (.arr (Num R) A)) (e : Env Γ) :
    (askPointwise A R k).eval e=pointwise A (fun n=>k.eval e (numeralSem R n)) := by
  induction A generalizing Γ with
  | o=>rfl
  | arr U V ihU ihV=>
    funext a
    let b : Tm (U::Γ) (.arr (Num R) V) := .lam (.app (.app k.weaken.weaken (.var .zero)) (.var (.succ .zero)))
    let e' : Env (U::Γ):=(a,e)
    have eq := ihV b e'
    refine eq.trans ?_
    congr 1
    funext n
    have h1 := evalWeaken (k.weaken (B:=U)) e' (numeralSem R n)
    have h2 := evalWeaken k e a
    exact congrFun (congrFun (h1.trans h2) (numeralSem R n)) a

def fanTerm {Γ : List STy} (A : STy) (f : Tm Γ (.arr A A)) (x : Tm Γ A) : Tm Γ A :=
  askPointwise A A (.lam (.app (.app (.var .zero) f.weaken) x.weaken))

theorem fanEval {Γ : List STy} (A : STy) (f : Tm Γ (.arr A A)) (x : Tm Γ A) (e : Env Γ) :
    (fanTerm A f x).eval e=pointwise A (fun n=>iterate (f.eval e) n (x.eval e)) := by
  rw [fanTerm,askPointwiseEval]
  simp [Tm.eval,numeralSem,Env.get]

@[reducible] def AType : Nat→STy
  | 0=>.arr .o .o
  | n+1=>.arr (AType n) (AType n)

def zeroTerm (Γ : List STy) : Tm Γ (AType 0) := .lam .endView

def tickTerm (Γ : List STy) : Tm Γ (AType 1) :=
  .lam (askPointwise (AType 0) (AType 0) (.lam (.var (.succ .zero))))

def ladderTerm (Γ : List STy) (i : Nat) : Tm Γ (AType (i+2)) :=
  .lam (.lam (fanTerm (AType i) (.var (.succ .zero)) (.var .zero)))

def ladderSem (i : Nat) : Denote (AType (i+2)) :=
  fun f x=>pointwise (AType i) (fun n=>iterate f n x)

def tickSem : Denote (AType 1) :=
  fun x=>pointwise (AType 0) (fun _=>x)

theorem ladderEval (Γ : List STy) (i : Nat) (e : Env Γ) :
    (ladderTerm Γ i).eval e=ladderSem i := by
  funext f x
  let e' : Env (AType i::AType (i+1)::Γ):=(x,f,e)
  exact fanEval (Γ:=AType i::AType (i+1)::Γ) (AType i) (.var (.succ .zero)) (.var .zero) e'

theorem tickEval (Γ : List STy) (e : Env Γ) : (tickTerm Γ).eval e=tickSem := by
  funext x
  let e' : Env (AType 0::Γ):=(x,e)
  exact askPointwiseEval (Γ:=AType 0::Γ) (AType 0) (AType 0) (.lam (.var (.succ .zero))) e'

def applyLadder {Γ : List STy} : (m : Nat)→Tm Γ (AType (m+2))→Tm Γ (AType 1)
  | 0,f=>.app f (tickTerm Γ)
  | m+1,f=>applyLadder m (.app f (ladderTerm Γ m))

def applyLadderSem : (m : Nat)→Denote (AType (m+2))→Denote (AType 1)
  | 0,f=>f tickSem
  | m+1,f=>applyLadderSem m (f (ladderSem m))

theorem applyEval {Γ : List STy} (m : Nat) (f : Tm Γ (AType (m+2))) (e : Env Γ) :
    (applyLadder m f).eval e=applyLadderSem m (f.eval e) := by
  induction m with
  | zero=>simp only [applyLadder,applyLadderSem,Tm.eval,tickEval]
  | succ m ih=>simp only [applyLadder,applyLadderSem,ih,Tm.eval,ladderEval]

def script (m : Nat) : Tm [] .o :=
  .app (.app (applyLadder m (ladderTerm [] m)) (zeroTerm [])) .endView

theorem scriptEval (m : Nat) :
    (script m).eval ()=applyLadderSem m (ladderSem m) (fun _=>.leaf) .leaf := by
  let e : Env []:=()
  have eq := (applyEval m (ladderTerm [] m) e).trans (congrArg (applyLadderSem m) (ladderEval [] m e))
  exact congrFun (congrFun eq (fun _=>.leaf)) .leaf

/-- The semantic query rank of any closed ground script is attained
below its actual finite-width arrow-only physical launch. -/
theorem scriptLower (t : Tm [] .o) (d : Nat) (h : t.budget≤d) (full : Bool) :
    t.eval () ≼ cap d full := by
  let acc := accessible (stopsFrom (clockStops 0 d))
  have pool : Pool d (Γ:=[]) () [wrap d .dot] := rfl
  obtain ⟨y,hy,ry⟩:=buildReal d t h t.height (Nat.le_refl _) pool .dot
  have path : Moves d Graded.start (.run y [.observe]) := .step t.height (hy [.observe])
  exact Tree.trans (groundRank d _ ry (path.targetAcc acc) full) (path.rankBound acc full)

#print axioms askPointwiseEval
#print axioms fanEval
#print axioms scriptEval
#print axioms scriptLower
end Aperture.Graded.ArrowFloor
