import GradedClocks.ArrowFloor.Semantics

/-! Simply typed suspended scripts built with only the physical
selection, binding, and feeding instructions. The two typed views of
the captured outside atom are explicit constructors. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open Aperture.Tree

inductive Var : List STy→STy→Type where
  | zero {Γ : List STy} {A : STy} : Var (A::Γ) A
  | succ {Γ : List STy} {A B : STy} : Var Γ A→Var (B::Γ) A

def Var.index {Γ : List STy} {A : STy} : Var Γ A→Nat
  | .zero=>0
  | .succ v=>v.index+1

@[reducible] def Env : List STy→Type
  | []=>Unit
  | A::Γ=>Denote A × Env Γ

def Env.get {Γ : List STy} {A : STy} : Var Γ A→Env Γ→Denote A
  | .zero,e=>e.1
  | .succ v,e=>get v e.2

inductive Tm : List STy→STy→Type where
  | var {Γ : List STy} {A : STy} : Var Γ A→Tm Γ A
  | lam {Γ : List STy} {A B : STy} : Tm (A::Γ) B→Tm Γ (.arr A B)
  | app {Γ : List STy} {A B : STy} : Tm Γ (.arr A B)→Tm Γ A→Tm Γ B
  | endView {Γ : List STy} : Tm Γ .o
  | queryView {Γ : List STy} (A : STy) : Tm Γ (Q A)

def Tm.eval {Γ : List STy} {A : STy} (t : Tm Γ A) : Env Γ→Denote A :=
  match t with
  | .var v=>Env.get v
  | .lam b=>fun e a=>eval b (a,e)
  | .app f x=>fun e=>eval f e (eval x e)
  | .endView=>fun _=>.leaf
  | .queryView A=>fun _=>querySem A

def Tm.height {Γ : List STy} {A : STy} (t : Tm Γ A) : Nat :=
  match t with
  | .var _ | .endView | .queryView _=>0
  | .lam b=>b.height+1
  | .app f x=>max f.height x.height+1

def Tm.budget {Γ : List STy} {A : STy} (t : Tm Γ A) : Nat :=
  match t with
  | .var _=>depth A
  | .endView=>0
  | .queryView A=>depth (Q A)
  | .lam b=>max (depth A) b.budget
  | .app f x=>max (depth A) (max f.budget x.budget)

theorem Tm.typeBudget {Γ : List STy} {A : STy} (t : Tm Γ A) : depth A≤t.budget := by
  cases t <;> simp [Tm.budget,depth] <;> omega

/-- Captured typed arguments followed by the one outside atom. -/
def Pool (d : Nat) : {Γ : List STy}→Env Γ→List V→Prop
  | [],_,l=>l=[wrap d .dot]
  | A::Γ,e,l=>∃ x xs,l=x::xs ∧ Real d A x e.1 ∧ Pool d (Γ:=Γ) e.2 xs

theorem poolLength {d : Nat} {Γ : List STy} {e : Env Γ} {l : List V} (h : Pool d e l) :
    l.length=Γ.length+1 := by
  induction Γ generalizing l with
  | nil=>subst l; rfl
  | cons A Γ ih=>
    obtain ⟨x,xs,rfl,_,h⟩:=h
    simp [ih h]

theorem poolLookup {d : Nat} {Γ : List STy} {A : STy} (v : Var Γ A)
    {e : Env Γ} {l : List V} (h : Pool d e l) :
    ∃ x,l[v.index]?=some x ∧ Real d A x (Env.get v e) := by
  induction v generalizing l with
  | zero=>
    obtain ⟨x,xs,rfl,hx,_⟩:=h
    exact ⟨x,rfl,hx⟩
  | succ v ih=>
    obtain ⟨x,xs,rfl,_,h⟩:=h
    obtain ⟨y,hy,ry⟩:=ih h
    exact ⟨y,hy,ry⟩

theorem poolOutside {d : Nat} {Γ : List STy} {e : Env Γ} {l : List V} (h : Pool d e l) :
    l[Γ.length]?=some (wrap d .dot) := by
  induction Γ generalizing l with
  | nil=>subst l; rfl
  | cons A Γ ih=>
    obtain ⟨x,xs,rfl,_,h⟩:=h
    exact ih h

theorem pickDelivers (d p : Nat) {l : List V} {i : Nat} {v : V} (h : l[i]?=some v) (x : V) :
    Delivers d (.build p l) x v := by
  have hi : i<l.length:=List.getElem?_eq_some_iff.mp h |>.choose
  let a := if p=0 then i else 5*i
  apply Delivers.one a
  intro k
  cases p with
  | zero=>simp [a,step,arrowClock,clock,pick,Nat.mod_eq_of_lt hi,h]
  | succ p=>
    simp [a,step,arrowClock,clock,pick,Nat.mul_mod_right,Nat.mod_eq_of_lt hi,h]

/-- Every simply typed script is physically realizable at any
sufficient guard depth, using just its actual lexical build digits.
The numeric launch allowance is fixed before it runs. -/
theorem buildReal (d : Nat) {Γ : List STy} {A : STy} (t : Tm Γ A)
    (budget : t.budget≤d) (n : Nat) (allow : t.height≤n)
    {e : Env Γ} {l : List V} (pool : Pool d e l) (x : V) :
    ∃ y,Delivers d (.build n l) x y ∧ Real d A y (t.eval e) := by
  induction t generalizing n x l with
  | var v=>
    obtain ⟨y,hy,ry⟩:=poolLookup v pool
    exact ⟨y,pickDelivers d n hy x,ry⟩
  | endView=>
    refine ⟨wrap d .dot,pickDelivers d n (poolOutside pool) x,?_⟩
    exact wrapReal (dotEndReal d) (Nat.zero_le _)
  | queryView A=>
    refine ⟨wrap d .dot,pickDelivers d n (poolOutside pool) x,?_⟩
    exact wrapReal (dotQueryReal d A budget) budget
  | @lam Γ A B body ih=>
    cases n with
    | zero=>simp [Tm.height] at allow
    | succ n=>
      have b : body.budget≤d:=Nat.le_trans (Nat.le_max_right _ _) budget
      have hn : body.height≤n:=by simpa [Tm.height] using allow
      refine ⟨wrap d (.clos n l),Delivers.one 1 (fun _=>rfl),?_⟩
      apply wrapReal _ (Nat.le_trans (Nat.le_max_left _ _) budget)
      intro v a hv
      let e' : Env (A::Γ):=(a,e)
      have p' : Pool d e' (v::l):=⟨v,l,rfl,hv,pool⟩
      obtain ⟨y,hy,ry⟩:=ih b n hn p' v
      exact ⟨y,fun k=>.step 0 (hy k),ry⟩
  | @app Γ A B f u ihf ihu=>
    cases n with
    | zero=>simp [Tm.height] at allow
    | succ n=>
      have fb : f.budget≤d:=Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) budget
      have ub : u.budget≤d:=Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) budget
      have fn : f.height≤n:=by simp [Tm.height] at allow; omega
      have un : u.height≤n:=by simp [Tm.height] at allow; omega
      obtain ⟨fv,hd,rf⟩:=ihf fb n fn pool x
      obtain ⟨uv,hu,ru⟩:=ihu ub n un pool fv
      have depthF : depth (.arr A B)≤d:=Nat.le_trans f.typeBudget fb
      obtain ⟨y,hy,ry⟩:=(wrapReal rf depthF) uv (u.eval e) ru
      refine ⟨y,?_,ry⟩
      intro k
      apply Moves.step 2
      exact (hd (.second n l::k)).trans (.step 0 ((hu (.call (wrap d fv)::k)).trans (hy k)))

#print axioms poolLookup
#print axioms poolOutside
#print axioms pickDelivers
#print axioms buildReal
end Aperture.Graded.ArrowFloor
