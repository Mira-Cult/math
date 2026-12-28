import PALogic.Syntax

/-! # Classical Hilbert calculus with PA axioms -/
set_option autoImplicit false

namespace PALogic.Spec.PA

def inductionAx (x : Nat) (p : Form) : Form :=
  .imp (p.subst x .zero)
    (.imp (.all x (.imp p (p.subst x (.succ (.var x))))) (.all x p))

/-- Standard Hilbert calculus for classical first-order Peano Arithmetic. -/
inductive Derives : Form → Prop
  | mp   {p q : Form} : Derives (.imp p q) → Derives p → Derives q
  | gen  (x : Nat) {p : Form} : Derives p → Derives (.all x p)
  | k1   (p q : Form) : Derives (.imp p (.imp q p))
  | k2   (p q r : Form) :
      Derives (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3   (p q : Form) :
      Derives (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | allDist (x : Nat) (p q : Form) :
      Derives (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))
  | allVacuous (x : Nat) (p : Form) (hx : x ∉ p.freeVars) :
      Derives (.imp p (.all x p))
  | allElim (x : Nat) (t : Term) (p : Form) (h : SafeSubst x t p) :
      Derives (.imp (.all x p) (p.subst x t))
  | eqRefl (t : Term) : Derives (.eq t t)
  | eqSubst (x : Nat) (t u : Term) (p : Form)
      (ht : SafeSubst x t p) (hu : SafeSubst x u p) :
      Derives (.imp (.eq t u) (.imp (p.subst x t) (p.subst x u)))
  | pa1 (t : Term) : Derives (.neg (.eq (.succ t) .zero))
  | pa2 (t u : Term) : Derives (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t : Term) : Derives (.eq (.add t .zero) t)
  | pa4 (t u : Term) : Derives (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t : Term) : Derives (.eq (.mul t .zero) .zero)
  | pa6 (t u : Term) : Derives (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t : Term) : Derives (.neg (.lt t .zero))
  | ltSucc (t u : Term) :
      Derives (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x : Nat) (p : Form)
      (h0 : SafeSubst x .zero p) (hs : SafeSubst x (.succ (.var x)) p) :
      Derives (inductionAx x p)


end PALogic.Spec.PA
