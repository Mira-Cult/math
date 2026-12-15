import PACert

/-! Concrete certificate for natural order, using induction on
Q(x) := ∀ y. y < x → P(y). This is a derivation, not an assertion of
truth of the induction formula in an external model. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Ordinary

/-- Auxiliary combinators, all expanded into Hilbert certificates. -/
def chain : List Form → Form → Form
  | [], p => p
  | a::G, p => chain G (.imp a p)
abbrev At (G : List Form) (p : Form) := Cert (chain G p)

variable {p q r : Form} {G : List Form}

def give : (G : List Form) → {p : Form} → Cert p → At G p
  | [], _, a => a
  | x::G, p, a => give G (.mp (.k1 p x) a)

def app : {G : List Form} → {p q : Form} →
    At G (.imp p q) → At G p → At G q
  | [], _, _, f, a => .mp f a
  | x::G, p, q, f, a =>
    app (G:=G) (p:=.imp x p) (q:=.imp x q)
      (app (G:=G) (p:=.imp x (.imp p q)) (q:=.imp (.imp x p) (.imp x q))
        (give G (.k2 x p q)) f) a

def weak (x : Form) (a : At G p) : At (x::G) p :=
  app (G:=G) (p:=p) (q:=.imp x p) (give G (.k1 p x)) a

def ident (p : Form) : Cert (.imp p p) :=
  .mp (.mp (.k2 p (.imp p p) p) (.k1 p (.imp p p))) (.k1 p p)
def newest (p : Form) (G : List Form) : At (p::G) p := give G (ident p)
def packed (p : Form) (a : At (p::G) q) : At G (.imp p q) := a

def explosive (t : Form) (a : At G p) (b : At G (.neg p)) : At G t :=
  app (app (give G (.k3 p t)) (packed _ (weak (.neg t) b))) a

def counter (p : Form) (v : At (.neg p::G) q) (b : At (.neg p::G) (.neg q)) : At G p :=
  let s := Form.imp (.neg p) q
  app (app (give G (.k3 s p)) (packed _ (explosive (.neg s) v b))) (packed _ v)

def deneg (p : Form) (a : At G (.neg (.neg p))) : At G p :=
  counter p (newest (.neg p) G) (weak _ a)

def oppose (p : Form) (f : At G (.imp p q)) (u : At G (.neg q)) : At G (.neg p) :=
  counter (.neg p) (app (weak _ f) (deneg p (newest _ G))) (weak _ u)

def disj (u : At G (.or p q)) (v : At G (.imp p r)) (z : At G (.imp q r)) :
    At G r :=
  counter r (app (weak _ z) (app (weak _ u) (oppose p (weak _ v) (newest _ G))))
    (newest _ G)

def first (u : At G (.and p q)) : At G p :=
  counter p (packed p (explosive (.neg q) (newest _ _) (weak _ (newest _ G)))) (weak _ u)

def Fresh (x : Nat) : List Form → Prop
  | [] => True
  | a::G => x ∉ a.freeVars ∧ Fresh x G

def introAll (x : Nat) : {G : List Form} → {p : Form} →
    Fresh x G → At G p → At G (.all x p)
  | [], _, _, h => .gen x h
  | a::G, p, v, h =>
    let t : At G (.all x (.imp a p)) := introAll x (G:=G) (p:=.imp a p) v.2 h
    let z : At G (.imp (.all x a) (.all x p)) := app (give G (.allDist x a p)) t
    app (weak a z) (app (give (a::G) (.allVacuous x a v.1)) (newest a G))

def x : Term := .var 1
def y : Term := .var 0
def P (t : Term) : Form := .probe t
def Q (t : Term) : Form := .all 0 (.imp (.lt y t) (P y))
def H : Form := .all 1 (.imp (Q x) (P x))
def Γ : List Form := [.lt y (.succ x),Q x,H]

def base : Cert (Q .zero) :=
  .gen 0 (packed (.lt y .zero) (explosive (P y) (newest _ []) (give _ (.ltZero y))))

def boundedStep : At Γ (P y) :=
  let fromLT : At Γ (.imp (.lt y x) (P y)) :=
    app (give Γ (.allElim 0 y (.imp (.lt y x) (P y)) ⟨trivial,trivial⟩))
      (weak _ (newest (Q x) [H]))
  let pr : At Γ (.imp (Q x) (P x)) :=
    app (give Γ (.allElim 1 x (.imp (Q x) (P x))
      ⟨.inr ⟨by decide,⟨trivial,trivial⟩⟩,trivial⟩)) (weak _ (weak _ (newest H [])))
  let current : At Γ (P x) := app pr (weak _ (newest (Q x) [H]))
  let fromEQ : At Γ (.imp (.eq y x) (P y)) := by
    let D := Form.eq y x
    have l : At (D::Γ) (.imp D (.imp (.imp (P y) (P y)) (.imp (P x) (P y)))) :=
      give _ (.eqSubst 1 y x (.imp (P x) (P y)) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩)
    exact packed D (app (app (app l (newest D Γ)) (give _ (ident (P y)))) (weak _ current))
  let cases : At Γ (.iff (.lt y (.succ x)) (.or (.lt y x) (.eq y x))) :=
    give _ (.ltSucc y x)
  disj (app (first cases) (newest _ _)) fromLT fromEQ

def step : At [H] (.all 1 (.imp (Q x) (Q (.succ x)))) :=
  introAll 1 ⟨by decide,trivial⟩ (packed (Q x)
    (introAll 0 ⟨by decide,by decide,trivial⟩ (packed (.lt y (.succ x)) boundedStep)))

def natural : PA.Form := .lt y x

def proof : Cert (TI natural) :=
  let b : At [H] (.all 1 (Q x)) :=
    app (app (give [H] (.ind 1 (Q x) (.inr ⟨by decide,trivial,trivial⟩) (.inr ⟨by decide,trivial,trivial⟩))) (give _ base)) step
  packed H (app (app (give [H] (.allDist 1 (Q x) (P x))) (newest H [])) b)

def nodes : {p : Form} → Cert p → Nat
  | _, .mp l r => nodes l + nodes r + 1
  | _, .gen _ r => nodes r + 1
  | _, _ => 1

def cmp (y x : Nat) := decide (y < x)

theorem directed : Directed cmp natural (fun _ => 0) := by
  intro a b t
  change b < a
  exact of_decide_eq_true t

theorem derives : Derives (TI natural) := certificate.mp ⟨proof⟩

theorem decreasing : WellFounded (fun y x => cmp y x = true) :=
  noDescent derives directed

end PALogic.Spec.PA.Unary.Ordinary

open PALogic.Spec.PA.Unary
#print axioms Ordinary.proof
#print axioms Ordinary.derives
#eval (Ordinary.nodes Ordinary.proof, allowance Ordinary.proof + 6)
