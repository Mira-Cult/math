import L2Logic.ACA0Theory

/-! A finite schematic Hilbert derivation language. All set names
mean one and the same nominated predicate; set quantification is
administrative and will erase. No comprehension axiom is present.
The numerical induction axiom allows that schematic predicate.
Actual derivation data live in Type, not a proof-existence oracle. -/
set_option autoImplicit false
namespace PALogic.Schematic
open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2Logic.L2
open L2Logic
inductive Axiom : L2.Form→Type where
  | k1   (p q : L2.Form) : Axiom (.imp p (.imp q p))
  | k2   (p q r : L2.Form) :
      Axiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3   (p q : L2.Form) :
      Axiom (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | all0Dist (x : Nat) (p q : L2.Form) :
      Axiom (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q)))
  | all0Vacuous (x : Nat) (p : L2.Form) (hx : x ∉ p.freeNumVars) :
      Axiom (.imp p (.all0 x p))
  | all0Elim (x : Nat) (t : Term) (p : L2.Form) (h : SafeSubst0 x t p) :
      Axiom (.imp (.all0 x p) (p.subst0 x t))
  | all1Dist (X : Nat) (p q : L2.Form) :
      Axiom (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q)))
  | all1Vacuous (X : Nat) (p : L2.Form) (hX : X ∉ p.freeSetVars) :
      Axiom (.imp p (.all1 X p))
  | all1Elim (X Y : Nat) (p : L2.Form) (h : SafeSubst1 X Y p) :
      Axiom (.imp (.all1 X p) (p.subst1 X Y))
  | eqRefl (t : Term) : Axiom (.eq t t)
  | eqSubst (x : Nat) (t u : Term) (p : L2.Form)
      (ht : SafeSubst0 x t p) (hu : SafeSubst0 x u p) :
      Axiom (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u)))
  | pa1 (t : Term) : Axiom (.neg (.eq (.succ t) .zero))
  | pa2 (t u : Term) : Axiom (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t : Term) : Axiom (.eq (.add t .zero) t)
  | pa4 (t u : Term) : Axiom (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t : Term) : Axiom (.eq (.mul t .zero) .zero)
  | pa6 (t u : Term) : Axiom (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t : Term) : Axiom (.neg (.lt t .zero))
  | ltSucc (t u : Term) :
      Axiom (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x : Nat) (p : L2.Form)
      (h0 : SafeSubst0 x .zero p) (hs : SafeSubst0 x (.succ (.var x)) p) :
      Axiom (L2.inductionAx x p)


inductive Derives : L2.Form→Type where
  | ax {p : L2.Form} : Axiom p → Derives p
  | mp {p q : L2.Form} : Derives (.imp p q) → Derives p → Derives q
  | gen0 (x : Nat) {p : L2.Form} : Derives p → Derives (.all0 x p)
  | gen1 (X : Nat) {p : L2.Form} : Derives p → Derives (.all1 X p)

end PALogic.Schematic
