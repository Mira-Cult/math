import L2Logic.Pi11CABI.Axioms
import LogicCommon.Hilbert

/-! Classical Hilbert derivations for Π¹₁-CA + BI, retaining the original constructor API. -/
set_option autoImplicit false

namespace L2Logic
open PALogic.Spec PALogic.Spec.PA
namespace Pi11CABI
open PA L2

/-- Classical Hilbert deduction for full `Π¹₁-CA + BI` (Buchholz 1987). -/
inductive Derives : L2.Form → Prop
  | mp   {p q : L2.Form} : Derives (.imp p q) → Derives p → Derives q
  | gen0 (x : Nat) {p : L2.Form} : Derives p → Derives (.all0 x p)
  | gen1 (X : Nat) {p : L2.Form} : Derives p → Derives (.all1 X p)
  | k1   (p q : L2.Form) : Derives (.imp p (.imp q p))
  | k2   (p q r : L2.Form) :
      Derives (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3   (p q : L2.Form) :
      Derives (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | all0Dist (x : Nat) (p q : L2.Form) :
      Derives (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q)))
  | all0Vacuous (x : Nat) (p : L2.Form) (hx : x ∉ p.freeNumVars) :
      Derives (.imp p (.all0 x p))
  | all0Elim (x : Nat) (t : Term) (p : L2.Form) (h : SafeSubst0 x t p) :
      Derives (.imp (.all0 x p) (p.subst0 x t))
  | all1Dist (X : Nat) (p q : L2.Form) :
      Derives (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q)))
  | all1Vacuous (X : Nat) (p : L2.Form) (hX : X ∉ p.freeSetVars) :
      Derives (.imp p (.all1 X p))
  | all1Elim (X Y : Nat) (p : L2.Form) (h : SafeSubst1 X Y p) :
      Derives (.imp (.all1 X p) (p.subst1 X Y))
  | eqRefl (t : Term) : Derives (.eq t t)
  | eqSubst (x : Nat) (t u : Term) (p : L2.Form)
      (ht : SafeSubst0 x t p) (hu : SafeSubst0 x u p) :
      Derives (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u)))
  | pa1 (t : Term) : Derives (.neg (.eq (.succ t) .zero))
  | pa2 (t u : Term) : Derives (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t : Term) : Derives (.eq (.add t .zero) t)
  | pa4 (t u : Term) : Derives (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t : Term) : Derives (.eq (.mul t .zero) .zero)
  | pa6 (t u : Term) : Derives (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t : Term) : Derives (.neg (.lt t .zero))
  | ltSucc (t u : Term) :
      Derives (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x : Nat) (p : L2.Form)
      (h0 : SafeSubst0 x .zero p) (hs : SafeSubst0 x (.succ (.var x)) p) :
      Derives (L2.inductionAx x p)
  | pi11_ca (xVar XVar YVar : Nat) (α : L2.Form)
      (harith : IsArith α) (hne : XVar ≠ YVar) (hfresh : XVar ∉ α.freeSetVars) :
      Derives (pi11CAAx xVar XVar YVar α)
  | bi (prec : L2.Form) (yVar xVar XVar : Nat) (ψ : L2.Form)
      (harith : IsArith prec) (hyx : yVar ≠ xVar)
      (hX : XVar ∉ prec.freeSetVars) (hy : yVar ∉ ψ.freeNumVars)
      (hs : SafeSubst0 xVar (.var yVar) ψ) :
      Derives (biAx prec yVar xVar XVar ψ)

/-- Shared propositional proof operations, instantiated by the existing deductive calculus. -/
def hilbert : LogicCommon.Hilbert L2.Form where
  derives := Derives
  imp := L2.Form.imp
  neg := L2.Form.neg
  mp := @Derives.mp
  k1 := Derives.k1
  k2 := Derives.k2
  k3 := Derives.k3

end Pi11CABI
end L2Logic
