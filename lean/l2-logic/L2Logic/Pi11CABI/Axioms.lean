import L2Logic.Substitution

/-! Object-language full induction, Π¹₁ comprehension, and full bar induction schemas. -/
set_option autoImplicit false

namespace L2Logic
open PALogic.Spec PALogic.Spec.PA
namespace L2
open PA

/-- Full `L2` induction axiom `p(0) → (∀⁰ x (p(x) → p(S x))) → ∀⁰ x p(x)`. -/
def inductionAx (x : Nat) (p : Form) : Form :=
  .imp (p.subst0 x .zero)
    (.imp (.all0 x (.imp p (p.subst0 x (.succ (.var x))))) (.all0 x p))

/-- `Π¹₁` comprehension axiom `∃¹ X ∀⁰ x (x ∈ X ↔ ∀¹ Y α)` for arithmetical `α`
    (allowing arbitrary free number and set parameters). -/
def pi11CAAx (xVar XVar YVar : Nat) (α : Form) : Form :=
  .ex1 XVar (.all0 xVar (.iff (.mem (.var xVar) XVar) (.all1 YVar α)))

/-- Set-progressiveness `∀⁰ x ((∀⁰ y (prec(y, x) → y ∈ X)) → x ∈ X)`. -/
def progSetForm (prec : Form) (yVar xVar XVar : Nat) : Form :=
  .all0 xVar (.imp (.all0 yVar (.imp prec (.mem (.var yVar) XVar))) (.mem (.var xVar) XVar))

/-- Well-foundedness `∀¹ X (Prog(prec, X) → ∀⁰ x (x ∈ X))`. -/
def wfForm (prec : Form) (yVar xVar XVar : Nat) : Form :=
  .all1 XVar (.imp (progSetForm prec yVar xVar XVar) (.all0 xVar (.mem (.var xVar) XVar)))

/-- Formula-progressiveness `∀⁰ x ((∀⁰ y (prec(y, x) → ψ(y))) → ψ(x))`. -/
def progForm (prec : Form) (yVar xVar : Nat) (ψ : Form) : Form :=
  .all0 xVar (.imp (.all0 yVar (.imp prec (ψ.subst0 xVar (.var yVar)))) ψ)

/-- Full `L2` Bar Induction / Transfinite Induction axiom (`BI`, Buchholz–Pohlers–Sieg LNM 897):
    `WF(prec) → Prog(prec, ψ) → ∀⁰ x ψ(x)` for arbitrary arithmetical `prec` (with number
    and set parameters) and arbitrary `L2` formula `ψ`. -/
def biAx (prec : Form) (yVar xVar XVar : Nat) (ψ : Form) : Form :=
  .imp (wfForm prec yVar xVar XVar) (.imp (progForm prec yVar xVar ψ) (.all0 xVar ψ))

end L2
end L2Logic
