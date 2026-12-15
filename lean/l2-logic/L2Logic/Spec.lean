import Init
import PALogic.Spec

/-!
# Full Second-Order Arithmetic `Π¹₁-CA + BI` (`L2` & `Pi11CABI`)

Self-contained specification (`import Init` + `PALogic.Spec` only) of classical
second-order arithmetic **`Π¹₁-CA + BI`** in the sense of Buchholz (1987) /
Buchholz–Pohlers–Sieg (LNM 897, Ch. I §1.2):
- Two-sorted classical predicate logic `L2.Form` over `{0, S, +, ×, =, <, ∈}`
- Canonical embedding `L2.ofPA : PALogic.Spec.PA.Form → L2.Form`
- Standard full second-order semantics `(ℕ, Nat → Prop)` (`L2.Form.holds`, `L2.SentenceTrue`)
- Hilbert calculus `Pi11CABI.Derives` with full `L2` induction, `Π¹₁-CA` (with arbitrary
  free number and set parameters), and full `L2` Bar Induction (`BI`)
- Canonical `L2` marked-beeping sentences (`infiniteMarkedBeepingSentence`,
  `infiniteMarkedBeepingManyTimesSentence`, `notEventuallySilentMarkedSentence`).
-/

set_option autoImplicit false

namespace L2Logic

open PALogic.Spec
open PALogic.Spec.PA

/-! ## 4. Full Second-Order Arithmetic `Π¹₁-CA + BI` (`L2` & `Pi11CABI`) -/

namespace L2
open PA

/-- Formulas of two-sorted second-order arithmetic `L2` over `{0, S, +, ×, =, <, ∈}`.
    First-order variables (`all0`, `PA.Term.var`) range over numbers `Nat`;
    second-order variables (`all1`, `mem _ X`) range over subsets `X ⊆ Nat`. -/
inductive Form where
  | eq   : Term → Term → Form
  | lt   : Term → Term → Form
  | mem  : Term → Nat → Form
  | imp  : Form → Form → Form
  | neg  : Form → Form
  | all0 : Nat → Form → Form
  | all1 : Nat → Form → Form
  deriving DecidableEq, Repr

/-- Canonical syntactic embedding of first-order `PA.Form` into `L2.Form`. -/
def ofPA : PA.Form → Form
  | .eq t u  => .eq t u
  | .lt t u  => .lt t u
  | .imp p q => .imp (ofPA p) (ofPA q)
  | .neg p   => .neg (ofPA p)
  | .all x p => .all0 x (ofPA p)

def Form.bot : Form := .neg (.eq .zero .zero)
def Form.top : Form := .eq .zero .zero
def Form.or  (p q : Form) : Form := .imp (.neg p) q
def Form.and (p q : Form) : Form := .neg (.imp p (.neg q))
def Form.iff (p q : Form) : Form := .and (.imp p q) (.imp q p)
def Form.ex0 (x : Nat) (p : Form) : Form := .neg (.all0 x (.neg p))
def Form.ex1 (X : Nat) (p : Form) : Form := .neg (.all1 X (.neg p))
def Form.le  (t u : Term) : Form := .lt t (.succ u)

def Form.freeNumVars : Form → List Nat
  | .eq t u   => t.vars ++ u.vars
  | .lt t u   => t.vars ++ u.vars
  | .mem t _  => t.vars
  | .imp p q  => p.freeNumVars ++ q.freeNumVars
  | .neg p    => p.freeNumVars
  | .all0 x p => p.freeNumVars.filter (fun v => v != x)
  | .all1 _ p => p.freeNumVars

def Form.freeSetVars : Form → List Nat
  | .eq _ _   => []
  | .lt _ _   => []
  | .mem _ X  => [X]
  | .imp p q  => p.freeSetVars ++ q.freeSetVars
  | .neg p    => p.freeSetVars
  | .all0 _ p => p.freeSetVars
  | .all1 X p => p.freeSetVars.filter (fun V => V != X)

/-- Capture-avoiding guard for substituting number term `s` for number variable `x`. -/
def SafeSubst0 (x : Nat) (s : Term) : Form → Prop
  | .eq _ _   => True
  | .lt _ _   => True
  | .mem _ _  => True
  | .imp p q  => SafeSubst0 x s p ∧ SafeSubst0 x s q
  | .neg p    => SafeSubst0 x s p
  | .all0 y p => y = x ∨ (y ∉ s.vars ∧ SafeSubst0 x s p)
  | .all1 _ p => SafeSubst0 x s p

def Form.subst0 (p : Form) (x : Nat) (s : Term) : Form :=
  match p with
  | .eq t u   => .eq (t.subst x s) (u.subst x s)
  | .lt t u   => .lt (t.subst x s) (u.subst x s)
  | .mem t X  => .mem (t.subst x s) X
  | .imp p q  => .imp (p.subst0 x s) (q.subst0 x s)
  | .neg p    => .neg (p.subst0 x s)
  | .all0 y p => if y = x then .all0 y p else .all0 y (p.subst0 x s)
  | .all1 X p => .all1 X (p.subst0 x s)

/-- Capture-avoiding guard for substituting set variable `Y` for set variable `X`. -/
def SafeSubst1 (X Y : Nat) : Form → Prop
  | .eq _ _   => True
  | .lt _ _   => True
  | .mem _ _  => True
  | .imp p q  => SafeSubst1 X Y p ∧ SafeSubst1 X Y q
  | .neg p    => SafeSubst1 X Y p
  | .all0 _ p => SafeSubst1 X Y p
  | .all1 Z p => Z = X ∨ (Z ≠ Y ∧ SafeSubst1 X Y p)

def Form.subst1 (p : Form) (X Y : Nat) : Form :=
  match p with
  | .eq t u   => .eq t u
  | .lt t u   => .lt t u
  | .mem t Z  => .mem t (if Z = X then Y else Z)
  | .imp p q  => .imp (p.subst1 X Y) (q.subst1 X Y)
  | .neg p    => .neg (p.subst1 X Y)
  | .all0 x p => .all0 x (p.subst1 X Y)
  | .all1 Z p => if Z = X then .all1 Z p else .all1 Z (p.subst1 X Y)

/-- `p` is arithmetical (`Δ¹₀`): contains no bound second-order quantifiers `all1`
    (may contain arbitrary free number variables and arbitrary free set variables). -/
def IsArith : Form → Prop
  | .eq _ _   => True
  | .lt _ _   => True
  | .mem _ _  => True
  | .imp p q  => IsArith p ∧ IsArith q
  | .neg p    => IsArith p
  | .all0 _ p => IsArith p
  | .all1 _ _ => False

abbrev SetEnv := Nat → (Nat → Prop)

def SetEnv.update (senv : SetEnv) (X : Nat) (S : Nat → Prop) : SetEnv :=
  fun Y => if Y = X then S else senv Y

/-- Standard full second-order model `(ℕ, 𝒫(ℕ))` satisfaction. -/
def Form.holds (env0 : Env) (env1 : SetEnv) : Form → Prop
  | .eq t u   => t.eval env0 = u.eval env0
  | .lt t u   => t.eval env0 < u.eval env0
  | .mem t X  => env1 X (t.eval env0)
  | .imp p q  => p.holds env0 env1 → q.holds env0 env1
  | .neg p    => ¬ p.holds env0 env1
  | .all0 x p => ∀ v : Nat, p.holds (env0.update x v) env1
  | .all1 X p => ∀ S : Nat → Prop, p.holds env0 (env1.update X S)

def SentenceTrue (p : Form) : Prop :=
  ∀ (env0 : Env) (env1 : SetEnv), p.holds env0 env1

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

end Pi11CABI

/-- Canonical `L2` arithmetic sentence for "`M` fires `(qMark, symMark)` infinitely often". -/
def infiniteMarkedBeepingSentence (M : Machine) (qMark : Nat) (symMark : Bool) : L2.Form :=
  L2.ofPA (markedBeepsInfinitelyOftenForm M qMark symMark)

/-- Canonical `L2` arithmetic sentence for "`M` fires `(qMark, symMark)` infinitely many times". -/
def infiniteMarkedBeepingManyTimesSentence (M : Machine) (qMark : Nat) (symMark : Bool) : L2.Form :=
  L2.ofPA (markedBeepsInfinitelyManyTimesForm M qMark symMark)

/-- Canonical `L2` arithmetic sentence for "`M` is not eventually silent on `(qMark, symMark)`". -/
def notEventuallySilentMarkedSentence (M : Machine) (qMark : Nat) (symMark : Bool) : L2.Form :=
  L2.ofPA (markedNotEventuallySilentForm M qMark symMark)


end L2Logic
