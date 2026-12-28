import PALogic.Syntax

/-! Two-sorted second-order arithmetic formula syntax, embedding, and free variables. -/
set_option autoImplicit false

namespace L2Logic
open PALogic.Spec PALogic.Spec.PA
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

end L2
end L2Logic
