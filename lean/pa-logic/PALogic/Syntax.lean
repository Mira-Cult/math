import Init

/-! # First-order arithmetic syntax and standard interpretation -/
set_option autoImplicit false

namespace PALogic.Spec.PA

inductive Term where
  | var  : Nat → Term
  | zero : Term
  | succ : Term → Term
  | add  : Term → Term → Term
  | mul  : Term → Term → Term
  deriving DecidableEq, Repr

def Term.num : Nat → Term
  | 0     => .zero
  | n + 1 => .succ (.num n)

def Term.vars : Term → List Nat
  | .var i   => [i]
  | .zero    => []
  | .succ t  => t.vars
  | .add t u => t.vars ++ u.vars
  | .mul t u => t.vars ++ u.vars

def Term.subst (t : Term) (x : Nat) (s : Term) : Term :=
  match t with
  | .var j   => if j = x then s else .var j
  | .zero    => .zero
  | .succ t  => .succ (t.subst x s)
  | .add t u => .add (t.subst x s) (u.subst x s)
  | .mul t u => .mul (t.subst x s) (u.subst x s)

abbrev Env := Nat → Nat

def Env.update (env : Env) (x val : Nat) : Env :=
  fun y => if y = x then val else env y

def Term.eval (env : Env) : Term → Nat
  | .var i   => env i
  | .zero    => 0
  | .succ t  => t.eval env + 1
  | .add t u => t.eval env + u.eval env
  | .mul t u => t.eval env * u.eval env

inductive Form where
  | eq  : Term → Term → Form
  | lt  : Term → Term → Form
  | imp : Form → Form → Form
  | neg : Form → Form
  | all : Nat → Form → Form
  deriving DecidableEq, Repr

def Form.bot : Form := .neg (.eq .zero .zero)
def Form.top : Form := .eq .zero .zero
def Form.or  (p q : Form) : Form := .imp (.neg p) q
def Form.and (p q : Form) : Form := .neg (.imp p (.neg q))
def Form.iff (p q : Form) : Form := .and (.imp p q) (.imp q p)
def Form.ex  (x : Nat) (p : Form) : Form := .neg (.all x (.neg p))
def Form.le  (t u : Term) : Form := .lt t (.succ u)
def Form.bAll (x : Nat) (bound : Term) (p : Form) : Form :=
  .all x (.imp (.lt (.var x) bound) p)
def Form.bEx (x : Nat) (bound : Term) (p : Form) : Form :=
  .ex x (.and (.lt (.var x) bound) p)

def Form.freeVars : Form → List Nat
  | .eq t u  => t.vars ++ u.vars
  | .lt t u  => t.vars ++ u.vars
  | .imp p q => p.freeVars ++ q.freeVars
  | .neg p   => p.freeVars
  | .all x p => p.freeVars.filter (fun v => v != x)

def SafeSubst (x : Nat) (s : Term) : Form → Prop
  | .eq _ _  => True
  | .lt _ _  => True
  | .imp p q => SafeSubst x s p ∧ SafeSubst x s q
  | .neg p   => SafeSubst x s p
  | .all y p => y = x ∨ (y ∉ s.vars ∧ SafeSubst x s p)

def Form.subst (p : Form) (x : Nat) (s : Term) : Form :=
  match p with
  | .eq t u  => .eq (t.subst x s) (u.subst x s)
  | .lt t u  => .lt (t.subst x s) (u.subst x s)
  | .imp p q => .imp (p.subst x s) (q.subst x s)
  | .neg p   => .neg (p.subst x s)
  | .all y p => if y = x then .all y p else .all y (p.subst x s)

def Form.holds (env : Env) : Form → Prop
  | .eq t u  => t.eval env = u.eval env
  | .lt t u  => t.eval env < u.eval env
  | .imp p q => p.holds env → q.holds env
  | .neg p   => ¬ p.holds env
  | .all x p => ∀ v : Nat, p.holds (env.update x v)

def SentenceTrue (p : Form) : Prop :=
  ∀ env : Env, p.holds env


end PALogic.Spec.PA
