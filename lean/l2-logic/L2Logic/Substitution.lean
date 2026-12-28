import L2Logic.Syntax

/-! Capture-avoidance and substitution for number and set variables. -/
set_option autoImplicit false

namespace L2Logic
open PALogic.Spec PALogic.Spec.PA
namespace L2
open PA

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

end L2
end L2Logic
