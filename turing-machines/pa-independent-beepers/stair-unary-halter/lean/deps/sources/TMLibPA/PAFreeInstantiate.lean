import TMLibPA.RelationalLet

namespace TMLibPA.PAFreeInstantiate
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.RelationalLet
set_option autoImplicit false

abbrev Plan := List (Nat×Term)

def apply (p : Form) (xs : Plan) : Form := xs.foldl (fun f (x,t) => f.subst x t) p

def admits (p : Form) : Plan → Bool
  | [] => true
  | (x,t)::xs => safeCheck x t p && admits (p.subst x t) xs

/-- Direct Lean `Form` input; no parallel frontend syntax. The
certificate checks binders at every actual intermediate formula. -/
theorem instantiate (p : Form) (xs : Plan) (h : admits p xs = true) (d : Derives p) :
    Derives (apply p xs) := by
  induction xs generalizing p with
  | nil => exact d
  | cons head tail ih =>
    rcases head with ⟨i,t⟩
    change (safeCheck i t p && admits (p.subst i t) tail)=true at h
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp h
    exact ih _ rest (.mp (.allElim i t p ((safeCheck_exact _ _ _).mp one)) (.gen i d))

example : admits (.all 56 (.eq (.var 0) (.var 56))) [(0,.var 56)] = false := by decide
example : admits (.all 56 (.eq (.var 0) (.var 56))) [(0,.var 55)] = true := by decide

#print axioms instantiate
end TMLibPA.PAFreeInstantiate
