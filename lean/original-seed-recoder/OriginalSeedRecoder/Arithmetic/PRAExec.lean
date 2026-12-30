import OriginalSeedRecoder.Arithmetic.PRAJoint

/-! Arithmetic macros for reducing literal transition guards at unspecified,
    possibly nonstandard, payloads. All lemmas are uniform in the model. -/
namespace Aperture.PRA.Exec
open Bridge
variable {M : Type} [Ops M] [Model M] {n : Nat}

def eqv (x y a b : M) := cond ((x ⊖ₚ y) ⊕ₚ (y ⊖ₚ x)) a b
def less (x y a b : M) := cond (y ⊖ₚ x) b a

theorem eqvE (x y a b : PR n) (s : Fin n → M) :
    eval (Code.eqIf x y a b) s = eqv (eval x s) (eval y s) (eval a s) (eval b s) := by
  rw [Code.eqIf,chooseE,addE,subE,subE]; rfl

theorem lessE (x y a b : PR n) (s : Fin n → M) :
    eval (Code.ltIf x y a b) s = less (eval x s) (eval y s) (eval a s) (eval b s) := by
  rw [Code.ltIf,chooseE,subE]; rfl

theorem eqvHit {x y : M} (a b : M) (e : x = y) : eqv x y a b = a := by
  rw [eqv,e,subSelf,addZ,condZ]

theorem eqvMiss {x y : M} (a b : M) (e : x ≠ y) : eqv x y a b = b := by
  let v := push x (push y (push a (push b Fin.elim0)))
  have h := eqIfDiff (.proj 0) (.proj 1) (.proj 2) (.proj 3) v (by
    rw [Equations.proj,Equations.proj]; exact e)
  rw [eqvE] at h
  simp only [Equations.proj] at h; exact h

theorem small {x y : M} (h : x <ₚ y) (a b : M) : less x y a b = a := by
  rw [less,ltDiff h,condS]
theorem large {x y : M} (h : y ≤ₚ x) (a b : M) : less x y a b = b := by
  rw [less,show y ⊖ₚ x = Z from h,condZ]

end Aperture.PRA.Exec
register_simp_attr pra_exec
