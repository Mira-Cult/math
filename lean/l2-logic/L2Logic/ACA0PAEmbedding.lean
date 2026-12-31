import L2Logic.ACA0Theory
import L2Logic.PAEmbedding
import L2Logic.ArithmeticalRelations
import PALogic.PRNumeralProof

/-! Literal derivation embedding of the original PA calculus into the
existing arithmetic-comprehension L2 calculus with arbitrary extras. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic
open PALogic PALogic.Spec PALogic.Spec.PA L2 Aperture.Bridge

theorem pa_embeds_in_aca0 {T : L2.Form→Prop} {p : PALogic.Spec.PA.Form} (h : PALogic.Spec.PA.Derives p) :
    ACA0.Derives T (L2.ofPA p) := by
  induction h with
  | mp _ _ ih1 ih2 =>
    exact ACA0.Derives.mp ih1 ih2
  | gen x _ ih =>
    exact ACA0.Derives.gen0 x ih
  | k1 p q =>
    exact .ax (.k1 (L2.ofPA p) (L2.ofPA q))

  | k2 p q r =>
    exact .ax (.k2 (L2.ofPA p) (L2.ofPA q) (L2.ofPA r))

  | k3 p q =>
    exact .ax (.k3 (L2.ofPA p) (L2.ofPA q))

  | allDist x p q =>
    exact .ax (.all0Dist x (L2.ofPA p) (L2.ofPA q))

  | allVacuous x p hx =>
    exact .ax (.all0Vacuous x (L2.ofPA p) (by rw [ofPA_freeNumVars]; exact hx))

  | allElim x t p hs =>
    change ACA0.Derives T (.imp (.all0 x (L2.ofPA p)) (L2.ofPA (p.subst x t)))
    rw [ofPA_subst0]
    exact .ax (.all0Elim x t (L2.ofPA p) ((ofPA_safeSubst0 x t p).mpr hs))

  | eqRefl t =>
    exact .ax (.eqRefl t)

  | eqSubst x t u p ht hu =>
    change ACA0.Derives T
      (.imp (.eq t u) (.imp (L2.ofPA (p.subst x t)) (L2.ofPA (p.subst x u))))
    simp only [ofPA_subst0]
    exact .ax (.eqSubst x t u (L2.ofPA p)
      ((ofPA_safeSubst0 x t p).mpr ht) ((ofPA_safeSubst0 x u p).mpr hu))

  | pa1 t =>
    exact .ax (.pa1 t)

  | pa2 t u =>
    exact .ax (.pa2 t u)

  | pa3 t =>
    exact .ax (.pa3 t)

  | pa4 t u =>
    exact .ax (.pa4 t u)

  | pa5 t =>
    exact .ax (.pa5 t)

  | pa6 t u =>
    exact .ax (.pa6 t u)

  | ltZero t =>
    exact .ax (.ltZero t)

  | ltSucc t u =>
    rw [Pi11Controls.ofPA_iff, Pi11Controls.ofPA_or]
    exact .ax (.ltSucc t u)

  | ind x p h0 hs =>
    rw [Pi11Controls.ofPA_inductionAx]
    exact .ax (.ind x (L2.ofPA p) (CodedOmega.Arithmetic.ofPA_arith p)
      ((ofPA_safeSubst0 x .zero p).mpr h0) ((ofPA_safeSubst0 x (.succ (.var x)) p).mpr hs))

theorem prNumeralDerivesACA0 {T : L2.Form→Prop} {n : Nat} (p : PR n) (xs : Fin n→Nat) :
    ACA0.Derives T (L2.ofPA (PALogic.PRRepresentation.compile p
      (fun i=>.num (xs i)) (.num (p.eval xs)))) :=
  pa_embeds_in_aca0 (PALogic.PRRepresentation.numeralDerives p xs)

#print axioms pa_embeds_in_aca0
#print axioms prNumeralDerivesACA0
end L2Logic
