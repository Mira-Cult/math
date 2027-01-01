import ArithmeticHenkin.DefinableSoundness
import L2Logic.ACA0Context
set_option autoImplicit false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2 L2Logic.ACA0.Context
universe u
variable {M : Type u} {A : Arithmetic M} {P Q : M→Prop}

theorem contextSound (H : PAWithPredicates A P Q)
    {Θ : L2.Form→Prop} (hΘ : ∀ p, Θ p→Valid A P Q p)
    {Γ : List Form} {p : Form} (proof : D Θ Γ p)
    (a : NEnv M) (s : SEnv A P Q) (context : ∀ q∈Γ,holds A q a s) :
    holds A p a s := by
  have h := sourceSound A H hΘ proof a s
  have peel : ∀ Δ : List L2.Form, holds A (close Θ Δ p) a s →
      (∀ q∈Δ,holds A q a s) → holds A p a s := by
    intro Δ
    induction Δ with
    | nil => intro hh _; exact hh
    | cons q Δ ih =>
      intro hh ctx
      exact ih (hh (ctx q (by simp))) (fun r hr=>ctx r (List.mem_cons_of_mem _ hr))
  exact peel Γ h context

#print axioms contextSound
end L2Logic.ACA0.DefinableSets
