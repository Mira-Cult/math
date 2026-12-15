import PACert
/-! Every certified upper cuts off at least one *closed* tower segment.
No coherent family of proposed lower maps is needed. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
open BeeperPA.Ordinal

/-- Only agreement on earlier/later pairs through the endpoint matters. -/
def Contains (E : Edge) (a : E0) :=
  ∃ c : E0 → Nat, ∀ u v, u < v → v ≤ a → E (c u) (c v) = true

theorem boundedFence {E : Edge} {a : E0} {f : Nat → E0}
    (b : ∀ x, f x < a) (s : ∀ y x, E y x = true → f y < f x) :
    ¬ Contains E a := by
  rintro ⟨c,h⟩
  have diagonal (v : E0) : v ≤ a → ¬ f (c v) < v := by
    induction v using E0.wf_lt.induction with
    | h v ih =>
      intro hv d
      have l : f (c v) ≤ a := E0.le_iff_lt_or_eq.mpr (.inl (b _))
      exact ih _ d l (s _ _ (h _ _ d hv))
  exact diagonal a (E0.le_iff_lt_or_eq.mpr (.inr rfl)) (b _)

theorem excludes {E : Edge} {e : PA.Form} {ρ : Env}
    (u : Cert (TI e)) (d : Directed E e ρ) :
    ¬ Contains E (E0.tau (allowance u+4)) := by
  obtain ⟨_,b,s⟩ := boundedOf u d
  exact boundedFence b s

theorem noTI {E : Edge} {e : PA.Form} {ρ : Env}
    (d : Directed E e ρ) (p : ∀ n, Contains E (E0.tau n)) :
    ¬ Derives (TI e) := by
  intro q
  obtain ⟨u⟩ := certificate.mpr q
  exact excludes u d (p _)

theorem noFull {E : Edge} {e : PA.Form} {ρ : Env} (d : Directed E e ρ)
    (c : E0 → Nat) (s : ∀ a b, a < b → E (c a) (c b) = true) :
    ¬ Derives (TI e) :=
  noTI d fun _ => ⟨c,fun a b l _ => s a b l⟩

end PALogic.Spec.PA.Unary
#print axioms PALogic.Spec.PA.Unary.excludes
#print axioms PALogic.Spec.PA.Unary.noTI
#print axioms PALogic.Spec.PA.Unary.noFull
