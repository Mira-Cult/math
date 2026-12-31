import Std

/-! Semantic first-order proof underlying Article 1 Proposition 7.1.
No assumption of external well-foundedness or standard naturals:
the carrier, successor, and primitive-recursive functions are those
of any model of the base. Only the displayed Π1 induction instance
is used. A literal first-order object derivation is a separate task.
-/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Stopping

variable {M : Type}

def Avoid (F : M → M → M) (x a : M) : Prop :=
  ∀ n : M, F x n ≠ a

def InductionInstance (domain : M → Prop) (less : M → M → Prop)
    (A : M → Prop) : Prop :=
  (∀ a, domain a → (∀ b, domain b → less b a → A b) → A a) →
  ∀ a, domain a → A a

theorem stop (zero : M) (succ : M → M) (domain : M → Prop)
    (less : M → M → Prop) (F : M → M → M) (x : M)
    (valid : ∀ n, domain (F x n))
    (ti : InductionInstance domain less (Avoid F x)) :
    ∃ n, ¬less (F x (succ n)) (F x n) := by
  classical
  apply Classical.byContradiction
  intro bad
  have descent : ∀ n, less (F x (succ n)) (F x n) := by
    intro n; exact Classical.byContradiction (fun e => bad ⟨n,e⟩)
  have progress : ∀ a, domain a → (∀ b, domain b → less b a → Avoid F x b) → Avoid F x a := by
    intro a _ ih n eq
    have below : less (F x (succ n)) a := eq ▸ descent n
    exact ih _ (valid _) below (succ n) rfl
  exact ti progress (F x zero) (valid zero) zero rfl

theorem consistency (zero : M) (succ : M → M) (domain : M → Prop)
    (less : M → M → Prop) (F : M → M → M) (proofContradiction : M → Prop)
    (valid : ∀ p n, proofContradiction p → domain (F p n))
    (ti : ∀ p, InductionInstance domain less (Avoid F p))
    (descent : ∀ p n, proofContradiction p → less (F p (succ n)) (F p n)) :
    ∀ p, ¬proofContradiction p := by
  intro p bad
  obtain ⟨n,hn⟩ := stop zero succ domain less F p (fun n => valid p n bad) (ti p)
  exact hn (descent p n bad)

theorem witnesses (zero : M) (succ : M → M) (domain : M → Prop)
    (less : M → M → Prop) (F H : M → M → M) (R : M → M → Prop)
    (valid : ∀ x n, domain (F x n))
    (ti : ∀ x, InductionInstance domain less (Avoid F x))
    (step : ∀ x n, less (F x (succ n)) (F x n) ∨ R x (H x n)) :
    ∀ x, ∃ y, R x y := by
  intro x
  obtain ⟨n,hn⟩ := stop zero succ domain less F x (valid x) (ti x)
  exact ⟨H x n,(step x n).resolve_left hn⟩

#print axioms stop
#print axioms consistency
#print axioms witnesses
end OrdinalProperties.Stopping
