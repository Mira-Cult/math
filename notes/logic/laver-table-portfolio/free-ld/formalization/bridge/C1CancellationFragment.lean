import Lean
import C1Canonical
import C1WitnessBound
namespace C1CancellationFragment
open C1Interpolation C1Canonical C1WitnessBound
universe u
variable {α : Type u}
variable (op : α → α → α)
variable (ld : ∀ a b c : α, op a (op b c) = op (op a b) (op a c))

-- Nonempty chains of right applications in the initial left factor.
inductive StrictLeft : α → α → Prop where
  | one (a b : α) : StrictLeft a (op a b)
  | tail {a b : α} (c : α) : StrictLeft a b → StrictLeft a (op b c)

include ld in
theorem strict_left_map (z : α) {a b : α} (h : StrictLeft op a b) :
    StrictLeft op (op z a) (op z b) := by
  induction h with
  | one b => rw [ld]; exact StrictLeft.one _ _
  | tail c h ih => rw [ld]; exact StrictLeft.tail _ ih

-- Reduction to the two known DJ comparison/order properties. These remain
-- assumptions here, not formalized theorems on the free LD quotient.
def Trichotomy : Prop :=
  ∀ a b : α, a=b ∨ StrictLeft op a b ∨ StrictLeft op b a
def Irreflex : Prop := ∀ a : α, ¬ StrictLeft op a a

include ld in
theorem cancellation_of_order (cmp : Trichotomy op) (irr : Irreflex op)
    (z a b : α) (h : op z a = op z b) : a=b := by
  rcases cmp a b with he | hab | hba
  · exact he
  · have ht := strict_left_map op ld z hab
    rw [h] at ht
    exact False.elim (irr _ ht)
  · have ht := strict_left_map op ld z hba
    rw [h] at ht
    exact False.elim (irr _ ht)

theorem free_cancellation_of_order
    (cmp : Trichotomy freeMul) (irr : Irreflex freeMul) : FreeCancellation :=
  cancellation_of_order freeMul free_ld cmp irr

-- The right-spine model is exact and needs no free cancellation assumption.
theorem free_rho (a b : Term) (h : word a = word b) : rho a = rho b := by
  have he : freeDesc rhoMul rho_ld 0 (word a) = freeDesc rhoMul rho_ld 0 (word b) :=
    congrArg (freeDesc rhoMul rho_ld 0) h
  change Term.eval rhoMul 0 a = Term.eval rhoMul 0 b at he
  simpa only [eval_rho] using he

theorem left_eq_rho (a b c : Term)
    (h : freeMul (word a) (word b) = freeMul (word a) (word c)) :
    rho b = rho c := by
  rw [freeMul_word, freeMul_word] at h
  have hr := free_rho _ _ h
  change rho b+1 = rho c+1 at hr
  omega

theorem rho_herring (n : Nat) : rho (herring n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [herring,rho,ih]

-- Unconditional left cancellation on arbitrary-length right herringbones,
-- with arbitrary left term (not just generator).
theorem herring_cancellation (a : Term) (m n : Nat)
    (h : freeMul (word a) (word (herring m)) =
      freeMul (word a) (word (herring n))) : m=n := by
  have hr := left_eq_rho a _ _ h
  simpa only [rho_herring] using hr

-- An exact finite conversion schema: one root LD rewrite either direction,
-- or one recursive context rewrite, counted by a Nat-indexed path.
inductive Rewrite : Term → Term → Prop where
  | forward (a b c : Term) :
      Rewrite (.app a (.app b c)) (.app (.app a b) (.app a c))
  | backward (a b c : Term) :
      Rewrite (.app (.app a b) (.app a c)) (.app a (.app b c))
  | left {a b : Term} (c : Term) : Rewrite a b → Rewrite (.app a c) (.app b c)
  | right {a b : Term} (c : Term) : Rewrite a b → Rewrite (.app c a) (.app c b)

theorem rewrite_symm {a b : Term} (h : Rewrite a b) : Rewrite b a := by
  induction h with
  | forward => exact Rewrite.backward _ _ _
  | backward => exact Rewrite.forward _ _ _
  | left c _ ih => exact Rewrite.left c ih
  | right c _ ih => exact Rewrite.right c ih

inductive Steps : Nat → Term → Term → Prop where
  | nil (a : Term) : Steps 0 a a
  | cons {n : Nat} {a b c : Term} : Rewrite a b → Steps n b c → Steps (n+1) a c

theorem steps_append {m n : Nat} {a b c : Term}
    (p : Steps m a b) (q : Steps n b c) : Steps (m+n) a c := by
  induction p with
  | nil a => simpa using q
  | cons h htail ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.cons h (ih q)

theorem steps_symm {m : Nat} {a b : Term} (p : Steps m a b) : Steps m b a := by
  induction p with
  | nil a => exact Steps.nil a
  | cons h htail ih =>
    exact steps_append ih (Steps.cons (rewrite_symm h) (Steps.nil _))

theorem steps_left {m : Nat} {a b : Term} (p : Steps m a b) (c : Term) :
    Steps m (.app a c) (.app b c) := by
  induction p with
  | nil a => exact Steps.nil _
  | cons h htail ih => exact Steps.cons (Rewrite.left c h) ih

theorem steps_right {m : Nat} {a b : Term} (p : Steps m a b) (c : Term) :
    Steps m (.app c a) (.app c b) := by
  induction p with
  | nil a => exact Steps.nil _
  | cons h htail ih => exact Steps.cons (Rewrite.right c h) ih

theorem rewrite_eqv {a b : Term} (h : Rewrite a b) : LDEq a b := by
  induction h with
  | forward => exact LDEq.ld _ _ _
  | backward => exact LDEq.symm (LDEq.ld _ _ _)
  | left c _ ih => exact LDEq.app ih (LDEq.refl c)
  | right c _ ih => exact LDEq.app (LDEq.refl c) ih

theorem steps_eqv {m : Nat} {a b : Term} (h : Steps m a b) : LDEq a b := by
  induction h with
  | nil a => exact LDEq.refl a
  | cons h htail ih => exact LDEq.trans (rewrite_eqv h) ih

theorem eqv_steps {a b : Term} (h : LDEq a b) : ∃ n, Steps n a b := by
  induction h with
  | refl a => exact ⟨0, Steps.nil a⟩
  | symm _ ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n,steps_symm p⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨m,p⟩ := ih1
    obtain ⟨n,q⟩ := ih2
    exact ⟨m+n,steps_append p q⟩
  | app _ _ ih1 ih2 =>
    obtain ⟨m,p⟩ := ih1
    obtain ⟨n,q⟩ := ih2
    exact ⟨m+n,steps_append (steps_left p _) (steps_right q _)⟩
  | ld a b c => exact ⟨1,Steps.cons (Rewrite.forward a b c) (Steps.nil _)⟩

theorem free_eq_iff_finite_steps (a b : Term) :
    word a=word b ↔ ∃ n, Steps n a b := by
  constructor
  · intro h
    exact eqv_steps (Quotient.exact h)
  · rintro ⟨n,p⟩
    exact Quotient.sound (steps_eqv p)

#print axioms free_cancellation_of_order
#print axioms herring_cancellation
#print axioms free_eq_iff_finite_steps
end C1CancellationFragment

