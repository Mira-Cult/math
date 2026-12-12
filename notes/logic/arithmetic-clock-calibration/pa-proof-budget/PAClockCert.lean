import PAFence
import Anchor

/-!
A finite proof fixes the guard before the first answer. The labels exist
by classical comparison; this is not an algorithm for computing them.
-/
set_option autoImplicit false
open Aperture Aperture.Arrow.Pure BeeperPA.Ordinal

namespace PALogic.Spec.PA.Unary

variable {E : Edge} {ρ : Env} {e : PA.Form}

/-- Depends only on the finite source certificate, not the stream,
comparison oracle, assignment, proof of coverage, or projection. -/
def guardOf (p : Cert (TI e)) : Nat := allowance p + 6

/-- Same guard for positions and responses, using the very same
Cantor-to-KB embedding. The labels need not be nested histories. -/
theorem clocksOf (p : Cert (TI e)) (d : Directed E e ρ) (full : Bool) :
    ∃ k : Nat → Nat, ∃ a : List Nat → Nat,
      (∀ x, KB.valid (block (guardOf p) full) (KB.unpack (k x))) ∧
      (∀ y x, E y x = true →
        (KB.order (block (guardOf p) full)).lt (k y) (k x)) ∧
      (∀ w, KB.valid (block (guardOf p) full) (KB.unpack (a w))) ∧
      (∀ w, Live E w → ∀ i,
        (KB.order (block (guardOf p) full)).lt (a (w++[i])) (a w)) ∧
      (∀ v w, ¬ Live E v → ¬ Live E w → a v = a w) := by
  obtain ⟨f,within,down⟩ := boundedOf p d
  obtain ⟨g,small,spend,out⟩ := pricesOf p d
  obtain ⟨u,ok,cmp⟩ := Anchor.concrete (allowance p + 2) full
  have room (x : Nat) : f x ≤ E0.tau (allowance p + 4) :=
    E0.le_iff_lt_or_eq.mpr (.inl (within x))
  have cap (w : List Nat) : g w ≤ E0.tau (allowance p + 4) :=
    E0.le_iff_lt_or_eq.mpr (.inl (small w))
  exact ⟨fun x => u (f x),fun w => u (g w),fun x => ok (f x) (room x),
    fun y x h => (cmp (f y) (f x) (room y) (room x)).mpr (down y x h),
    fun w => ok (g w) (cap w),
    fun w h i => (cmp (g (w++[i])) (g w) (cap _) (cap w)).mpr (spend w h i),
    fun v w a b => congrArg u ((out v a).trans (out w b).symm)⟩

/-- Trichotomy makes the position map an order embedding: no separate
well-order assumption or source proof of comparison laws is needed. -/
theorem embeddingOf (p : Cert (TI e)) (d : Directed E e ρ)
    (trich : ∀ y x, y = x ∨ E y x = true ∨ E x y = true) (full : Bool) :
    ∃ k : Nat → Nat,
      (∀ x, KB.valid (block (guardOf p) full) (KB.unpack (k x))) ∧
      (∀ y x, k y = k x → y = x) ∧
      (∀ y x, (KB.order (block (guardOf p) full)).lt (k y) (k x) ↔ E y x = true) := by
  obtain ⟨k,_,ok,down,_⟩ := clocksOf p d full
  let K := KB.order (block (guardOf p) full)
  refine ⟨k,ok,?_,fun y x => ⟨?_,down y x⟩⟩
  · intro y x same
    rcases trich y x with q|q|q
    · exact q
    · have l := down y x q
      rw [same] at l
      exact (K.irrefl _ l).elim
    · have l := down x y q
      rw [same] at l
      exact (K.irrefl _ l).elim
  · intro r
    rcases trich y x with q|q|q
    · subst y
      exact (K.irrefl _ r).elim
    · exact q
    · exact (K.irrefl _ (K.trans r (down x y q))).elim

#print axioms guardOf
#print axioms clocksOf
#print axioms embeddingOf
end PALogic.Spec.PA.Unary

set_option autoImplicit false
open Aperture Aperture.Arrow.Pure BeeperPA.Ordinal
namespace PALogic.Spec.PA.Unary

theorem noAllBlocks {E : Edge} {e : PA.Form} {ρ : Env}
    (d : Directed E e ρ) (full : Bool)
    (h : ∀ n, ∃ f : Nat → Nat, ∀ y x,
      KB.valid (block n full) (KB.unpack y) →
      KB.valid (block n full) (KB.unpack x) →
      (KB.order (block n full)).lt y x → E (f y) (f x) = true) :
    ¬ Derives (TI e) := by
  intro proof
  obtain ⟨p⟩ := certificate.mpr proof
  obtain ⟨f,t⟩ := h (guardOf p)
  obtain ⟨u,ok,cmp⟩ := Anchor.concrete (allowance p + 2) full
  apply excludes p d
  refine ⟨fun x => f (u x),fun a b ab hb => ?_⟩
  have ha : a ≤ E0.tau (allowance p + 4) := by
    rcases E0.le_iff_lt_or_eq.mp hb with z|z
    · exact E0.le_iff_lt_or_eq.mpr (.inl (E0.lt_trans ab z))
    · rw [←z]; exact E0.le_iff_lt_or_eq.mpr (.inl ab)
  exact t _ _ (ok a ha) (ok b hb) ((cmp a b ha hb).mpr ab)

#print axioms noAllBlocks
end PALogic.Spec.PA.Unary
