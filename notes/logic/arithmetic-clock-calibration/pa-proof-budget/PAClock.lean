import PABound
import Anchor

/-!
Single fresh-predicate TI proofs into one finite physical clock block
or its prompt projection. This optional client uses public E0 for the
intermediate size. All conclusions are existential comparisons between
labels, not a numerical replay of one transcript or a program for
computing the map.
-/
set_option autoImplicit false
open Aperture Aperture.Arrow.Pure BeeperPA.Ordinal

namespace PALogic.Spec.PA.Unary

variable {E : Edge} {ρ : Env} {e : PA.Form}

/-- The same finite guard works in both modes. For the forward direction
we require only that e contains the intended edges; no converse, no PR
assumption on E, and no well-ordering hypothesis. -/
theorem onClock (h : Derives (TI e)) (d : Directed E e ρ) :
    ∃ n, ∀ full : Bool, ∃ k : Nat → Nat,
      (∀ x, KB.valid (block (n+6) full) (KB.unpack (k x))) ∧
      (∀ y x, E y x = true →
        (KB.order (block (n+6) full)).lt (k y) (k x)) := by
  obtain ⟨n,f,within,down⟩ := bounded h d
  refine ⟨n,fun full => ?_⟩
  obtain ⟨u,ok,cmp⟩ := Anchor.concrete (n+2) full
  have room (x : Nat) : f x ≤ E0.tau (n+4) :=
    E0.le_iff_lt_or_eq.mpr (.inl (within x))
  exact ⟨fun x => u (f x),fun x => ok (f x) (room x),
    fun y x p => (cmp (f y) (f x) (room y) (room x)).mpr (down y x p)⟩

/-- On a linear presentation the map is injective and reflects order as
well. Both ranges consist entirely of valid histories, never the invalid
prefix of the totalized KB comparison. -/
theorem intoClock (h : Derives (TI e)) (d : Directed E e ρ)
    (trich : ∀ y x, y = x ∨ E y x = true ∨ E x y = true) :
    ∃ n, ∀ full : Bool, ∃ k : Nat → Nat,
      (∀ x, KB.valid (block (n+6) full) (KB.unpack (k x))) ∧
      (∀ y x, k y = k x → y = x) ∧
      (∀ y x, (KB.order (block (n+6) full)).lt (k y) (k x) ↔ E y x = true) := by
  obtain ⟨n,hk⟩ := onClock h d
  refine ⟨n,fun full => ?_⟩
  obtain ⟨k,ok,down⟩ := hk full
  let K := KB.order (block (n+6) full)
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

/-- Each actual answer from a live prefix lowers the KB label, even
when this answer is the first failed edge. Every failed input shares
one terminal label. These valid histories need not extend one another. -/
theorem onAnswers (h : Derives (TI e)) (d : Directed E e ρ) :
    ∃ n, ∀ full : Bool, ∃ k : List Nat → Nat,
      (∀ w, KB.valid (block (n+6) full) (KB.unpack (k w))) ∧
      (∀ w, Live E w → ∀ i, (KB.order (block (n+6) full)).lt (k (w++[i])) (k w)) ∧
      (∀ v w, ¬ Live E v → ¬ Live E w → k v = k w) := by
  obtain ⟨n,f,within,down,out⟩ := prices h d
  refine ⟨n,fun full => ?_⟩
  obtain ⟨u,ok,cmp⟩ := Anchor.concrete (n+2) full
  have room (w : List Nat) : f w ≤ E0.tau (n+4) :=
    E0.le_iff_lt_or_eq.mpr (.inl (within w))
  exact ⟨fun w => u (f w),fun w => ok (f w) (room w),
    fun w p i => (cmp (f (w++[i])) (f w) (room _) (room w)).mpr (down w p i),
    fun v w a b => congrArg u ((out v a).trans (out w b).symm)⟩

#print axioms onAnswers
#print axioms onClock
#print axioms intoClock
end PALogic.Spec.PA.Unary
