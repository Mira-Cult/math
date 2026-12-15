module

public import Ideal.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Tactic.Choose

/-! # Positive paths in finitely branching reservoir systems

Two uses of the hereditary Ramsey hypothesis suffice. The first makes a
positive set decide every reachable option modulo finite sets. The second
spaces its points far enough apart to play the chosen options in order.
-/

@[expose] public section

open Set

namespace TallIdeal

namespace Path

variable {I : Set (Set ℕ)}

/-- All sufficiently late points of H belong to A. -/
def TailIn (H A : Set ℕ) : Prop :=
  ∃ k : ℕ, ∀ p ∈ H, k ≤ p → p ∈ A

/-- The nondecreasing color in the lexicographic order on membership vectors. -/
def LexLE (B : ℕ → Set ℕ) (p q : ℕ) : Prop :=
  ∀ i : ℕ, (∀ j < i, p ∈ B j ↔ q ∈ B j) → p ∈ B i → q ∈ B i

/-- A bit that propagates forward eventually stabilizes. -/
lemma stabilize {H A : Set ℕ} (k : ℕ)
    (mono : ∀ p ∈ H, k ≤ p → ∀ q ∈ H, p < q → p ∈ A → q ∈ A) :
    TailIn H A ∨ TailIn H Aᶜ := by
  by_cases h : ∃ p ∈ H, k ≤ p ∧ p ∈ A
  · obtain ⟨p, hp, hkp, hA⟩ := h
    exact Or.inl ⟨p+1, fun q hq hpq => mono p hp hkp q hq hpq hA⟩
  · exact Or.inr ⟨k, fun p hp hkp hA => h ⟨p, hp, hkp, hA⟩⟩

/-- If the earlier bits agree, the decreasing color propagates nonmembership. -/
lemma reverseStep {B : ℕ → Set ℕ} {p q i : ℕ} (h : ¬ LexLE B p q)
    (e : ∀ j < i, p ∈ B j ↔ q ∈ B j) (hp : p ∉ B i) : q ∉ B i := by
  intro hq
  apply h
  intro j hj hpj
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact (e j hji).mp hpj
  · exact (hp hpj).elim
  · exact (hp ((hj i hij).mpr hq)).elim

/-- Homogeneity for lexicographic comparison decides one more bit at each step. -/
lemma lexDecides {B : ℕ → Set ℕ} {H : Set ℕ} (b : Bool)
    (hom : ∀ p ∈ H, ∀ q ∈ H, p < q → (LexLE B p q ↔ b = true)) :
    ∀ i : ℕ, TailIn H (B i) ∨ TailIn H (B i)ᶜ := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev : ∀ j < i, ∃ k : ℕ, ∀ p ∈ H, k ≤ p → ∀ q ∈ H, k ≤ q →
        (p ∈ B j ↔ q ∈ B j) := by
      intro j hj
      rcases ih j hj with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, fun p hp ep q hq eq =>
          iff_of_true (hk p hp ep) (hk q hq eq)⟩
      · exact ⟨k, fun p hp ep q hq eq =>
          iff_of_false (hk p hp ep) (hk q hq eq)⟩
    choose! f hf using prev
    obtain ⟨k, hk⟩ := ((finite_Iio i).image f).bddAbove
    have agree : ∀ p ∈ H, k ≤ p → ∀ q ∈ H, p < q →
        ∀ j < i, p ∈ B j ↔ q ∈ B j := by
      intro p hp hkp q hq hpq j hj
      have hfp : f j ≤ p := (hk (mem_image_of_mem f (show j ∈ Iio i from hj))).trans hkp
      exact hf j hj p hp hfp q hq (hfp.trans hpq.le)
    cases b with
    | true =>
      apply stabilize k
      intro p hp hkp q hq hpq
      exact (hom p hp q hq hpq).mpr rfl i (agree p hp hkp q hq hpq)
    | false =>
      have st : TailIn H (B i)ᶜ ∨ TailIn H ((B i)ᶜ)ᶜ := by
        apply stabilize k
        intro p hp hkp q hq hpq
        have h : ¬ LexLE B p q := fun he => Bool.false_ne_true ((hom p hp q hq hpq).mp he)
        exact reverseStep h (agree p hp hkp q hq hpq)
      rw [compl_compl] at st
      exact st.symm

/-- Decide a prescribed countable family on a single positive set. -/
lemma decideFamily (hI : Law I) (hRam : Ramsey I)
    (C : Set (Set ℕ)) (hC : C.Countable) :
    ∃ H : Set ℕ, H ∉ I ∧ ∀ A ∈ C, TailIn H A ∨ TailIn H Aᶜ := by
  classical
  obtain ⟨B, hB⟩ := countable_iff_exists_subset_range.mp hC
  obtain ⟨H, _, hH, b, hom⟩ :=
    hRam univ hI.proper (fun p q => decide (LexLE B p q))
  refine ⟨H, hH, ?_⟩
  intro A hA
  obtain ⟨i, rfl⟩ := hB hA
  apply lexDecides b _ i
  intro p hp q hq hpq
  have eq : decide (LexLE B p q) = b := hom p hp q hq hpq
  rw [← eq, decide_eq_true_iff]

/-- Positive sets remain positive when an initial segment is discarded. -/
lemma trim (hI : Law I) {H : Set ℕ} (hH : H ∉ I) (k : ℕ) :
    H ∩ Ici k ∉ I := by
  intro h
  apply hH
  refine hI.lower ?_ (hI.union h (hI.finite (finite_Iio k)))
  intro p hp
  rcases le_or_gt k p with hkp | hpk
  · exact Or.inl ⟨hp, hkp⟩
  · exact Or.inr hpk

/-- A positive set deciding the members of a finite cover modulo the ideal
must eventually lie in at least one of them. -/
lemma goodOption (hI : Law I) {H R : Set ℕ} (hH : H ∉ I) (hR : TailIn H R)
    {F : Set (Set ℕ)} (hF : F.Finite) (hc : R \ ⋃₀ F ∈ I)
    (hd : ∀ A ∈ F, TailIn H A ∨ TailIn H Aᶜ) :
    ∃ A ∈ F, TailIn H A := by
  by_contra h
  have allOut : ∀ A ∈ F, ∃ n : ℕ, ∀ p ∈ H, n ≤ p → p ∉ A :=
    fun A hA => (hd A hA).resolve_left (fun ha => h ⟨A, hA, ha⟩)
  choose! f hf using allOut
  obtain ⟨k, hk⟩ := (hF.image f).bddAbove
  obtain ⟨n, hn⟩ := hR
  apply trim hI hH (max k n)
  refine hI.lower ?_ hc
  rintro p ⟨hp, hkp⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (mem_Ici.mp hkp)
  refine ⟨hn p hp h₂, ?_⟩
  intro hu
  obtain ⟨A, hA, hpA⟩ := mem_sUnion.mp hu
  exact hf A hA p hp ((hk (mem_image_of_mem f hA)).trans h₁) hpA

/-- A second coloring spaces successive choices far enough apart. The
increasing enumeration has positive range, even after an initial cutoff. -/
lemma spaced (hI : Law I) (hRam : Ramsey I) {H : Set ℕ} (hH : H ∉ I)
    (k : ℕ) (g : ℕ → ℕ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ range a ∉ I ∧ (∀ n, a n ∈ H) ∧
      k ≤ a 0 ∧ ∀ n, g (a n) ≤ a (n+1) := by
  obtain ⟨Y, hY, hpos, b, hom⟩ :=
    hRam (H ∩ Ici k) (trim hI hH k) (fun p q => decide (g p ≤ q))
  have hi : Y.Infinite := fun hf => hpos (hI.finite hf)
  have hb : b = true := by
    obtain ⟨p, hp⟩ := hi.nonempty
    obtain ⟨q, hq, lt⟩ := hi.exists_gt (max p (g p))
    obtain ⟨hpq, hgq⟩ := max_lt_iff.mp lt
    exact (hom p hp q hq hpq).symm.trans (decide_eq_true hgq.le)
  let a := Nat.nth (fun p => p ∈ Y)
  have hmono : StrictMono a := Nat.nth_strictMono hi
  have hmem : ∀ n, a n ∈ Y := Nat.nth_mem_of_infinite hi
  have hrange : range a = Y := Nat.range_nth_of_infinite hi
  refine ⟨a, hmono, by rwa [hrange], fun n => (hY (hmem n)).1, (hY (hmem 0)).2, ?_⟩
  intro n
  exact of_decide_eq_true ((hom _ (hmem n) _ (hmem (n+1))
    (hmono (Nat.lt_succ_self n))).trans hb)

variable {S : Type*} (F : S → Set (Set ℕ)) (go : S → Set ℕ → ℕ → S) (root : S)

/-- An overestimate of states reachable using outputs below the given bound.
At stage n we may skip n or take a transition with output n. We include even
the default transitions for options whose reservoir does not contain n. -/
def reach : ℕ → Set S
  | 0 => {root}
  | n+1 => reach n ∪ ⋃ b ∈ reach n, (fun A => go b A n) '' F b

lemma reachMono : Monotone (reach F go root) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [reach]
  exact subset_union_left

lemma reachFinite (hF : ∀ b, (F b).Finite) (n : ℕ) :
    (reach F go root n).Finite := by
  induction n with
  | zero => exact finite_singleton root
  | succ n ih =>
    rw [reach]
    exact ih.union (ih.biUnion (fun b _ => (hF b).image _))

lemma reachNext {n : ℕ} {b : S} {A : Set ℕ}
    (hb : b ∈ reach F go root n) (hA : A ∈ F b) :
    go b A n ∈ reach F go root (n+1) := by
  rw [reach]
  exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, mem_image_of_mem _ hA⟩)

end Path

open Path in
/-- Given a finite cover modulo I at each state, suppose one can output any
point of any offered set and continue with its strict upper tail as reservoir.
Then there is a path from the given root with strictly increasing outputs and
positive range. No countability hypothesis on the space of states is needed. -/
theorem positivePath {I : Set (Set ℕ)} (hI : Law I) (hRam : Ramsey I)
    {S : Type*} (R : S → Set ℕ) (Step : S → ℕ → S → Prop)
    (root : S) (hroot : R root = univ)
    (hcover : ∀ b, ∃ F : Set (Set ℕ), F.Finite ∧ R b \ ⋃₀ F ∈ I ∧
      ∀ A ∈ F, ∀ a ∈ A, ∃ c, Step b a c ∧ R c = A ∩ Ioi a) :
    ∃ (b : ℕ → S) (a : ℕ → ℕ), b 0 = root ∧ StrictMono a ∧ range a ∉ I ∧
      ∀ n, Step (b n) (a n) (b (n+1)) := by
  choose F hF hc ht using hcover
  choose! go hstep hres using ht
  -- Decide all the options on the countable union of the finite levels.
  let T := reach F go root
  have hfin : ∀ n, (T n).Finite := reachFinite F go root hF
  have hmono : Monotone T := reachMono F go root
  let C : Set (Set ℕ) := ⋃ n, ⋃ b ∈ T n, F b
  have hC : C.Countable :=
    countable_iUnion fun n => ((hfin n).biUnion (fun b _ => hF b)).countable
  obtain ⟨H, hH, hd⟩ := decideFamily hI hRam C hC
  -- Fix one of the options containing a tail of H at each relevant state.
  have good : ∀ b, (∃ n, b ∈ T n) → TailIn H (R b) → ∃ A ∈ F b, TailIn H A := by
    rintro b ⟨n, hb⟩ hR
    apply goodOption hI hH hR (hF b) (hc b)
    exact fun A hA => hd A (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨b, hb, hA⟩⟩)
  choose! opt hop cut hcut using good
  -- Bound every cutoff at level p+1 in order to choose the point after p.
  have bounds : ∀ p : ℕ, ∃ m, ∀ b ∈ T (p+1), cut b ≤ m := by
    intro p
    obtain ⟨m, hm⟩ := ((hfin (p+1)).image cut).bddAbove
    exact ⟨m, fun b hb => hm (mem_image_of_mem cut hb)⟩
  choose g hg using bounds
  obtain ⟨a, ha, hpos, hmem, hzero, hgap⟩ := spaced hI hRam hH (cut root) g
  let b : ℕ → S := Nat.rec root (fun n s => go s (opt s) (a n))
  have next (n : ℕ) : b (n+1) = go (b n) (opt (b n)) (a n) := rfl
  have inv : ∀ n, b n ∈ T (a n) ∧ TailIn H (R (b n)) ∧ cut (b n) ≤ a n := by
    intro n
    induction n with
    | zero =>
      have hr : root ∈ T 0 := mem_singleton root
      refine ⟨hmono (Nat.zero_le (a 0)) hr, ?_, hzero⟩
      change TailIn H (R root)
      rw [hroot]
      exact ⟨0, fun _ _ _ => mem_univ _⟩
    | succ n ih =>
      obtain ⟨hb, htail, hle⟩ := ih
      have hr : ∃ k, b n ∈ T k := ⟨_, hb⟩
      have ho := hop (b n) hr htail
      have hnow := hcut (b n) hr htail (a n) (hmem n) hle
      have hn : b (n+1) ∈ T (a n+1) := reachNext F go root hb ho
      refine ⟨hmono (Nat.succ_le_of_lt (ha (Nat.lt_succ_self n))) hn, ?_,
        (hg (a n) _ hn).trans (hgap n)⟩
      rw [next, hres _ _ ho _ hnow]
      refine ⟨a n + 1, ?_⟩
      intro p hp hnp
      exact ⟨hcut (b n) hr htail p hp (hle.trans (Nat.le_of_succ_le hnp)), hnp⟩
  refine ⟨b, a, rfl, ha, hpos, ?_⟩
  intro n
  obtain ⟨hb, htail, hle⟩ := inv n
  have hr : ∃ k, b n ∈ T k := ⟨_, hb⟩
  exact hstep _ _ (hop _ hr htail) _ (hcut _ hr htail _ (hmem n) hle)

end TallIdeal
