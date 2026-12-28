import LaverTools.FiniteLD.Canonical

/-! A finite presentation of a descending left-distributive orbit.
We assume no finite bound and no pre-indexed trace table. -/
set_option autoImplicit false

open LaverTools.FiniteLD
open LaverTools.FiniteLD.Doubling

namespace LaverCopy.Trace

universe u
variable {X : Type u}

/-- Index zero is the generator, i.e. the first positive label. -/
def left (mul : X → X → X) (j : X) : Nat → X
  | 0 => j
  | i+1 => mul (left mul j i) j

def Hit (mul : X → X → X) (j I : X) (n : Nat) : Prop :=
  left mul j n = I ∧ ∀ i, i < n → left mul j i ≠ I

variable {mul : X → X → X} {j I : X} {n : Nat}

theorem firstHit (r : X → X → Prop) (wf : WellFounded r)
    (drop : ∀ x, x ≠ I → r (mul x j) x) :
    ∃ n, Hit mul j I n := by
  have find : ∀ x i, left mul j i = x →
      ∃ n, i ≤ n ∧ left mul j n = I ∧ ∀ k, i ≤ k → k < n → left mul j k ≠ I := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro i eq
      by_cases hi : left mul j i = I
      · exact ⟨i, Nat.le_refl _, hi, fun _ lo lt => False.elim (Nat.not_le_of_gt lt lo)⟩
      have ne : x ≠ I := eq ▸ hi
      have step : left mul j (i+1) = mul x j := by rw [left,eq]
      obtain ⟨n,le,hit,early⟩ := ih _ (drop x ne) _ step
      refine ⟨n,Nat.le_trans (Nat.le_succ _) le,hit,?_⟩
      intro k lo lt
      rcases Nat.eq_or_lt_of_le lo with h|h
      · subst k; exact hi
      · exact early _ h lt
  obtain ⟨n,_,hit,early⟩ := find j 0 rfl
  exact ⟨n,hit,fun i lt => early i (Nat.zero_le _) lt⟩

theorem left_shift {i k : Nat} (h : left mul j i = left mul j k) (d : Nat) :
    left mul j (i+d) = left mul j (k+d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Nat.add_succ, Nat.add_succ, left,left,ih]

theorem Hit.separate (H : Hit mul j I n) {i k : Nat} (lt : i < k) (le : k ≤ n) :
    left mul j i ≠ left mul j k := by
  intro eq
  have same := left_shift eq (n-k)
  rw [Nat.add_sub_of_le le,H.1] at same
  exact H.2 _ (by omega : i+(n-k)<n) same

theorem Hit.inj (H : Hit mul j I n) {i k : Nat} (hi : i ≤ n) (hk : k ≤ n)
    (same : left mul j i = left mul j k) : i = k := by
  rcases Nat.lt_trichotomy i k with lt|eq|gt
  · exact False.elim (H.separate lt hk same)
  · exact eq
  · exact False.elim (H.separate gt hi same.symm)

/-- Upper-tail closure. In a proper left row each column points strictly
to its right (top included). The only new row inspected in the column
step is already in the descending-row induction, or is the terminal. -/
theorem Hit.row (H : Hit mul j I n) (ident : ∀ x, mul I x = x)
    (ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z))
    {i : Nat} (lt : i < n) (b : Nat) (hb : b ≤ n) :
    ∃ c, i < c ∧ c ≤ n ∧ mul (left mul j i) (left mul j b) = left mul j c := by
  suffices all : ∀ d i, i < n → n-i = d → ∀ b, b ≤ n →
      ∃ c, i < c ∧ c ≤ n ∧ mul (left mul j i) (left mul j b) = left mul j c from
    all _ i lt rfl b hb
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a ha gap q
    induction q with
    | zero =>
      intro _
      exact ⟨a+1,Nat.lt_succ_self _,ha,rfl⟩
    | succ q inner =>
      intro hq
      obtain ⟨c,ac,cn,eq⟩ := inner (by omega)
      change ∃ z, a < z ∧ z ≤ n ∧ mul (left mul j a) (mul (left mul j q) j) = left mul j z
      rw [ld,eq]
      rcases Nat.eq_or_lt_of_le cn with en|ln
      · rw [en, H.1,ident]
        exact ⟨a+1,Nat.lt_succ_self _,ha,rfl⟩
      · obtain ⟨z,cz,zn,e⟩ := ih (n-c) (by omega) c ln rfl (a+1) ha
        exact ⟨z,Nat.lt_trans ac cz,zn,e⟩

def indexed (mul : X → X → X) (j : X) (n : Nat) (a : Rank n) :=
  left mul j a.val

theorem Hit.indexed_inj (H : Hit mul j I n) :
    Function.Injective (indexed mul j n) := by
  intro a b heq
  exact Fin.ext (H.inj (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) heq)

theorem Hit.closed (H : Hit mul j I n) (ident : ∀ x, mul I x = x)
    (ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z))
    (a b : Rank n) :
    ∃ c : Rank n, mul (indexed mul j n a) (indexed mul j n b) = indexed mul j n c := by
  by_cases h : a.val < n
  · obtain ⟨c,_,cn,eq⟩ := H.row ident ld h b.val (Nat.le_of_lt_succ b.isLt)
    exact ⟨⟨c,Nat.lt_succ_of_le cn⟩,eq⟩
  · refine ⟨b,?_⟩
    have eq : a.val = n := by have q := a.isLt; omega
    unfold indexed
    rw [eq,H.1,ident]

theorem Hit.table (H : Hit mul j I n) (ident : ∀ x, mul I x = x)
    (ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z)) :
    ∃ op : Rank n → Rank n → Rank n, LaverTools.FiniteLD.Laws op ∧
      ∀ a b, indexed mul j n (op a b) = mul (indexed mul j n a) (indexed mul j n b) := by
  let op := fun a b => Classical.choose (H.closed ident ld a b)
  have hom : ∀ a b, indexed mul j n (op a b) = mul (indexed mul j n a) (indexed mul j n b) :=
    fun a b => (Classical.choose_spec (H.closed ident ld a b)).symm
  refine ⟨op, ⟨?_,?_⟩,hom⟩
  · intro a
    apply H.indexed_inj
    rw [hom]
    change mul (left mul j a.val) j = left mul j (cycle a).val
    unfold cycle
    split
    · rfl
    · have eq : a.val=n := by have h := a.isLt; omega
      rw [eq,H.1,ident]
      rfl
  · intro a b c
    apply H.indexed_inj
    rw [hom,hom,ld,hom,hom,hom]

/-- The orbit with its first return included is a canonical table. -/
theorem Hit.classify (H : Hit mul j I n) (ident : ∀ x, mul I x = x)
    (ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z)) :
    ∃ e, n+1 = 2^e ∧ ∃ f : Rank (canonicalRank e) → X,
      Function.Injective f ∧ f (first (canonicalRank e)) = j ∧
      f (top (canonicalRank e)) = I ∧
      ∀ a b, f (canonical e a b) = mul (f a) (f b) := by
  obtain ⟨op, laws, hom⟩ := H.table ident ld
  obtain ⟨e,sz⟩ := dyadic_necessary n op laws
  have eq : n = canonicalRank e := Nat.succ.inj (sz.trans (canonical_size e).symm)
  subst n
  refine ⟨e,sz,indexed mul j _,H.indexed_inj,rfl,H.1,?_⟩
  intro a b
  rw [unique_pointwise (canonical_laws e) laws,hom]

/-- No finiteness or eventual-period premise is needed; a well-founded
drop only on right extension by the generator suffices. -/
theorem classify (r : X → X → Prop) (wf : WellFounded r)
    (drop : ∀ x, x ≠ I → r (mul x j) x) (ident : ∀ x, mul I x = x)
    (ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z)) :
    ∃ e, ∃ f : Rank (canonicalRank e) → X,
      Function.Injective f ∧ f (first (canonicalRank e)) = j ∧
      f (top (canonicalRank e)) = I ∧
      ∀ a b, f (canonical e a b) = mul (f a) (f b) := by
  obtain ⟨_,H⟩ := firstHit r wf drop
  obtain ⟨e,_,q⟩ := H.classify ident ld
  exact ⟨e,q⟩

#check classify
#print axioms firstHit
#print axioms Hit.row
#print axioms classify

end LaverCopy.Trace
