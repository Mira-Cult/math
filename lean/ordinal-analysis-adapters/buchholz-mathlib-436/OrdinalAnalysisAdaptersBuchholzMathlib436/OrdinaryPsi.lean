import OrdinalAnalysisAdaptersBuchholzMathlib436.PrincipalWords
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Independent ordinary-ordinal Buchholz closure, with a fixed finite
collapse alphabet. The construction is on actual Mathlib ordinals,
not on a notation, a program or a proof roster. See Buchholz (1986),
A new system of proof-theoretic ordinal functions, §1. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order Cardinal Set
open scoped Ordinal Cardinal

noncomputable def marker (v : Nat) : Ord :=
  if v=0 then 1 else ω_ (v : Ord)

noncomputable def capacity (v : Nat) : Cardinal.{1} :=
  Cardinal.lift.{1} (ℵ_ (v : Ord))

theorem capacity_infinite (v : Nat) : ℵ₀ ≤ capacity v := by
  unfold capacity
  simp

theorem marker_mono {v w : Nat} (h : v≤w) : marker v ≤ marker w := by
  unfold marker
  by_cases hv : v=0
  · subst v
    by_cases hw : w=0
    · simp [hw]
    · simp [hw]
      exact one_lt_omega0.le.trans (by simpa using (omega_le_omega.mpr (show (0 : Ord) ≤ (w : Ord) from zero_le)))
  · have hw : w≠0 := by omega
    simp only [hv,hw,ite_false]
    exact omega_le_omega.mpr (by exact_mod_cast h)

theorem marker_strict {v w : Nat} (h : v<w) : marker v < marker w := by
  unfold marker
  have hw : w≠0 := by omega
  simp only [hw,ite_false]
  by_cases hv : v=0
  · simp only [hv,ite_true]
    exact one_lt_omega0.trans_le (by simpa using (omega_le_omega.mpr (show (0 : Ord) ≤ (w : Ord) from zero_le)))
  · simp only [hv,ite_false]
    exact omega_lt_omega.mpr (by exact_mod_cast h)

theorem marker_pos (v : Nat) : 0<marker v := by
  cases v with
  | zero => simp [marker]
  | succ v => exact marker_strict (show 0<v+1 by omega) |>.trans' (by simp [marker])

theorem marker_card_le (v : Nat) : #(Set.Iio (marker v))≤capacity v := by
  rw [Ordinal.cardinalMk_Iio]
  cases v with
  | zero => simp [marker,capacity]
  | succ v => simp [marker,capacity,card_omega]

theorem marker_next_card (v : Nat) : capacity v < #(Set.Iio (marker (v+1))) := by
  rw [Ordinal.cardinalMk_Iio]
  unfold marker capacity
  simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,card_omega]
  apply Cardinal.lift_lt.mpr
  apply aleph_lt_aleph.mpr
  exact_mod_cast Nat.lt_succ_self v

noncomputable def leastMissing (S : Set Ord) : Ord := sInf (Sᶜ)

def wordOutputs (S : Set Ord) : Set Ord :=
  {a | ∃ l : List S, NormalWord (l.map Subtype.val) ∧ wordValue (l.map Subtype.val)=a}

noncomputable def collapseOutputs (m : Nat) (a : Ord)
    (prev : ∀ b<a, Nat → Set Ord) (S : Set Ord) : Set Ord :=
  {y | ∃ (x : S) (u : Nat) (h : x.val<a), u≤m ∧ x.val∈prev x.val h u ∧
    y=leastMissing (prev x.val h u)}

noncomputable def stage (m : Nat) (a : Ord)
    (prev : ∀ b<a, Nat → Set Ord) (v : Nat) : Nat → Set Ord
  | 0 => Set.Iio (marker v)
  | n+1 => let S := stage m a prev v n
    S ∪ wordOutputs S ∪ collapseOutputs m a prev S

noncomputable def closure (m : Nat) (a : Ord) (prev : ∀ b<a, Nat → Set Ord)
    (v : Nat) : Set Ord := ⋃ n, stage m a prev v n

noncomputable def C (m : Nat) (a : Ord) : Nat → Set Ord :=
  wellFounded_lt.fix (fun a prev => closure m a prev) a

noncomputable def psi (m v : Nat) (a : Ord) : Ord := leastMissing (C m a v)

theorem C_eq (m : Nat) (a : Ord) (v : Nat) :
    C m a v=closure m a (fun b _ => C m b) v := by
  unfold C
  rw [WellFounded.fix_eq]

theorem stage_step (m v : Nat) (a : Ord) (prev : ∀ b<a, Nat → Set Ord) (n : Nat) :
    stage m a prev v n ⊆ stage m a prev v (n+1) := by
  intro x hx
  exact Or.inl (Or.inl hx)

theorem stage_mono {m v : Nat} {a : Ord} {prev : ∀ b<a, Nat → Set Ord}
    {n k : Nat} (h : n≤k) : stage m a prev v n ⊆ stage m a prev v k := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step h ih => exact ih.trans (stage_step _ _ _ _ _)

theorem stage_zero_mem (m v : Nat) (a : Ord) (prev : ∀ b<a, Nat → Set Ord) (n : Nat) :
    0∈stage m a prev v n :=
  stage_mono (Nat.zero_le n) (marker_pos v)

theorem wordOutputs_card (S : Set Ord) (hs : S.Nonempty) (k : Cardinal.{1})
    (hk : ℵ₀≤k) (hc : #S≤k) : #(wordOutputs S)≤k := by
  let : Nonempty S := hs.to_subtype
  have hsub : wordOutputs S ⊆ Set.range (fun l : List S => wordValue (l.map Subtype.val)) := by
    rintro x ⟨l,_,rfl⟩
    exact ⟨l,rfl⟩
  apply (mk_le_mk_of_subset hsub).trans
  apply mk_range_le.trans
  rw [mk_list_eq_max_mk_aleph0]
  exact max_le hc hk

theorem collapseOutputs_card (m : Nat) (a : Ord) (prev : ∀ b<a, Nat → Set Ord)
    (S : Set Ord) (k : Cardinal.{1}) (hk : ℵ₀≤k) (hc : #S≤k) :
    #(collapseOutputs m a prev S)≤k := by
  let f : S × Nat → Ord := fun x => if h : x.1.val<a then leastMissing (prev x.1.val h x.2) else 0
  have hsub : collapseOutputs m a prev S ⊆ Set.range f := by
    rintro y ⟨x,u,h,_,_,rfl⟩
    exact ⟨(x,u),by simp [f,h]⟩
  apply (mk_le_mk_of_subset hsub).trans
  apply mk_range_le.trans
  rw [mk_prod]
  simp only [Cardinal.lift_uzero, mk_nat, lift_aleph0]
  exact (mul_le_mul' hc hk).trans_eq (mul_eq_self hk)

theorem stage_card (m v : Nat) (a : Ord) (prev : ∀ b<a, Nat → Set Ord) (n : Nat) :
    #(stage m a prev v n)≤capacity v := by
  induction n with
  | zero => exact marker_card_le v
  | succ n ih =>
    let S := stage m a prev v n
    let k := capacity v
    have ki : ℵ₀≤k := capacity_infinite v
    have hword := wordOutputs_card S ⟨0,stage_zero_mem m v a prev n⟩ k ki ih
    have hcollapse := collapseOutputs_card m a prev S k ki ih
    have h1 : #(S ∪ wordOutputs S : Set Ord)≤k :=
      (mk_union_le _ _).trans ((add_le_add ih hword).trans_eq (add_eq_self ki))
    exact (mk_union_le _ _).trans ((add_le_add h1 hcollapse).trans_eq (add_eq_self ki))

theorem C_card (m v : Nat) (a : Ord) : #(C m a v)≤capacity v := by
  rw [C_eq,closure]
  have h := mk_iUnion_le_lift (stage m a (fun b _ => C m b) v)
  simp only [Cardinal.lift_uzero, mk_nat, lift_aleph0] at h
  apply h.trans
  exact (mul_le_mul' (capacity_infinite v) (ciSup_le (stage_card m v a _))).trans_eq
    (mul_eq_self (capacity_infinite v))

theorem missing_below (m v : Nat) (a : Ord) :
    ∃ x<marker (v+1), x∉C m a v := by
  by_contra! h
  have hh : #(Set.Iio (marker (v+1)))≤ #(C m a v) := mk_le_mk_of_subset h
  exact (marker_next_card v).not_ge (hh.trans (C_card m v a))

theorem psi_missing (m v : Nat) (a : Ord) : psi m v a ∉ C m a v := by
  obtain ⟨x,_,h⟩ := missing_below m v a
  exact csInf_mem (s := (C m a v)ᶜ) ⟨x,h⟩

theorem below_psi_mem {m v : Nat} {a x : Ord} (h : x<psi m v a) : x∈C m a v := by
  by_contra hx
  exact h.not_ge (csInf_le' (s := (C m a v)ᶜ) hx)

theorem psi_lt_marker (m v : Nat) (a : Ord) : psi m v a < marker (v+1) := by
  obtain ⟨x,hx,hmissing⟩ := missing_below m v a
  exact (csInf_le' (s := (C m a v)ᶜ) hmissing).trans_lt hx

theorem C_base {m v : Nat} {a x : Ord} (hx : x<marker v) : x∈C m a v := by
  rw [C_eq,closure]
  exact Set.mem_iUnion.mpr ⟨0,hx⟩

theorem marker_le_psi (m v : Nat) (a : Ord) : marker v≤psi m v a := by
  by_contra! h
  exact psi_missing m v a (C_base h)

theorem C_zero (m v : Nat) (a : Ord) : 0∈C m a v := C_base (marker_pos v)

#print axioms C_card
#print axioms psi_missing
#print axioms psi_lt_marker
end ClassicalBuchholz
