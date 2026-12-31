import OrdinalAnalysisAdaptersBuchholzMathlib436.Horizon

/-! Enlarging the finite collapse alphabet does not alter a lower
epsilon horizon. This is an independent ordinal closure theorem,
not a syntactic reindexing. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order Set
open scoped Ordinal

theorem marker_limit {m : Nat} (hm : 0<m) : IsSuccLimit (marker m) := by
  rw [marker,ite_eq_right (Nat.ne_of_gt hm)]
  exact Cardinal.isSuccLimit_omega _

theorem horizon_below_next (m : Nat) :
    horizon m < marker (m+1) := by
  have h := (marker_limit (show 0<m+1 by omega)).succ_lt (marker_strict (Nat.lt_succ_self m))
  rw [succ_eq_add_one] at h
  unfold horizon
  conv_rhs => rw [marker,ite_eq_right (by omega : m+1≠0)]
  apply epsilon_lt_omega_of_lt_omega (by exact_mod_cast (show m+1≠0 by omega))
  simpa [marker,show m+1≠0 by omega] using h

theorem psi_lt_horizon {m v : Nat} (hm : 0<m) (hvm : v≤m) {a : Ord}
    (h : v<m ∨ a<horizon m) : psi m v a<horizon m := by
  by_cases hv : v<m
  · exact (psi_lt_marker m v a).trans_le
      ((marker_mono (show v+1≤m by omega)).trans (marker_lt_horizon hm).le)
  · have eq : v=m := by omega
    subst v
    have ha := h.resolve_left (lt_irrefl m)
    rw [top_psi hm ha]
    exact topValue_lt_horizon hm ha

/-- All low closure memberships, and all ψ outputs strictly within the
lower horizon, are stable under extending the finite alphabet. -/
theorem alphabet_stable {m M : Nat} (hm : 0<m) (hM : m≤M) (a : Ord) (ha : a≤horizon m) :
    (∀ v≤m, ∀ y<horizon m, y∈C m a v ↔ y∈C M a v) ∧
    (∀ v≤m, v<m ∨ a<horizon m → psi m v a=psi M v a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have prior (x : Ord) (hx : x<a) := ih x hx (hx.le.trans ha)
    have memStable (v : Nat) (hv : v≤m) (y : Ord) (hy : y<horizon m) :
        y∈C m a v ↔ y∈C M a v := by
      constructor
      · intro h
        obtain ⟨n,hn⟩ := mem_C_iff.mp h
        clear h
        induction n generalizing y with
        | zero => exact C_base hn
        | succ n ni =>
          rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,hu,he,rfl⟩
          · exact ni _ hy hn
          · apply C_word hl
            intro p hp
            obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
            exact ni _ ((component_le_value hp).trans_lt hy) q.property
          · have hxH := hx.trans_le ha
            have hp := prior x.val hx
            have hxC : x.val∈C M a v := ni _ hxH x.property
            have he' : x.val∈C M x.val u := (hp.1 u hu x.val hxH).1 he
            have heq := hp.2 u hu (Or.inr hxH)
            change psi m u x.val∈C M a v
            rw [heq]
            exact C_collapse (hu.trans hM) hx hxC he'
      · intro h
        obtain ⟨n,hn⟩ := mem_C_iff.mp h
        clear h
        induction n generalizing y with
        | zero => exact C_base hn
        | succ n ni =>
          rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,hu,he,rfl⟩
          · exact ni _ hy hn
          · apply C_word hl
            intro p hp
            obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
            exact ni _ ((component_le_value hp).trans_lt hy) q.property
          · have hum : u≤m := by
              by_contra! hgt
              have hlow : horizon m≤psi M u x.val :=
                (horizon_below_next m).le.trans
                  ((marker_mono (show m+1≤u by omega)).trans (marker_le_psi M u x.val))
              exact hy.not_ge hlow
            have hxH := hx.trans_le ha
            have hp := prior x.val hx
            have hxC : x.val∈C m a v := ni _ hxH x.property
            have he' : x.val∈C m x.val u := (hp.1 u hum x.val hxH).2 he
            have heq := hp.2 u hum (Or.inr hxH)
            change psi M u x.val∈C m a v
            rw [←heq]
            exact C_collapse hum hx hxC he'
    refine ⟨memStable,?_⟩
    intro v hv h
    have hp := psi_lt_horizon hm hv h
    have hmiss : psi m v a∉C M a v :=
      fun h => psi_missing m v a ((memStable v hv _ hp).2 h)
    apply le_antisymm
    · by_contra! hlt
      have hC := below_psi_mem hlt
      exact psi_missing M v a ((memStable v hv _ (hlt.trans hp)).1 hC)
    · exact csInf_le' (s := (C M a v)ᶜ) hmiss

theorem benchmark_alphabet_stable {m M : Nat} (hm : 0<m) (hM : m≤M) :
    psi m 0 (horizon m)=psi M 0 (horizon m) :=
  (alphabet_stable hm hM (horizon m) le_rfl).2 0 (Nat.zero_le m) (Or.inl hm)

#print axioms alphabet_stable
#print axioms benchmark_alphabet_stable
end ClassicalBuchholz
