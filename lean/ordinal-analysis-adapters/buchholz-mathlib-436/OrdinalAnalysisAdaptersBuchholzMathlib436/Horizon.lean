import OrdinalAnalysisAdaptersBuchholzMathlib436.OrdinaryPsiLaws

/-! Exact highest-index collapse and the first epsilon-number horizon
above the largest uncountable marker. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order Set
open scoped Ordinal

noncomputable def horizon (m : Nat) : Ord := ε_ (marker m+1)
noncomputable def topValue (m : Nat) (a : Ord) : Ord := ω ^ (marker m+a)

theorem marker_epsilon {m : Nat} (hm : 0<m) : ε_ (marker m)=marker m := by
  rw [marker,ite_eq_right (Nat.ne_of_gt hm)]
  apply le_antisymm
  · apply ((isNormal_veblen 1).le_iff_forall_le (Cardinal.isSuccLimit_omega _)).2
    intro a ha
    exact (epsilon_lt_omega_of_lt_omega (by exact_mod_cast Nat.ne_of_gt hm) ha).le
  · exact right_le_veblen _ _

theorem marker_opow {m : Nat} (hm : 0<m) : ω ^ marker m=marker m := by
  calc
    ω ^ marker m = ω ^ ε_ (marker m) := congrArg (fun a : Ord => ω ^ a) (marker_epsilon hm).symm
    _ = ε_ (marker m) := omega0_opow_epsilon _
    _ = marker m := marker_epsilon hm

theorem horizon_eq {m : Nat} (hm : 0<m) :
    horizon m=nfp (fun a : Ord => ω ^ a) (marker m+1) := by
  unfold horizon
  rw [epsilon_add_one_eq_nfp,marker_epsilon hm]

theorem horizon_principal (m : Nat) : Principal (horizon m) := by
  refine ⟨epsilon_pos _,?_⟩
  unfold horizon
  rw [←omega0_opow_epsilon (marker m+1)]
  exact isPrincipal_add_omega0_opow _

theorem marker_lt_horizon {m : Nat} (hm : 0<m) : marker m<horizon m := by
  rw [horizon_eq hm]
  exact (lt_add_one _).trans_le (le_nfp _ _)

theorem topValue_mono (m : Nat) : StrictMono (topValue m) :=
  (isNormal_opow one_lt_omega0).strictMono.comp (isNormal_add_right _).strictMono

theorem marker_le_topValue {m : Nat} (hm : 0<m) (a : Ord) : marker m≤topValue m a := by
  rw [←marker_opow hm]
  exact opow_le_opow_right omega0_pos le_self_add

theorem topValue_lt_horizon {m : Nat} (hm : 0<m) {a : Ord} (ha : a<horizon m) :
    topValue m a<horizon m := by
  unfold topValue
  conv_rhs => rw [horizon,←omega0_opow_epsilon]
  apply (opow_lt_opow_iff_right one_lt_omega0).2
  exact (horizon_principal m).2 (marker_lt_horizon hm) ha

theorem below_topValue {m : Nat} (hm : 0<m) {a : Ord} (ha : a<horizon m) :
    a<topValue m a := by
  rcases lt_trichotomy a (marker m) with h|he|h
  · exact h.trans_le (marker_le_topValue hm a)
  · subst a
    have hh : marker m<marker m+marker m := lt_add_of_pos_right _ (marker_pos _)
    calc
      marker m = ω ^ marker m := (marker_opow hm).symm
      _ < ω ^ (marker m+marker m) := (opow_lt_opow_iff_right one_lt_omega0).2 hh
  · by_contra! hle
    have hp : ω ^ a≤a := (opow_le_opow_right omega0_pos le_add_self).trans hle
    have hh := nfp_le_fp (isNormal_opow one_lt_omega0).monotone
      ((add_one_le_iff).2 h) hp
    rw [←horizon_eq hm] at hh
    exact ha.not_ge hh

theorem psi_eq_of_closure {m v : Nat} {a p : Ord}
    (h : C m a v=Set.Iio p) : psi m v a=p := by
  apply le_antisymm
  · apply csInf_le' (s := (C m a v)ᶜ)
    rw [h]
    exact lt_irrefl p
  · by_contra! hh
    exact psi_missing m v a (h ▸ hh)

theorem top_closure {m : Nat} (hm : 0<m) {a : Ord} (ha : a<horizon m) :
    C m a m=Set.Iio (topValue m a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨n,hn⟩ := mem_C_iff.mp hy
      clear hy
      induction n generalizing y with
      | zero => exact hn.trans_le (marker_le_topValue hm a)
      | succ n ni =>
        rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,hu,he,rfl⟩
        · exact ni hn
        · apply word_lt_principal (principal_pow _)
          intro p hp
          obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
          exact ni q.property
        · by_cases h : u<m
          · exact (psi_lt_marker m u x.val).trans_le
              ((marker_mono (show u+1≤m by omega)).trans (marker_le_topValue hm a))
          · have eu : u=m := by omega
            subst u
            have hv := psi_eq_of_closure (ih x.val hx (hx.trans ha))
            change psi m m x.val < topValue m a
            rw [hv]
            exact topValue_mono m hx
    · intro y hy
      obtain ⟨l,hl,he⟩ := word_exists y
      rw [←he]
      apply C_word hl
      intro p hp
      have hp' : p<topValue m a := (component_le_value hp).trans_lt (he ▸ hy)
      by_cases hb : p<marker m
      · exact C_base hb
      · obtain ⟨e,heq⟩ := principal_rep (hl.2 _ hp)
        have hmarker : marker m≤e := by
          apply (opow_le_opow_iff_right one_lt_omega0).1
          rw [marker_opow hm,heq]
          exact le_of_not_gt hb
        have helt : e<marker m+a := by
          apply (opow_lt_opow_iff_right one_lt_omega0).1
          rw [heq]
          exact hp'
        let x := e-marker m
        have he' : marker m+x=e := Ordinal.add_sub_cancel_of_le hmarker
        have hx : x<a := (isNormal_add_right (marker m)).strictMono.lt_iff_lt.mp (he' ▸ helt)
        have hC := ih x hx (hx.trans ha)
        have hxC : x∈C m x m := by
          rw [hC]
          exact below_topValue hm (hx.trans ha)
        have hpval : psi m m x=p := by
          rw [psi_eq_of_closure hC,topValue,he',heq]
        rw [←hpval]
        exact C_collapse (Nat.le_refl _) hx (C_mono hx.le hxC) hxC

theorem top_psi {m : Nat} (hm : 0<m) {a : Ord} (ha : a<horizon m) :
    psi m m a=topValue m a := psi_eq_of_closure (top_closure hm ha)

theorem top_fixed_horizon {m : Nat} (hm : 0<m) : topValue m (horizon m)=horizon m := by
  unfold topValue
  rw [(horizon_principal m).2.add_eq_right (marker_lt_horizon hm)]
  exact omega0_opow_epsilon _

theorem top_nfp_eq {m : Nat} (hm : 0<m) :
    nfp (topValue m) 0=horizon m := by
  apply le_antisymm
  · exact nfp_le_fp (topValue_mono m).monotone zero_le (top_fixed_horizon hm).le
  · have hnormal : IsNormal (topValue m) :=
      (isNormal_opow one_lt_omega0).comp (isNormal_add_right (marker m))
    have hfix := nfp_fp hnormal 0
    by_contra! h
    exact (below_topValue hm h).ne hfix.symm

theorem horizon_tower_cofinal {m : Nat} (hm : 0<m) {a : Ord} (ha : a<horizon m) :
    ∃ n : Nat, a < (topValue m)^[n] 0 := by
  rw [←top_nfp_eq hm] at ha
  exact lt_nfp_iff.mp ha

#print axioms marker_epsilon
#print axioms top_closure
#print axioms top_psi
#print axioms top_nfp_eq
end ClassicalBuchholz
