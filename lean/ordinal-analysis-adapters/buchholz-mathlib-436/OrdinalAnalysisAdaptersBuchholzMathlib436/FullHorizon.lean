import OrdinalAnalysisAdaptersBuchholzMathlib436.FullInterpretation
set_option autoImplicit false
namespace ClassicalBuchholz.Full
open Ordinal Order Set
open scoped Ordinal
noncomputable def topValue (a : Ord) : Ord := ω ^ (omegaMarker+a)

theorem omegaMarker_opow : ω ^ omegaMarker=omegaMarker := by
  rw [←omegaMarker_epsilon,omega0_opow_epsilon]

theorem horizon_eq :
    omegaHorizon=nfp (fun a : Ord => ω ^ a) (omegaMarker+1) := by
  unfold omegaHorizon
  rw [epsilon_add_one_eq_nfp,omegaMarker_epsilon]

theorem horizon_principal  : Principal (omegaHorizon) := by
  refine ⟨epsilon_pos _,?_⟩
  unfold omegaHorizon
  rw [←omega0_opow_epsilon (omegaMarker+1)]
  exact isPrincipal_add_omega0_opow _

theorem topValue_mono  : StrictMono (topValue) :=
  (isNormal_opow one_lt_omega0).strictMono.comp (isNormal_add_right _).strictMono

theorem marker_le_topValue (a : Ord) : omegaMarker≤topValue a := by
  rw [←omegaMarker_opow]
  exact opow_le_opow_right omega0_pos le_self_add

theorem topValue_lt_horizon {a : Ord} (ha : a<omegaHorizon) :
    topValue a<omegaHorizon := by
  unfold topValue
  conv_rhs => rw [omegaHorizon,←omega0_opow_epsilon]
  apply (opow_lt_opow_iff_right one_lt_omega0).2
  exact (horizon_principal).2 (omegaMarker_lt_horizon) ha

theorem below_topValue {a : Ord} (ha : a<omegaHorizon) :
    a<topValue a := by
  rcases lt_trichotomy a (omegaMarker) with h|he|h
  · exact h.trans_le (marker_le_topValue a)
  · subst a
    have hh : omegaMarker<omegaMarker+omegaMarker := lt_add_of_pos_right _ (markerFull_pos none)
    calc
      omegaMarker = ω ^ omegaMarker := (omegaMarker_opow).symm
      _ < ω ^ (omegaMarker+omegaMarker) := (opow_lt_opow_iff_right one_lt_omega0).2 hh
  · by_contra! hle
    have hp : ω ^ a≤a := (opow_le_opow_right omega0_pos le_add_self).trans hle
    have hh := nfp_le_fp (isNormal_opow one_lt_omega0).monotone
      ((add_one_le_iff).2 h) hp
    rw [←horizon_eq] at hh
    exact ha.not_ge hh

theorem psi_eq_of_closure {v : Index} {a p : Ord}
    (h : C a v=Set.Iio p) : psi v a=p := by
  apply le_antisymm
  · apply csInf_le' (s := (C a v)ᶜ)
    rw [h]
    exact lt_irrefl p
  · by_contra! hh
    exact psi_missing v a (h ▸ hh)

theorem top_closure {a : Ord} (ha : a<omegaHorizon) :
    C a none=Set.Iio (topValue a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨n,hn⟩ := mem_C_iff.mp hy
      clear hy
      induction n generalizing y with
      | zero => exact hn.trans_le (marker_le_topValue a)
      | succ n ni =>
        rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,he,rfl⟩
        · exact ni hn
        · apply word_lt_principal (principal_pow _)
          intro p hp
          obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
          exact ni q.property
        · by_cases h : (show WithTop Nat from u) < ⊤
          · exact (psi_lt_next u x.val).trans_le
              ((next_le_marker h).trans (marker_le_topValue a))
          · have eu : u=none := by
              cases u with
              | none => rfl
              | some u => exact False.elim (h (WithTop.coe_lt_top u))
            subst u
            have hv := psi_eq_of_closure (ih x.val hx (hx.trans ha))
            change psi none x.val < topValue a
            rw [hv]
            exact topValue_mono hx
    · intro y hy
      obtain ⟨l,hl,he⟩ := word_exists y
      rw [←he]
      apply C_word hl
      intro p hp
      have hp' : p<topValue a := (component_le_value hp).trans_lt (he ▸ hy)
      by_cases hb : p<omegaMarker
      · exact C_base hb
      · obtain ⟨e,heq⟩ := principal_rep (hl.2 _ hp)
        have hmarker : omegaMarker≤e := by
          apply (opow_le_opow_iff_right one_lt_omega0).1
          rw [omegaMarker_opow,heq]
          exact le_of_not_gt hb
        have helt : e<omegaMarker+a := by
          apply (opow_lt_opow_iff_right one_lt_omega0).1
          rw [heq]
          exact hp'
        let x := e-omegaMarker
        have he' : omegaMarker+x=e := Ordinal.add_sub_cancel_of_le hmarker
        have hx : x<a := (isNormal_add_right (omegaMarker)).strictMono.lt_iff_lt.mp (he' ▸ helt)
        have hC := ih x hx (hx.trans ha)
        have hxC : x∈C x none := by
          rw [hC]
          exact below_topValue (hx.trans ha)
        have hpval : psi none x=p := by
          rw [psi_eq_of_closure hC,topValue,he',heq]
        rw [←hpval]
        exact C_collapse hx (C_mono hx.le none hxC) hxC

theorem top_psi {a : Ord} (ha : a<omegaHorizon) :
    psi none a=topValue a := psi_eq_of_closure (top_closure ha)

theorem top_fixed_horizon : topValue (omegaHorizon)=omegaHorizon := by
  unfold topValue
  rw [(horizon_principal).2.add_eq_right (omegaMarker_lt_horizon)]
  exact omega0_opow_epsilon _

theorem top_nfp_eq :
    nfp (topValue) 0=omegaHorizon := by
  apply le_antisymm
  · exact nfp_le_fp (topValue_mono).monotone zero_le (top_fixed_horizon).le
  · have hnormal : IsNormal (topValue) :=
      (isNormal_opow one_lt_omega0).comp (isNormal_add_right (omegaMarker))
    have hfix := nfp_fp hnormal 0
    by_contra! h
    exact (below_topValue h).ne hfix.symm

theorem horizon_tower_cofinal {a : Ord} (ha : a<omegaHorizon) :
    ∃ n : Nat, a < (topValue)^[n] 0 := by
  rw [←top_nfp_eq] at ha
  exact lt_nfp_iff.mp ha


#print axioms top_closure
#print axioms horizon_tower_cofinal
end ClassicalBuchholz.Full
