import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralInterpretation
set_option autoImplicit false
namespace ClassicalBuchholz.Generalized
open Ordinal Order Set
open scoped Ordinal
variable {κ : Ord} [Countable (Index κ)] [Fact (0<κ)]
set_option linter.unusedSectionVars false
noncomputable def topMarker (κ : Ord) : Ord := ω_ κ
noncomputable def generalHorizon (κ : Ord) : Ord := ε_ (topMarker κ+1)
theorem topMarker_epsilon : ε_ (topMarker κ)=topMarker κ :=
  omega_epsilon (ne_of_gt (Fact.out : 0<κ))
theorem topMarker_lt_horizon : topMarker κ<generalHorizon κ := by
  unfold generalHorizon
  rw [epsilon_add_one_eq_nfp,topMarker_epsilon]
  exact (lt_add_one _).trans_le (le_nfp _ _)
theorem top_marker : markerFull (⊤ : Index κ)=topMarker κ := by
  unfold markerFull indexValue topMarker
  rw [ite_eq_right (ne_of_gt (Fact.out : 0<κ))]
noncomputable def topValue (κ a : Ord) : Ord := ω ^ (topMarker κ+a)

theorem topMarker_opow : ω ^ (topMarker κ)=(topMarker κ) := by
  rw [←topMarker_epsilon,omega0_opow_epsilon]

theorem horizon_eq :
    (generalHorizon κ)=nfp (fun a : Ord => ω ^ a) ((topMarker κ)+1) := by
  unfold generalHorizon
  rw [epsilon_add_one_eq_nfp,topMarker_epsilon]

theorem horizon_principal  : Principal ((generalHorizon κ)) := by
  refine ⟨epsilon_pos _,?_⟩
  unfold generalHorizon
  rw [←omega0_opow_epsilon ((topMarker κ)+1)]
  exact isPrincipal_add_omega0_opow _

theorem topValue_mono  : StrictMono (topValue κ) :=
  (isNormal_opow one_lt_omega0).strictMono.comp (isNormal_add_right _).strictMono

theorem marker_le_topValue (a : Ord) : (topMarker κ)≤topValue κ a := by
  rw [←topMarker_opow]
  exact opow_le_opow_right omega0_pos le_self_add

theorem topValue_lt_horizon {a : Ord} (ha : a<(generalHorizon κ)) :
    topValue κ a<(generalHorizon κ) := by
  unfold topValue
  conv_rhs => rw [generalHorizon,←omega0_opow_epsilon]
  apply (opow_lt_opow_iff_right one_lt_omega0).2
  exact (horizon_principal).2 (topMarker_lt_horizon) ha

theorem below_topValue {a : Ord} (ha : a<(generalHorizon κ)) :
    a<topValue κ a := by
  rcases lt_trichotomy a ((topMarker κ)) with h|he|h
  · exact h.trans_le (marker_le_topValue (κ:=κ) a)
  · subst a
    have hh : (topMarker κ)<(topMarker κ)+(topMarker κ) := lt_add_of_pos_right _ ((omega_pos κ))
    calc
      (topMarker κ) = ω ^ (topMarker κ) := (topMarker_opow).symm
      _ < ω ^ ((topMarker κ)+(topMarker κ)) := (opow_lt_opow_iff_right one_lt_omega0).2 hh
  · by_contra! hle
    have hp : ω ^ a≤a := (opow_le_opow_right omega0_pos le_add_self).trans hle
    have hh := nfp_le_fp (isNormal_opow one_lt_omega0).monotone
      ((add_one_le_iff).2 h) hp
    rw [←horizon_eq] at hh
    exact ha.not_ge hh

theorem psi_eq_of_closure {v : Index κ} {a p : Ord}
    (h : C a v=Set.Iio p) : psi v a=p := by
  apply le_antisymm
  · apply csInf_le' (s := (C a v)ᶜ)
    rw [h]
    exact lt_irrefl p
  · by_contra! hh
    exact psi_missing v a (h ▸ hh)

theorem top_closure {a : Ord} (ha : a<(generalHorizon κ)) :
    C a (⊤ : Index κ)=Set.Iio (topValue κ a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨n,hn⟩ := mem_C_iff.mp hy
      clear hy
      induction n generalizing y with
      | zero =>
        change y<markerFull (⊤ : Index κ) at hn
        rw [top_marker] at hn
        exact hn.trans_le (marker_le_topValue (κ:=κ) a)
      | succ n ni =>
        rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,he,rfl⟩
        · exact ni hn
        · apply word_lt_principal (principal_pow _)
          intro p hp
          obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
          exact ni q.property
        · by_cases h : (show Index κ from u) < ⊤
          · exact (psi_lt_next u x.val).trans_le
              ((next_le_marker h).trans ((top_marker (κ:=κ)).symm ▸ marker_le_topValue (κ:=κ) a))
          · have eu : u=(⊤ : Index κ) := by
              cases u with
              | none => rfl
              | some u => exact False.elim (h (WithTop.coe_lt_top u))
            subst u
            have hv := psi_eq_of_closure (ih x.val hx (hx.trans ha))
            change psi (⊤ : Index κ) x.val < topValue κ a
            rw [hv]
            exact topValue_mono hx
    · intro y hy
      obtain ⟨l,hl,he⟩ := word_exists y
      rw [←he]
      apply C_word hl
      intro p hp
      have hp' : p<topValue κ a := (component_le_value hp).trans_lt (he ▸ hy)
      by_cases hb : p<(topMarker κ)
      · exact C_base ((top_marker (κ:=κ)).symm ▸ hb)
      · obtain ⟨e,heq⟩ := principal_rep (hl.2 _ hp)
        have hmarker : (topMarker κ)≤e := by
          apply (opow_le_opow_iff_right one_lt_omega0).1
          rw [topMarker_opow,heq]
          exact le_of_not_gt hb
        have helt : e<(topMarker κ)+a := by
          apply (opow_lt_opow_iff_right one_lt_omega0).1
          rw [heq]
          exact hp'
        let x := e-(topMarker κ)
        have he' : (topMarker κ)+x=e := Ordinal.add_sub_cancel_of_le hmarker
        have hx : x<a := (isNormal_add_right ((topMarker κ))).strictMono.lt_iff_lt.mp (he' ▸ helt)
        have hC := ih x hx (hx.trans ha)
        have hxC : x∈C x (⊤ : Index κ) := by
          rw [hC]
          exact below_topValue (κ:=κ) (hx.trans ha)
        have hpval : psi (⊤ : Index κ) x=p := by
          rw [psi_eq_of_closure hC,topValue,he',heq]
        rw [←hpval]
        exact C_collapse hx (C_mono hx.le (⊤ : Index κ) hxC) hxC

theorem top_psi {a : Ord} (ha : a<(generalHorizon κ)) :
    psi (⊤ : Index κ) a=topValue κ a := psi_eq_of_closure (top_closure ha)

theorem top_fixed_horizon : topValue κ ((generalHorizon κ))=(generalHorizon κ) := by
  unfold topValue
  rw [(horizon_principal).2.add_eq_right (topMarker_lt_horizon)]
  exact omega0_opow_epsilon _

theorem top_nfp_eq :
    nfp (topValue κ) 0=(generalHorizon κ) := by
  apply le_antisymm
  · exact nfp_le_fp (topValue_mono).monotone zero_le (top_fixed_horizon).le
  · have hnormal : IsNormal (topValue κ) :=
      (isNormal_opow one_lt_omega0).comp (isNormal_add_right ((topMarker κ)))
    have hfix := nfp_fp hnormal 0
    by_contra! h
    exact (below_topValue (κ:=κ) h).ne hfix.symm

theorem horizon_tower_cofinal {a : Ord} (ha : a<(generalHorizon κ)) :
    ∃ n : Nat, a < (topValue κ)^[n] 0 := by
  rw [←top_nfp_eq] at ha
  exact lt_nfp_iff.mp ha


#print axioms top_closure
#print axioms horizon_tower_cofinal
end ClassicalBuchholz.Generalized
