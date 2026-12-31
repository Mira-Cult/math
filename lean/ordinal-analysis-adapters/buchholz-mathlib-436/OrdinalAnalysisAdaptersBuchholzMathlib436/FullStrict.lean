import OrdinalAnalysisAdaptersBuchholzMathlib436.OmegaBoundary
set_option autoImplicit false
namespace ClassicalBuchholz.Full
open Ordinal Order Cardinal Set
open scoped Ordinal Cardinal

theorem psi_strict {v : Index} {a b : Ord} (h : a<b) (ha : a∈C a v) :
    psi v a<psi v b := by
  apply lt_of_le_of_ne (psi_mono h.le v)
  intro he
  have hmem : psi v a∈C b v := C_collapse h (C_mono h.le v ha) ha
  rw [he] at hmem
  exact psi_missing v b hmem


theorem omegaMarker_epsilon : ε_ omegaMarker=omegaMarker := by
  unfold omegaMarker
  apply le_antisymm
  · apply ((isNormal_veblen 1).le_iff_forall_le (Cardinal.isSuccLimit_omega _)).2
    intro a ha
    exact (epsilon_lt_omega_of_lt_omega (Ordinal.omega0_ne_zero) ha).le
  · exact right_le_veblen _ _

theorem markerFull_principal (v : Index) : Principal (markerFull v) := by
  refine ⟨markerFull_pos v,?_⟩
  cases v with
  | none =>
    change IsPrincipal (· + ·) omegaMarker
    rw [←omegaMarker_epsilon,←omega0_opow_epsilon]
    exact isPrincipal_add_omega0_opow _
  | some v =>
    change IsPrincipal (· + ·) (marker v)
    cases v with
    | zero => simp [marker]
    | succ v =>
      rw [←marker_opow (Nat.zero_lt_succ v)]
      exact isPrincipal_add_omega0_opow _

theorem psi_zero (v : Index) : psi v 0 = markerFull v := by
  apply le_antisymm _ (marker_le_psi v 0)
  apply csInf_le' (s := (C 0 v)ᶜ)
  intro h
  obtain ⟨n,hn⟩ := mem_C_iff.mp h
  have aux : ∀ n (y : Ord), y∈stage 0 (fun b _=>C b) v n → y<markerFull v := by
    intro n
    induction n with
    | zero => intro y hy; exact hy
    | succ n ih =>
      intro y hy
      rcases hy with (hy|⟨l,_,rfl⟩)|⟨x,u,hx,_,_⟩
      · exact ih _ hy
      · apply word_lt_principal (markerFull_principal v)
        intro p hp
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        exact ih _ q.property
      · exact False.elim (not_lt_zero hx)
  exact (lt_irrefl _ (aux n _ hn))

noncomputable def omegaHorizon : Ord := ε_ (omegaMarker+1)

theorem omegaMarker_lt_horizon : omegaMarker<omegaHorizon := by
  unfold omegaHorizon
  rw [epsilon_add_one_eq_nfp,omegaMarker_epsilon]
  exact (lt_add_one _).trans_le (le_nfp _ _)

theorem omegaMarker_eligible : omegaMarker∈C omegaMarker (some 0) := by
  change markerFull none∈C omegaMarker (some 0)
  rw [←psi_zero none]
  apply C_collapse
  · exact markerFull_pos none
  · exact C_base (markerFull_pos (some 0))
  · exact C_base (markerFull_pos none)

theorem omegaBoundary_strict : unionBenchmark < psi (some 0) omegaHorizon := by
  rw [union_eq_full]
  exact psi_strict omegaMarker_lt_horizon omegaMarker_eligible

#print axioms omegaBoundary_strict
end ClassicalBuchholz.Full
