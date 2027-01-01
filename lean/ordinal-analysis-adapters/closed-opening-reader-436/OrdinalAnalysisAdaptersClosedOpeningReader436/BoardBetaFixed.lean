import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPsiBoundary
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullLaws
set_option autoImplicit false
namespace ClassicalBuchholz.Full
open Ordinal Order Set
open scoped Ordinal
noncomputable section

private theorem slice_lt_marker {m : Nat} (hm : 0<m) {x : Ord} (hx : x<benchmark m) : x<marker (m+1) := by
  rw [full_benchmark hm] at hx
  have hb := psi_lt_next (some 0) (horizon m)
  rw [next_some] at hb
  exact hx.trans (hb.trans_le (marker_mono (by omega)))

private theorem sliceArgumentEligible {m : Nat} (hm : 0<m) {x : Ord} (hx : x<benchmark m) :
    marker (m+1)+x ∈ C (marker (m+1)+x) (some 0) := by
  let y := marker (m+1)+x
  have hC : x∈C y (some 0) := by
    apply C_mono ((horizon_below_next m).le.trans le_self_add) (some 0)
    apply below_psi_mem
    rwa [←full_benchmark hm]
  have hM : marker (m+1)∈C y (some 0) := by
    change markerFull (some (m+1))∈C y (some 0)
    rw [←psi_zero (some (m+1))]
    exact C_collapse ((marker_pos (m+1)).trans_le le_self_add)
      (C_base (markerFull_pos (some 0))) (C_base (markerFull_pos (some (m+1))))
  obtain ⟨l,hl,he⟩ := word_exists x
  have h : NormalWord (marker (m+1)::l) := normal_cons (markerFull_principal (some (m+1))) hl
    (fun p hp => ((component_le_value hp).trans (he.le)).trans (slice_lt_marker hm hx).le)
  have hp : ∀ p∈l,p∈C y (some 0) := C_components hl (he.symm ▸ hC)
  have H := C_word h (fun p hp' => by rcases List.mem_cons.mp hp' with rfl|hh; exact hM; exact hp _ hh)
  rwa [wordValue_cons,he] at H

private theorem sliceArgumentBelow {m : Nat} (hm : 0<m) {x : Ord} (hx : x<benchmark m) :
    marker (m+1)+x<omegaMarker :=
  (markerFull_principal none).2 (finite_lt_omegaMarker _) ((slice_lt_marker hm hx).trans (finite_lt_omegaMarker _))

private def sliceExponent (m : Nat) (x : Ord) : Ord := Classical.choose (principal_rep (psi_principal (some 0) (marker (m+1)+x)))

private theorem sliceExponentEq (m : Nat) (x : Ord) :
    ω^sliceExponent m x=psi (some 0) (marker (m+1)+x) := Classical.choose_spec (principal_rep (psi_principal (some 0) _))

private theorem sliceExponentStrict {m : Nat} (hm : 0<m) {x y : Ord} (hx : x<benchmark m) (hxy : x<y) :
    sliceExponent m x<sliceExponent m y := by
  apply (opow_lt_opow_iff_right one_lt_omega0).1
  rw [sliceExponentEq,sliceExponentEq]
  exact psi_strict (add_lt_add_right hxy _) (sliceArgumentEligible hm hx)

private theorem sliceExponentDominates {m : Nat} (hm : 0<m) {x : Ord} (hx : x<benchmark m) :
    x≤sliceExponent m x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! h
    have h' := ih _ h (h.trans hx)
    exact (h'.trans_lt (sliceExponentStrict hm (h.trans hx) h)).false

/-- The conventional finite-index countable boundary is an epsilon
    fixed point, derived from actual ordinary collapse eligibility. -/
theorem unionBenchmark_epsilon : ω^unionBenchmark=unionBenchmark := by
  obtain ⟨δ,hδ⟩ := principal_rep (psi_principal (some 0) omegaMarker)
  rw [←union_eq_full] at hδ
  have hlt (a : Ord) (ha : a<unionBenchmark) : a<δ := by
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp ha
    have hpa : psi (some 0) (marker (n+1+1)+a)<unionBenchmark := by
      rw [union_eq_full]
      exact psi_strict (sliceArgumentBelow (Nat.zero_lt_succ n) hn) (sliceArgumentEligible (Nat.zero_lt_succ n) hn)
    rw [←sliceExponentEq,←hδ] at hpa
    exact (sliceExponentDominates (Nat.zero_lt_succ n) hn).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).1 hpa)
  have hle : unionBenchmark≤δ := le_of_forall_lt (fun a ha => hlt a ha)
  have he : δ=unionBenchmark := le_antisymm (hδ ▸ right_le_opow δ one_lt_omega0) hle
  rwa [he] at hδ

end
end ClassicalBuchholz.Full

namespace ParameterFreeReaders.Buchholz
open Ordinal
open scoped Ordinal

theorem countableEpsilon : ω^countableBuchholzOrdinal=countableBuchholzOrdinal := by
  rw [countableOrdinaryBoundary,←ClassicalBuchholz.Full.union_eq_full]
  exact ClassicalBuchholz.Full.unionBenchmark_epsilon

theorem epsilonZeroLeCountable : (ε₀:Ordinal.{0})≤countableBuchholzOrdinal :=
  epsilon_zero_le_of_omega0_opow_le countableEpsilon.le

#print axioms countableEpsilon
#print axioms epsilonZeroLeCountable
end ParameterFreeReaders.Buchholz
