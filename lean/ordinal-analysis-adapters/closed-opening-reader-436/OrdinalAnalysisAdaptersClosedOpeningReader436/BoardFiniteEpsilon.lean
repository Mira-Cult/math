import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardFiniteBoundary
set_option autoImplicit false
namespace ClassicalBuchholz
open ParameterFreeReaders.Buchholz Ordinal Order
open scoped Ordinal
noncomputable section

private theorem towerArgument (m : Nat) (hm : 0<m) {a : Ord} (ha : a<benchmark m) :
    ∃ x : Ord, Principal x ∧ marker m≤x ∧ x<horizon m ∧ x∈C m x 0 ∧ a<psi m 0 x := by
  obtain ⟨t,ht⟩ := fresh_surjective ha
  obtain ⟨k,hk,hc⟩ := collapsedTowerCofinal m t.property.1 t.property.2
  let x := value m (B m k)
  have hb := semantic_of_legal (B_legal m k) (B_bounded m k)
  have hD := semantic_of_legal (cut_legal m k) (show Bounded m (D 0 (B m k)) from ⟨Nat.zero_le _,B_bounded _ _,True.intro⟩)
  have hlt := semantic_lt (semantic_of_legal t.property.1 (fresh_bounded t.property)) hD hc
  rw [ht] at hlt
  change a<psi m 0 x+0 at hlt
  rw [add_zero] at hlt
  refine ⟨x,?_,?_,value_below_horizon hm hb,hD.2.2.2.1,hlt⟩
  · cases k with
    | zero => omega
    | succ k =>
      change Principal (psi m m (value m (B m k))+0)
      rw [add_zero]; exact psi_principal _ _ _
  · cases k with
    | zero => omega
    | succ k =>
      change marker m≤psi m m (value m (B m k))+0
      rw [add_zero]; exact marker_le_psi _ _ _

private theorem sliceFiniteEligible {m : Nat} (hm : 0<m) {x y : Ord}
    (hp : Principal x) (hM : marker m≤x) (hC : x∈C m x 0) (hy : y<psi m 0 x) :
    x+y∈C m (x+y) 0 := by
  have h1 : x∈C m (x+y) 0 := C_mono le_self_add hC
  have h2 : y∈C m (x+y) 0 := C_mono le_self_add (below_psi_mem hy)
  obtain ⟨l,hl,he⟩:=word_exists y
  have hb : y<x := hy.trans ((psi_lt_marker m 0 x).trans_le ((marker_mono hm).trans hM))
  have hN : NormalWord (x::l) := normal_cons hp hl (fun p hp' => ((component_le_value hp').trans he.le).trans hb.le)
  have hcomp : ∀ p∈l,p∈C m (x+y) 0 := C_components hl (he.symm ▸ h2)
  have h := C_word hN (fun p hp' => by rcases List.mem_cons.mp hp' with rfl|hh;exact h1;exact hcomp _ hh)
  rwa [wordValue_cons,he] at h

private def sliceFiniteExponent (m : Nat) (x y : Ord) : Ord := Classical.choose (principal_rep (psi_principal m 0 (x+y)))
private theorem sliceFiniteExpEq (m : Nat) (x y : Ord) : ω^sliceFiniteExponent m x y=psi m 0 (x+y) := Classical.choose_spec (principal_rep (psi_principal m 0 _))
private theorem sliceFiniteExpStrict {m : Nat} (hm : 0<m) {x y z : Ord}
    (hp : Principal x) (hM : marker m≤x) (hC : x∈C m x 0) (hy : y<psi m 0 x) (hyz : y<z) : sliceFiniteExponent m x y<sliceFiniteExponent m x z := by
  apply (opow_lt_opow_iff_right one_lt_omega0).1
  rw [sliceFiniteExpEq,sliceFiniteExpEq]
  exact psi_strict (Nat.zero_le m) (add_lt_add_right hyz _) (sliceFiniteEligible hm hp hM hC hy)
private theorem sliceFiniteExpDominates {m : Nat} (hm : 0<m) {x y : Ord}
    (hp : Principal x) (hM : marker m≤x) (hC : x∈C m x 0) (hy : y<psi m 0 x) : y≤sliceFiniteExponent m x y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    by_contra! h
    exact ((ih _ h (h.trans hy)).trans_lt (sliceFiniteExpStrict hm hp hM hC (h.trans hy) h)).false

/-- Every positive finite ordinary Buchholz cutoff is itself an epsilon
fixed point. The proof uses a cofinal legal tower argument, then an
eligible principal collapse slice below the same finite horizon. -/
theorem benchmark_epsilon {m : Nat} (hm : 0<m) : ω^benchmark m=benchmark m := by
  obtain ⟨δ,hδ⟩:=principal_rep (psi_principal m 0 (horizon m))
  change ω^δ=benchmark m at hδ
  have hlt (a : Ord) (ha : a<benchmark m) : a<δ := by
    obtain ⟨x,hp,hM,hH,hC,hxa⟩:=towerArgument m hm ha
    have ha' : a<horizon m := (hxa.trans (psi_lt_marker m 0 x)).trans_le ((marker_mono hm).trans (marker_lt_horizon hm).le)
    have hx : psi m 0 (x+a)<benchmark m := psi_strict (Nat.zero_le m) ((horizon_principal m).2 hH ha') (sliceFiniteEligible hm hp hM hC hxa)
    rw [←sliceFiniteExpEq,←hδ] at hx
    exact (sliceFiniteExpDominates hm hp hM hC hxa).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).1 hx)
  have hle : benchmark m≤δ := le_of_forall_lt (fun a ha => hlt a ha)
  have he : δ=benchmark m := le_antisymm (hδ ▸ right_le_opow δ one_lt_omega0) hle
  rwa [he] at hδ

#print axioms benchmark_epsilon
end
end ClassicalBuchholz

namespace ParameterFreeReaders.Buchholz
open Ordinal ClassicalBuchholz
open scoped Ordinal

theorem finiteLevelEpsilon {m : Nat} (hm : 0<m) : ω^finiteLevelOrdinal m=finiteLevelOrdinal m := by rw [finiteLevelOrdinary m hm]; exact benchmark_epsilon hm

theorem epsilonZeroLeFiniteLevel {m : Nat} (hm : 0<m) : (ε₀:Ordinal.{0})≤finiteLevelOrdinal m :=
  epsilon_zero_le_of_omega0_opow_le (finiteLevelEpsilon hm).le

theorem finiteLevelOrdinaryPsi (m : Nat) (hm : 0<m) : finiteLevelOrdinal m=ClassicalBuchholz.Full.psi (some 0) (marker (m+1)) := by
  unfold finiteLevelOrdinal
  rw [countableTypeinValue]
  change unionValue (freshMarker m)=_
  rw [unionValue_eq (m:=m+1) (by omega) (freshMarker_countable m).1 (by simp [freshMarker,D,Bounded])]
  change psi (m+1) 0 (psi (m+1) (m+1) 0+0)+0= _
  rw [add_zero,add_zero,
    (Full.full_stable (m:=m+1) (by omega) 0 zero_le).2 _ le_rfl (Or.inr ((marker_pos _).trans (marker_lt_horizon (by omega)))),Full.psi_zero]
  exact (Full.full_stable (m:=m+1) (by omega) (marker (m+1)) (marker_lt_horizon (by omega)).le).2 _ (Nat.zero_le _) (Or.inl (by omega))

#print axioms finiteLevelEpsilon
#print axioms finiteLevelOrdinaryPsi
end ParameterFreeReaders.Buchholz
