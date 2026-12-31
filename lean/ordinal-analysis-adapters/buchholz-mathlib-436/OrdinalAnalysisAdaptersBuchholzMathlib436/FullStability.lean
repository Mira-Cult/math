import OrdinalAnalysisAdaptersBuchholzMathlib436.FullAlphabet

/-! Finite horizons are stable in the independently defined complete
Buchholz alphabet, including its limit-index collapse. -/
set_option autoImplicit false
namespace ClassicalBuchholz.Full
open Ordinal Order Set
open scoped Ordinal
local notation "CF" => ClassicalBuchholz.C
local notation "ψF" => ClassicalBuchholz.psi

theorem full_stable {m : Nat} (hm : 0<m) (a : Ord) (ha : a≤horizon m) :
    (∀ v≤m, ∀ y<horizon m, y∈CF m a v ↔ y∈C a (some v)) ∧
    (∀ v≤m, v<m ∨ a<horizon m → ψF m v a=psi (some v) a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have prior (x : Ord) (hx : x<a) := ih x hx (hx.le.trans ha)
    have memStable (v : Nat) (hv : v≤m) (y : Ord) (hy : y<horizon m) :
        y∈CF m a v ↔ y∈C a (some v) := by
      constructor
      · intro h
        obtain ⟨n,hn⟩ := ClassicalBuchholz.mem_C_iff.mp h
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
            have hxC : x.val∈C a (some v) := ni _ hxH x.property
            have he' : x.val∈C x.val (some u) := (hp.1 u hu x.val hxH).1 he
            have heq := hp.2 u hu (Or.inr hxH)
            change ψF m u x.val∈C a (some v)
            rw [heq]
            exact C_collapse hx hxC he'
      · intro h
        obtain ⟨n,hn⟩ := mem_C_iff.mp h
        clear h
        induction n generalizing y with
        | zero => exact ClassicalBuchholz.C_base hn
        | succ n ni =>
          rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,he,rfl⟩
          · exact ni _ hy hn
          · apply ClassicalBuchholz.C_word hl
            intro p hp
            obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
            exact ni _ ((component_le_value hp).trans_lt hy) q.property
          · cases u with
            | none =>
              exfalso
              exact hy.not_ge ((horizon_lt_omegaMarker m).le.trans (marker_le_psi none x.val))
            | some u =>
              have hum : u≤m := by
                by_contra! hgt
                have hlow : horizon m≤psi (some u) x.val :=
                  (horizon_below_next m).le.trans
                    ((marker_mono (show m+1≤u by omega)).trans (marker_le_psi (some u) x.val))
                exact hy.not_ge hlow
              have hxH := hx.trans_le ha
              have hp := prior x.val hx
              have hxC : x.val∈CF m a v := ni _ hxH x.property
              have he' : x.val∈CF m x.val u := (hp.1 u hum x.val hxH).2 he
              have heq := hp.2 u hum (Or.inr hxH)
              change psi (some u) x.val∈CF m a v
              rw [←heq]
              exact ClassicalBuchholz.C_collapse hum hx hxC he'
    refine ⟨memStable,?_⟩
    intro v hv h
    have hp := psi_lt_horizon hm hv h
    have hmiss : ψF m v a∉C a (some v) :=
      fun h => ClassicalBuchholz.psi_missing m v a ((memStable v hv _ hp).2 h)
    apply le_antisymm
    · by_contra! hlt
      have hC := ClassicalBuchholz.below_psi_mem hlt
      exact psi_missing (some v) a ((memStable v hv _ (hlt.trans hp)).1 hC)
    · exact csInf_le' (s := (C a (some v))ᶜ) hmiss

theorem full_benchmark {m : Nat} (hm : 0<m) :
    benchmark m=psi (some 0) (horizon m) :=
  (full_stable hm (horizon m) le_rfl).2 0 (Nat.zero_le m) (Or.inl hm)

#print axioms full_stable
#print axioms full_benchmark
end ClassicalBuchholz.Full
