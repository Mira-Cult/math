import OrdinalAnalysisAdaptersBuchholzMathlib436.FullStability

/-! The finite-index union is exactly the original single ordinary
collapse ψ₀(Ωω), not merely a supremum with an assigned name. -/
set_option autoImplicit false
namespace ClassicalBuchholz.Full
open Ordinal Order Set
open scoped Ordinal
local notation "CF" => ClassicalBuchholz.C

theorem horizon_mono {m M : Nat} (h : m≤M) : horizon m≤horizon M := by
  unfold horizon
  exact (isNormal_veblen 1).monotone (add_le_add_left (marker_mono h) 1)

private theorem liftFinite {m M : Nat} (hm : 0<m) (h : m≤M) {y : Ord}
    (hy : y<horizon m) (hc : y∈CF m (horizon m) 0) :
    y∈CF M (horizon M) 0 := by
  have hM : 0<M := hm.trans_le h
  have hc' := (full_stable hm (horizon m) le_rfl).1 0 (Nat.zero_le m) y hy |>.1 hc
  have hb := C_mono (horizon_mono h) (some 0) hc'
  exact (full_stable hM (horizon M) le_rfl).1 0 (Nat.zero_le M) y
    (hy.trans_le (horizon_mono h)) |>.2 hb

private theorem finiteCover (l : List Ord)
    (h : ∀ x∈l, ∃ m : Nat, 0<m ∧ x<horizon m ∧ x∈CF m (horizon m) 0) :
    ∃ m : Nat, 0<m ∧ ∀ x∈l, x<horizon m ∧ x∈CF m (horizon m) 0 := by
  induction l with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons x l ih =>
    obtain ⟨m,hm,hx,hc⟩ := h x (by simp)
    obtain ⟨n,hn,hl⟩ := ih (fun y hy=>h y (by simp [hy]))
    refine ⟨max m n,hm.trans_le (Nat.le_max_left _ _),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨hx.trans_le (horizon_mono (Nat.le_max_left _ _)),
        liftFinite hm (Nat.le_max_left _ _) hx hc⟩
    · exact ⟨(hl y hy).1.trans_le (horizon_mono (Nat.le_max_right _ _)),
        liftFinite hn (Nat.le_max_right _ _) (hl y hy).1 (hl y hy).2⟩

/-- Every actual output below Ωω in the full closure at Ωω already
occurs in some finite epsilon horizon. Finite support of each stage,
not compactness of an assumed notation, supplies the bound. -/
theorem finiteWitness {y : Ord} (hy : y<omegaMarker) (hc : y∈C omegaMarker (some 0)) :
    ∃ m : Nat, 0<m ∧ y<horizon m ∧ y∈CF m (horizon m) 0 := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hc
  clear hc
  induction n generalizing y with
  | zero =>
    obtain ⟨m,hm,hyH⟩ := horizon_cofinal y hy
    exact ⟨m,hm,hyH,ClassicalBuchholz.C_base hn⟩
  | succ n ih =>
    rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,he,rfl⟩
    · exact ih hy hn
    · have aux : ∀ p∈l.map Subtype.val, ∃ m : Nat,
          0<m ∧ p<horizon m ∧ p∈CF m (horizon m) 0 := by
        intro p hp
        have hpO := (component_le_value hp).trans_lt hy
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        exact ih hpO q.property
      obtain ⟨m,hm,hmem⟩ := finiteCover _ aux
      obtain ⟨k,hk,hyH⟩ := horizon_cofinal _ hy
      let M := max m k
      refine ⟨M,hm.trans_le (Nat.le_max_left _ _),hyH.trans_le (horizon_mono (Nat.le_max_right _ _)),?_⟩
      exact ClassicalBuchholz.C_word hl (fun p hp =>
        liftFinite hm (Nat.le_max_left _ _) (hmem p hp).1 (hmem p hp).2)
    · cases u with
      | none => exact False.elim (hy.not_ge (marker_le_psi none x.val))
      | some u =>
        obtain ⟨m,hm,hxH,hxC⟩ := ih hx x.property
        obtain ⟨k,_,hyH⟩ := horizon_cofinal _ hy
        let M := max m (max k u)
        have hmM : m≤M := Nat.le_max_left _ _
        have hkM : k≤M := (Nat.le_max_left k u).trans (Nat.le_max_right m _)
        have huM : u≤M := (Nat.le_max_right k u).trans (Nat.le_max_right m _)
        have hM : 0<M := hm.trans_le hmM
        have xH : x.val<horizon M := hxH.trans_le (horizon_mono hmM)
        have xC : x.val∈CF M (horizon M) 0 := liftFinite hm hmM hxH hxC
        have hs := full_stable hM x.val xH.le
        have eq := hs.2 u huM (Or.inr xH)
        have eligible : x.val∈CF M x.val u := (hs.1 u huM _ xH).2 he
        refine ⟨M,hM,hyH.trans_le (horizon_mono hkM),?_⟩
        change psi (some u) x.val∈CF M (horizon M) 0
        rw [←eq]
        exact ClassicalBuchholz.C_collapse huM xH xC eligible

theorem union_eq_full : unionBenchmark=psi (some 0) omegaMarker := by
  apply le_antisymm
  · unfold unionBenchmark
    apply Ordinal.iSup_le
    intro n
    rw [full_benchmark (Nat.zero_lt_succ _)]
    exact psi_mono (horizon_lt_omegaMarker _).le (some 0)
  · by_contra! h
    have hup := psi_lt_next (some 0) omegaMarker
    rw [next_some] at hup
    have hb := h.trans hup
    have hO := hb.trans (finite_lt_omegaMarker 1)
    obtain ⟨m,hm,_,hmC⟩ := finiteWitness hO (below_psi_mem h)
    have hlt := (ClassicalBuchholz.low_interval (v:=0) hb).mp hmC
    obtain ⟨n,rfl⟩ : ∃ n, m=n+1 := ⟨m-1,by omega⟩
    exact hlt.not_ge (Ordinal.le_iSup (fun n : Nat=>benchmark (n+1)) n)

#print axioms finiteWitness
#print axioms union_eq_full
end ClassicalBuchholz.Full
