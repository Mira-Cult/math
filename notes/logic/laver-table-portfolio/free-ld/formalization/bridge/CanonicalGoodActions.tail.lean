namespace LaverTools.FiniteLD.Doubling

def CoherentRows.Good (R : CoherentRows) : Prop := LaverGap.GoodPeriods R.periodTrace

theorem CoherentRows.row_comp (R S : CoherentRows) (e x : Nat) :
    (R.comp S).periodTrace.row e x = R.periodTrace.row e (S.periodTrace.row e x) := by
  change (cycle (canonical e (rankComp (canonical e) (R.a e) (S.a e))
    (residueColumn _ x))).val =
    (cycle (canonical e (R.a e) (residueColumn _
      (cycle (canonical e (S.a e) (residueColumn _ x))).val))).val
  rw [residueColumn_cycle,rankComp_app (canonical_laws e)]

theorem CoherentRows.row_ld (R S : CoherentRows) (e x : Nat) :
    (R.app S).periodTrace.row e (R.periodTrace.row e x) =
    R.periodTrace.row e (S.periodTrace.row e x) := by
  change (cycle (canonical e (canonical e (R.a e) (S.a e)) (residueColumn _
    (cycle (canonical e (R.a e) (residueColumn _ x))).val))).val =
    (cycle (canonical e (R.a e) (residueColumn _
      (cycle (canonical e (S.a e) (residueColumn _ x))).val))).val
  rw [residueColumn_cycle,residueColumn_cycle,← (canonical_laws e).ld]

theorem CoherentRows.good_app (R S : CoherentRows) (hR : R.Good) (hS : S.Good) :
    (R.app S).Good :=
  LaverGap.good_periods_app R.periodTrace S.periodTrace (R.app S).periodTrace hR hS
    (fun _ hx => R.preserves_coherence hx) (fun _ hx => S.preserves_coherence hx) (R.row_ld S)

theorem CoherentRows.good_one : CoherentRows.one.Good := by
  intro r
  refine ⟨r+1,?_⟩
  change r < CoherentRows.one.periodExponent (r+1)
  rw [CoherentRows.period_top _ _ rfl]
  omega

theorem CoherentRows.good_comp (R S : CoherentRows) (hR : R.Good) (hS : S.Good) :
    (R.comp S).Good := by
  intro r
  obtain ⟨n, hn⟩ := hS r
  obtain ⟨s, hs⟩ := LaverGap.crossing_exists S.periodTrace r n hn
  obtain ⟨m, hm⟩ := hR s
  obtain ⟨j, hj⟩ := LaverGap.crossing_exists R.periodTrace s m hm
  let x := LaverGap.powerResidue r
  have hx : LaverGap.Coherent x := LaverGap.power_coherent r
  have hr : LaverGap.HasRank x r := LaverGap.power_rank r
  have hSx := LaverGap.rank_transport S.periodTrace hs hx hr
  have hRSx := LaverGap.rank_transport R.periodTrace hj (S.preserves_coherence hx) hSx
  have hne : (R.comp S).periodTrace.row (j+1) (x (j+1)) ≠ 0 := by
    rw [R.row_comp]
    intro he
    have h := (hRSx (j+1)).mp he
    omega
  refine ⟨j+1,?_⟩
  by_cases h : (R.comp S).periodTrace.p (j+1) ≤ r
  · have hz : (R.comp S).periodTrace.row (j+1) (x (j+1)) = 0 := by
      rw [(R.comp S).periodTrace.zero,
        hx _ _ ((R.comp S).periodTrace.bounded (j+1))]
      exact (hr _).mpr h
    exact False.elim (hne hz)
  · omega

theorem CoherentRows.exists_crossing (R : CoherentRows) (h : R.Good) (r : Nat) :
    ∃ j, LaverGap.Crossing R.periodTrace r j := by
  obtain ⟨n, hn⟩ := h r
  exact LaverGap.crossing_exists R.periodTrace r n hn

noncomputable def CoherentRows.action (R : CoherentRows) (h : R.Good) (r : Nat) : Nat :=
  Classical.choose (R.exists_crossing h r)

theorem CoherentRows.action_cross (R : CoherentRows) (h : R.Good) (r : Nat) :
    LaverGap.Crossing R.periodTrace r (R.action h r) :=
  Classical.choose_spec (R.exists_crossing h r)

theorem CoherentRows.action_comp (R S : CoherentRows) (hR : R.Good) (hS : S.Good)
    (r : Nat) :
    (R.comp S).action (R.good_comp S hR hS) r = R.action hR (S.action hS r) := by
  let x := LaverGap.powerResidue r
  have hx : LaverGap.Coherent x := LaverGap.power_coherent r
  have hr : LaverGap.HasRank x r := LaverGap.power_rank r
  have hs := LaverGap.rank_transport S.periodTrace (S.action_cross hS r) hx hr
  have hrs := LaverGap.rank_transport R.periodTrace (R.action_cross hR (S.action hS r))
    (S.preserves_coherence hx) hs
  have hc := LaverGap.rank_transport (R.comp S).periodTrace
    ((R.comp S).action_cross (R.good_comp S hR hS) r) hx hr
  have he : (fun n => (R.comp S).periodTrace.row n (x n)) =
      fun n => R.periodTrace.row n (S.periodTrace.row n (x n)) :=
    funext (fun n => R.row_comp S n (x n))
  rw [he] at hc
  exact LaverGap.rank_unique hc hrs

theorem CoherentRows.action_app (R S : CoherentRows) (hR : R.Good) (hS : S.Good)
    (r : Nat) :
    (R.app S).action (R.good_app S hR hS) (R.action hR r) =
      R.action hR (S.action hS r) := by
  let x := LaverGap.powerResidue r
  have hx : LaverGap.Coherent x := LaverGap.power_coherent r
  have hr : LaverGap.HasRank x r := LaverGap.power_rank r
  exact LaverGap.action_braid_rank R.periodTrace S.periodTrace (R.app S).periodTrace
    (R.action_cross hR r) (S.action_cross hS r)
    ((R.app S).action_cross (R.good_app S hR hS) (R.action hR r))
    (R.action_cross hR (S.action hS r)) hx hr
    (R.preserves_coherence hx) (S.preserves_coherence hx)
    (fun n => R.row_ld S n (x n))

theorem CoherentRows.one_value (n : Nat) : CoherentRows.one.value n=0 :=
  (CoherentRows.one.value_zero n).mpr rfl

theorem CoherentRows.hasrank_if_nonzero (R : CoherentRows) :
    ∀ n, R.value n≠0 → ∃ r, LaverGap.HasRank R.value r := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h : R.value 0 < 1 := (cycle (R.a 0)).isLt
    exact False.elim (hn (by omega))
  | succ n ih =>
    intro hn
    by_cases hzero : R.value n=0
    · refine ⟨n,?_⟩
      intro k
      constructor
      · intro hz
        by_cases h : k≤n
        · exact h
        · have he := R.value_coherent (n+1) k (by omega)
          rw [hz, Nat.zero_mod] at he
          exact False.elim (hn he.symm)
      · intro hk
        have he := R.value_coherent k n hk
        rw [hzero, Nat.zero_mod] at he
        exact he.symm
    · exact ih hzero

theorem CoherentRows.hasrank_nonidentity (R : CoherentRows) (h : R≠CoherentRows.one) :
    ∃ r, LaverGap.HasRank R.value r := by
  classical
  by_cases hn : ∃ n, R.value n≠0
  · obtain ⟨n,hn⟩ := hn
    exact R.hasrank_if_nonzero n hn
  · exfalso
    apply h
    apply CoherentRows.ext'
    intro n
    apply (R.value_zero n).mp
    by_cases hz : R.value n=0
    · exact hz
    · exact False.elim (hn ⟨n,hz⟩)

noncomputable def CoherentRows.crit (R : CoherentRows) : Nat := by
  classical
  exact if h : R≠CoherentRows.one then Classical.choose (R.hasrank_nonidentity h) else 0

theorem CoherentRows.crit_rank (R : CoherentRows) (h : R≠CoherentRows.one) :
    LaverGap.HasRank R.value R.crit := by
  unfold CoherentRows.crit
  rw [dif_pos h]
  exact Classical.choose_spec (R.hasrank_nonidentity h)

theorem CoherentRows.critical_app_eq (R S : CoherentRows) (hR : R.Good)
    (hS : S≠CoherentRows.one) :
    R.app S≠CoherentRows.one ∧ (R.app S).crit=R.action hR S.crit := by
  have h := R.critical_app S (S.crit_rank hS) (R.action_cross hR S.crit)
  have hn : R.app S≠CoherentRows.one := by
    intro he
    rw [he] at h
    have hz := (h (R.action hR S.crit+1)).mp (CoherentRows.one_value _)
    omega
  exact ⟨hn,LaverGap.rank_unique ((R.app S).crit_rank hn) h⟩

#print axioms CoherentRows.good_app
#print axioms CoherentRows.good_comp
#print axioms CoherentRows.action_comp
#print axioms CoherentRows.action_app
#print axioms CoherentRows.critical_app_eq
end LaverTools.FiniteLD.Doubling
