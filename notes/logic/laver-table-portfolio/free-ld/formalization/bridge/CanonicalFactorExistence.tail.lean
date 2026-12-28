namespace LaverTools.FiniteLD.Doubling

/-- Generic finite maximum extraction for a bounded natural-valued property.
    No finite generation assumption is required. -/
theorem bounded_max_witness {α : Type} (P : α→Prop) (v : α→Nat)
    (N : Nat) (hb : ∀ x, P x → v x≤N) (hn : ∃ x, P x) :
    ∃ z, P z ∧ ∀ x, P x → v x≤v z := by
  classical
  induction N with
  | zero =>
    obtain ⟨z,hz⟩ := hn
    exact ⟨z,hz,fun x hx => by have h1 := hb x hx; omega⟩
  | succ N ih =>
    by_cases h : ∃ z, P z ∧ v z=N+1
    · obtain ⟨z,hz,hv⟩ := h
      exact ⟨z,hz,fun x hx => by rw [hv]; exact hb x hx⟩
    · apply ih
      intro x hx
      have hv := hb x hx
      by_cases he : v x=N+1
      · exact False.elim (h ⟨x,hx,he⟩)
      · omega

/-- Residue of rank composition is at least the left residue in the
    ordinary residue ordering. This uses finite row growth, not a global
    monotonicity of application in its left argument. -/
theorem rankComp_residue_ge {n : Nat} {op : Rank n→Rank n→Rank n}
    (L : Laws op) (a b : Rank n) :
    (cycle a).val≤(cycle (rankComp op a b)).val := by
  by_cases ha : a.val<n
  · change (cycle a).val≤(cycle (back (op a (cycle b)))).val
    rw [cycle_back]
    have hg := growth L a (cycle b) ha
    rw [cycle_val_mod,Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : a=top n := Fin.ext (by have := a.isLt; simp [top]; omega)
    rw [he]
    simp [cycle,top,first]

/-- Exact finite mod-four color, from unconditional adjacent projection. -/
theorem finite_factor_high_iff_color (n : Nat) (hn : 2≤n) (e : FactorExpr) :
    (cycle ((finiteFactorModel n).eval e)).val%4=0 ↔ colorModel.eval e=FactorColor.I := by
  rw [finite_factor_residue_color_unconditional n hn e]
  cases colorModel.eval e <;> decide

theorem finite_factor_low_of_color (n : Nat) (hn : 2≤n) (e : FactorExpr)
    (he : colorModel.eval e≠FactorColor.I) :
    (cycle ((finiteFactorModel n).eval e)).val%4=2 := by
  rw [finite_factor_residue_color_unconditional n hn e]
  cases hc : colorModel.eval e
  · exact False.elim (he hc)
  · decide
  · decide

/-- Existence of a finite canonical high factor witness at every n≥2,
    without any LT hypothesis. The
    max-residue high factor itself serves for both outputs. -/
theorem canonical_finite_witness_exists (n : Nat) (hn : 2≤n) :
    ∃ e f : FactorExpr, FiniteFactorWitness n e f := by
  let F := finiteFactorModel n
  let P : FactorExpr→Prop := fun e => (cycle (F.eval e)).val%4=0
  let V : FactorExpr→Nat := fun e => (cycle (F.eval e)).val
  have hb : ∀ e, P e → V e≤canonicalRank n := by
    intro e _
    have h := (cycle (F.eval e)).isLt
    exact Nat.le_of_lt_succ h
  have hp : ∃ e, P e := ⟨.I,(finite_factor_high_iff_color n hn .I).mpr rfl⟩
  obtain ⟨zt,hzt,hmax⟩ := bounded_max_witness P V (canonicalRank n) hb hp
  let z := F.eval zt
  let p := finiteP n
  let q := finiteQ n
  have hzc : colorModel.eval zt=FactorColor.I :=
    (finite_factor_high_iff_color n hn zt).mp hzt
  have absorb (e : FactorExpr) (he : colorModel.eval e=FactorColor.I) :
      F.comp z (F.eval e)=z := by
    have hhigh : P (.comp zt e) := by
      apply (finite_factor_high_iff_color n hn (.comp zt e)).mpr
      change (colorModel.eval zt).comp (colorModel.eval e)=FactorColor.I
      rw [hzc,he]
      rfl
    have hle := hmax (.comp zt e) hhigh
    change (cycle (F.comp z (F.eval e))).val≤(cycle z).val at hle
    have hge := rankComp_residue_ge (canonical_laws n) z (F.eval e)
    have heq := Nat.le_antisymm hle hge
    exact cycle_injective (Fin.ext heq)
  have zpp : F.comp z (F.app p p)=z := absorb (.app .P .P) rfl
  have zpq : F.comp z (F.app p q)=z := absorb (.app .P .Q) rfl
  have zqp : F.comp z (F.app q p)=z := absorb (.app .Q .P) rfl
  have zqq : F.comp z (F.app q q)=z := absorb (.app .Q .Q) rfl
  have zpz : F.comp z (F.app p z)=z := absorb (.app .P zt) rfl
  have zqz : F.comp z (F.app q z)=z := absorb (.app .Q zt) rfl
  let u := F.comp z p
  let v := F.comp z q
  have braid (a b : Rank (canonicalRank n)) : F.comp a b=F.comp (F.app a b) a :=
    rankComp_braid (canonical_laws n) a b
  have up : F.comp u p=u := by
    dsimp [u]
    rw [F.comp_assoc,braid p p,← F.comp_assoc,zpp]
  have uq : F.comp u q=u := by
    dsimp [u]
    rw [F.comp_assoc,braid p q,← F.comp_assoc,zpq]
  have uz : F.comp u z=u := by
    dsimp [u]
    rw [F.comp_assoc,braid p z,← F.comp_assoc,zpz]
  have vp : F.comp v p=v := by
    dsimp [v]
    rw [F.comp_assoc,braid q p,← F.comp_assoc,zqp]
  have vq : F.comp v q=v := by
    dsimp [v]
    rw [F.comp_assoc,braid q q,← F.comp_assoc,zqq]
  have vz : F.comp v z=v := by
    dsimp [v]
    rw [F.comp_assoc,braid q z,← F.comp_assoc,zqz]
  have uid : F.comp u u=u := by
    change F.comp u (F.comp z p)=u
    rw [← F.comp_assoc,uz,up]
  have vid : F.comp v v=v := by
    change F.comp v (F.comp z q)=v
    rw [← F.comp_assoc,vz,vq]
  have hu : (cycle u).val%4=2 := by
    apply finite_factor_low_of_color n hn (.comp zt .P)
    change (colorModel.eval zt).comp FactorColor.R≠FactorColor.I
    rw [hzc]
    decide
  have hv : (cycle v).val%4=2 := by
    apply finite_factor_low_of_color n hn (.comp zt .Q)
    change (colorModel.eval zt).comp FactorColor.B≠FactorColor.I
    rw [hzc]
    decide
  have heu := canonical_idempotent_res2_unique n hn u hu uid
  have hev := canonical_idempotent_res2_unique n hn v hv vid
  have huv : u=v := cycle_injective (Fin.ext (heu.trans hev.symm))
  exact ⟨zt,zt,hzt,hzt,huv⟩

/-- Once existence is proved, a minimum combined tree size is available at
    every finite level n≥2 without LT, by a bounded least-witness argument. -/
theorem canonical_finite_minimum_exists (n : Nat) (hn : 2≤n) :
    ∃ m, FactorMinimumSpec n m := by
  obtain ⟨e,f,hw⟩ := canonical_finite_witness_exists n hn
  let Q (m : Nat) := ∃ e f, FiniteFactorWitness n e f ∧ e.size+f.size=m
  have hpos : 0<e.size+f.size := by have := e.size_pos; omega
  obtain ⟨m,hm,_,hQ,hmin⟩ := leastPositive Q (e.size+f.size) hpos ⟨e,f,hw,rfl⟩
  refine ⟨m,hQ,?_⟩
  intro e f hw
  by_cases he : m≤e.size+f.size
  · exact he
  · have hp : 0<e.size+f.size := by have := e.size_pos; omega
    exact False.elim (hmin _ hp (by omega) ⟨e,f,hw,rfl⟩)

/-- Complete forward implication to unbounded actual finite minimum
    witness complexity, with existence supplied by the preceding theorem. -/
theorem LT_factor_minima_exist_unbounded (h : LT) :
    (∀ n, 2≤n → ∃ m, FactorMinimumSpec n m) ∧
    (∀ L, ∃ B, 2≤B ∧ ∀ n, B≤n → ∀ m, FactorMinimumSpec n m → L<m) := by
  refine ⟨canonical_finite_minimum_exists,?_⟩
  intro L
  obtain ⟨B,hB,hno⟩ := canonical_factor_no_bounded_witness h L
  refine ⟨B,hB,?_⟩
  intro n hn m hm
  obtain ⟨e,f,hw,hs⟩ := hm.1
  by_cases hc : L<m
  · exact hc
  · exact False.elim (hno n hn e f (by omega) hw)

#print axioms canonical_finite_witness_exists
#print axioms LT_factor_minima_exist_unbounded
end LaverTools.FiniteLD.Doubling
