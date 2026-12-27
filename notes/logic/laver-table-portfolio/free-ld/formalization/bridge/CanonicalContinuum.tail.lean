namespace LaverTools.FiniteLD.Doubling

/-- Prefix coding with a leading binary 1. Thus codes at different depths
    occupy disjoint dyadic bands; distinct streams share only finitely many
    codes. -/
def streamCode (x : Nat→Bool) : Nat→Nat
  | 0 => 1
  | n+1 => 2*streamCode x n + if x n then 1 else 0

theorem streamCode_bounds (x : Nat→Bool) (n : Nat) :
    2^n≤streamCode x n ∧ streamCode x n<2^(n+1) := by
  induction n with
  | zero => change 1≤1 ∧ 1<2; decide
  | succ n ih =>
    change 2^(n+1) ≤ 2*streamCode x n+(if x n then 1 else 0) ∧
      2*streamCode x n+(if x n then 1 else 0)<2^(n+1+1)
    rw [Nat.pow_succ 2 (n+1),Nat.pow_succ 2 n]
    cases x n <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem streamCode_step (x : Nat→Bool) (n : Nat) :
    streamCode x n<streamCode x (n+1) := by
  have h := (streamCode_bounds x n).2
  have h' := (streamCode_bounds x (n+1)).1
  omega

theorem streamCode_strict (x : Nat→Bool) (i j : Nat) (h : i<j) :
    streamCode x i<streamCode x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · rw [he]; exact streamCode_step x j
    · exact Nat.lt_trans (ih (by omega)) (streamCode_step x j)

theorem streamCode_same_depth {x y : Nat→Bool} {m n : Nat}
    (h : streamCode x m=streamCode y n) : m=n := by
  by_cases hmn : m<n
  · have h1 := (streamCode_bounds x m).2
    have h2 := (streamCode_bounds y n).1
    have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : m+1≤n)
    omega
  · by_cases hnm : n<m
    · have h1 := (streamCode_bounds y n).2
      have h2 := (streamCode_bounds x m).1
      have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : n+1≤m)
      omega
    · omega

theorem streamCode_same_prefix {x y : Nat→Bool} (n : Nat)
    (he : streamCode x n=streamCode y n) : ∀ i, i<n → x i=y i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    change 2*streamCode x n+(if x n then 1 else 0)=
      2*streamCode y n+(if y n then 1 else 0) at he
    have hprev : streamCode x n=streamCode y n := by
      cases hx : x n <;> cases hy : y n <;>
        simp only [hx,hy,Bool.false_eq_true,if_false,if_true] at he <;> omega
    have hbit : x n=y n := by
      cases hx : x n <;> cases hy : y n <;>
        simp only [hx,hy,Bool.false_eq_true,if_false,if_true] at he ⊢ <;>
        first | rfl | omega
    by_cases h : i=n
    · rwa [h]
    · exact ih hprev i (by omega)

theorem streamCode_almost_disjoint (x y : Nat→Bool) (hne : x≠y) :
    ∃ N, ∀ z, N≤z → (∃ m, streamCode x m=z) → (∃ n, streamCode y n=z) → False := by
  classical
  have hh : ∃ k, x k≠y k := by
    by_cases h : ∃ k, x k≠y k
    · exact h
    · exfalso
      apply hne
      funext k
      by_cases he : x k=y k
      · exact he
      · exact False.elim (h ⟨k,he⟩)
  obtain ⟨k,hk⟩ := hh
  refine ⟨2^(k+1),?_⟩
  rintro z hz ⟨m,hm⟩ ⟨n,hn⟩
  have he := hm.trans hn.symm
  have hmn := streamCode_same_depth he
  subst n
  have hkm : k<m := by
    by_cases h : k<m
    · exact h
    · have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : m+1≤k+1)
      have hb := (streamCode_bounds x m).2
      omega
  exact hk (streamCode_same_prefix m he k hkm)

/-- Explicit continuum-indexed family in the actual canonical inverse
    limit, assuming ordinary LT. No higher set-theoretic axiom is a premise. -/
noncomputable def streamGenerators (h : LT) (x : Nat→Bool) : GoodRow :=
  enumeratedGenerators h streamCode x

theorem canonical_stream_family_free (h : LT)
    (u v : C1ColoredComparison.ColoredTree (Nat→Bool)) :
    u.eval GoodRow.app (streamGenerators h)=v.eval GoodRow.app (streamGenerators h) ↔
      ∃ w, C1ColoredComparison.ColoredTree.Fwd u w ∧ C1ColoredComparison.ColoredTree.Fwd v w := by
  apply canonical_enumerated_family_free h streamCode streamCode_strict
    (fun x => ⟨0,by change 0<1; decide⟩) streamCode_almost_disjoint

/-- In particular different streams have different actual generator values. -/
theorem streamGenerators_injective (h : LT) {x y : Nat→Bool}
    (he : streamGenerators h x=streamGenerators h y) : x=y := by
  classical
  by_cases hne : x=y
  · exact hne
  · exfalso
    have hsep := enumeratedGenerators_separated h streamCode streamCode_strict
      (fun x => ⟨0,by change 0<1; decide⟩) streamCode_almost_disjoint
    have h := hsep x y hne GoodRow.one (streamGenerators h x) (streamGenerators h y)
      (by change RightReach (GoodRow.one.app (streamGenerators h x)) (streamGenerators h x)
          rw [show GoodRow.one.app (streamGenerators h x)=streamGenerators h x from
        canonicalGoodAlgebra.one_app _]; exact RightReach.refl _)
      (by change RightReach (GoodRow.one.app (streamGenerators h y)) (streamGenerators h y)
          rw [show GoodRow.one.app (streamGenerators h y)=streamGenerators h y from
        canonicalGoodAlgebra.one_app _]; exact RightReach.refl _)
    exact h he

#print axioms canonical_stream_family_free
#print axioms streamGenerators_injective
end LaverTools.FiniteLD.Doubling
