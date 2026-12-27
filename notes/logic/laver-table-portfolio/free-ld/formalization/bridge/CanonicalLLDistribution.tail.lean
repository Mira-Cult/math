namespace LaverTools.FiniteLD.Doubling

/-- The top label is a right zero. Derived from exact finite row periods. -/
theorem rank_right_top {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a : Rank n) : op a (top n)=top n := by
  by_cases h : a.val<n
  · obtain ⟨m,_,⟨S⟩⟩ := actual_image L a h
    have he := pred_mod_of_dvd (q:=m+1) (M:=n+1) (by omega) S.width_dvd
    have hh := (S.phase_top L h n).mpr (by simpa using he)
    have ht : natColumn n n=top n := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [ht] at hh
    exact Fin.ext hh
  · have ht : a=top n := Fin.ext (by have := a.isLt; simp [top]; omega)
    rw [ht]
    exact top_row L n (by omega)

/-- Finite application preserves LL composition. This is the downward
    induction of Dougherty–Jech, Theorem 3.1', arXiv:math/9209202. -/
theorem rank_app_comp {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a b c : Rank n) :
    op a (rankComp op b c)=rankComp op (op a b) (op a c) := by
  suffices core : ∀ d, ∀ b : Rank n, n-b.val=d → ∀ c : Rank n,
      op a (rankComp op b c)=rankComp op (op a b) (op a c) by
    exact core _ b rfl c
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b hd c
    by_cases hb : b.val<n
    · have hg := growth L b c hb
      have hsmall : n-(op b c).val<d := by have h := (op b c).isLt; omega
      calc
        op a (rankComp op b c) = op a (rankComp op (op b c) b) :=
          congrArg (op a) (rankComp_braid L b c)
        _ = rankComp op (op a (op b c)) (op a b) :=
          ih _ hsmall (op b c) rfl b
        _ = rankComp op (op (op a b) (op a c)) (op a b) := by rw [L.ld]
        _ = rankComp op (op a b) (op a c) :=
          (rankComp_braid L (op a b) (op a c)).symm
    · have he : b=top n := Fin.ext (by have := b.isLt; simp [top]; omega)
      rw [he,rankComp_one_left L,rank_right_top L,rankComp_one_left L]

theorem GoodRow.app_comp (a b c : GoodRow) : a.app (b.comp c)=(a.app b).comp (a.app c) :=
  Subtype.ext (CoherentRows.ext' (fun e => rank_app_comp (canonical_laws e) (a.val.a e) (b.val.a e) (c.val.a e)))

/-- Every transported generator split required by §3 is now actual, not an
    additional hypothesis. -/
theorem blockGenerator_transported_split (h : LT) (a : GoodRow) (ex : Nat → Nat) (i : Nat) :
    a.app (blockGenerator h ex)=
      (a.app (prefixProduct (blockFactors h ex) i)).comp (a.app (blockTail h ex i)) := by
  rw [blockGenerator_split h ex i,GoodRow.app_comp]

theorem blockGenerator_eventual_transported_gaps (h : LT) (a : GoodRow) (ex : Nat → Nat)
    (i0 : Nat) (he0 : 0<ex i0) (xs : List GoodRow)
    (hx : ∀ x ∈ xs, x≠GoodRow.one) :
    ∃ B, ∀ i, B≤i → 0<ex i →
      ∀ y ∈ canonicalGoodAlgebra.prefixes (a.app (blockGenerator h ex)) xs,
        canonicalGoodAlgebra.Avoid y (a.J (kappa h (i+blockCount ex i)))
          (a.J (kappa h (i+blockCount ex i+ex i))) := by
  obtain ⟨B,hB⟩ := canonical_prefixes_bound (a.app (blockGenerator h ex)) xs
  have hne := canonical_prefixes_nonidentity (a.app (blockGenerator h ex)) xs
    ((canonicalGoodAlgebra.critical_app a (blockGenerator h ex)
      (blockGenerator_nonidentity h ex i0 he0)).1) hx
  refine ⟨max 1 B,?_⟩
  intro i hi he
  apply blockGenerator_transported_gap h a ex i (by omega) he xs
    (blockGenerator_transported_split h a ex i)
  intro y hy
  have hb := hB y hy
  have hk := kappa_cofinal h (i+blockCount ex i)
  have ha := a.action_ge (kappa h (i+blockCount ex i))
  exact ⟨hne y hy,by omega⟩

#print axioms GoodRow.app_comp
#print axioms blockGenerator_eventual_transported_gaps
end LaverTools.FiniteLD.Doubling
