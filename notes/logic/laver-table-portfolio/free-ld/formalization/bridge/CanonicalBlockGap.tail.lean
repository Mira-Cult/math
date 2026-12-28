namespace LaverTools.FiniteLD.Doubling

theorem GoodRow.action_ge (a : GoodRow) (x : Nat) : x≤a.J x := by
  induction x with
  | zero => omega
  | succ x ih => have hs := a.strict_mono x (x+1) (by omega); omega

theorem blockGenerator_nonidentity (h : LT) (ex : Nat → Nat) (i : Nat) (he : 0<ex i) :
    blockGenerator h ex≠GoodRow.one := by
  intro hbad
  have hh := blockGenerator_split h ex i
  have hm : kappa h i<(blockGenerator h ex).J (kappa h i) := by
    rw [hh,goodRow_comp_action,blockTail_moves_at]
    exact Nat.lt_of_lt_of_le (kappa_strict h (by omega)) ((prefixProduct (blockFactors h ex) i).action_ge _)
  rw [hbad,goodRow_one_action] at hm
  omega

theorem canonical_prefixes_nonidentity (a : GoodRow) (xs : List GoodRow)
    (ha : a≠GoodRow.one) (hx : ∀ x ∈ xs, x≠GoodRow.one) :
    ∀ y ∈ canonicalGoodAlgebra.prefixes a xs, y≠GoodRow.one := by
  induction xs generalizing a with
  | nil =>
    intro y hy
    simp [LaverGap.GoodAlgebra.prefixes] at hy
    rwa [hy]
  | cons x xs ih =>
    intro y hy
    simp only [LaverGap.GoodAlgebra.prefixes,List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ha
    · have h := canonicalGoodAlgebra.critical_app a x (hx x (by simp))
      exact ih (a.app x) h.1 (fun z hz => hx z (by simp [hz])) y hy

theorem canonical_prefixes_bound (a : GoodRow) (xs : List GoodRow) :
    ∃ B, ∀ y ∈ canonicalGoodAlgebra.prefixes a xs, y.cr < B := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a.cr+1,?_⟩
    intro y hy
    simp [LaverGap.GoodAlgebra.prefixes] at hy
    rw [hy]; omega
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := ih (a.app x)
    refine ⟨max (a.cr+1) B,?_⟩
    intro y hy
    simp only [LaverGap.GoodAlgebra.prefixes,List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · have h := hB y hy
      omega

/-- Actual gap for any finite application path and any nonempty block, when
    its endpoint is above every prefix critical rank. -/
theorem blockGenerator_gap (h : LT) (ex : Nat → Nat) (i : Nat) (hi : 0<i)
    (he : 0<ex i) (xs : List GoodRow)
    (hp : ∀ y ∈ canonicalGoodAlgebra.prefixes (blockGenerator h ex) xs,
      y≠GoodRow.one ∧ y.cr<kappa h (i+blockCount ex i)) :
    ∀ y ∈ canonicalGoodAlgebra.prefixes (blockGenerator h ex) xs,
      canonicalGoodAlgebra.Avoid y (kappa h (i+blockCount ex i))
        (kappa h (i+blockCount ex i+ex i)) := by
  let l := prefixProduct (blockFactors h ex) i
  let t := blockTail h ex i
  have hd := blockGenerator_gap_data h ex i he
  change t≠GoodRow.one ∧ t.cr=kappa h i ∧ l.J t.cr=kappa h (i+blockCount ex i) ∧
    l.J (t.J t.cr)=kappa h (i+blockCount ex i+ex i) at hd
  have hsplit : blockGenerator h ex=l.comp t := blockGenerator_split h ex i
  have hpos : 0<l.J t.cr := by rw [hd.2.2.1]; have hc := kappa_cofinal h (i+blockCount ex i); omega
  have hp' : ∀ y ∈ canonicalGoodAlgebra.prefixes (l.comp t) xs,
      canonicalGoodAlgebra.CriticalBelow y (l.J t.cr) := by
    intro y hy
    change y≠GoodRow.one ∧ y.cr<l.J t.cr
    rw [hd.2.2.1]
    exact hp y (by rwa [hsplit])
  have hg := canonical_alternate_copy_gap l t hd.1 hpos xs hp'
  rw [hd.2.2.1,hd.2.2.2,← hsplit] at hg
  exact hg

/-- Prefix condition is automatic beyond one finite bound for a fixed path
    of nonidentity factors, provided the generator is nonidentity. -/
theorem blockGenerator_eventual_gaps (h : LT) (ex : Nat → Nat) (i0 : Nat) (he0 : 0<ex i0)
    (xs : List GoodRow) (hx : ∀ x ∈ xs, x≠GoodRow.one) :
    ∃ B, ∀ i, B≤i → 0<ex i →
      ∀ y ∈ canonicalGoodAlgebra.prefixes (blockGenerator h ex) xs,
        canonicalGoodAlgebra.Avoid y (kappa h (i+blockCount ex i))
          (kappa h (i+blockCount ex i+ex i)) := by
  obtain ⟨B,hB⟩ := canonical_prefixes_bound (blockGenerator h ex) xs
  have hne := canonical_prefixes_nonidentity (blockGenerator h ex) xs
    (blockGenerator_nonidentity h ex i0 he0) hx
  refine ⟨max 1 B,?_⟩
  intro i hi he
  apply blockGenerator_gap h ex i (by omega) he xs
  intro y hy
  have hb := hB y hy
  have hk := kappa_cofinal h (i+blockCount ex i)
  exact ⟨hne y hy,by omega⟩

/-- Conditional transported version: the LL distribution identity is
    explicitly supplied for the selected decomposition. It is not assumed
    in any unconditional theorem above. -/
theorem blockGenerator_transported_gap (h : LT) (a : GoodRow) (ex : Nat → Nat)
    (i : Nat) (hi : 0<i) (he : 0<ex i) (xs : List GoodRow)
    (hsplit : a.app (blockGenerator h ex) =
      (a.app (prefixProduct (blockFactors h ex) i)).comp (a.app (blockTail h ex i)))
    (hp : ∀ y ∈ canonicalGoodAlgebra.prefixes (a.app (blockGenerator h ex)) xs,
      y≠GoodRow.one ∧ y.cr<a.J (kappa h (i+blockCount ex i))) :
    ∀ y ∈ canonicalGoodAlgebra.prefixes (a.app (blockGenerator h ex)) xs,
      canonicalGoodAlgebra.Avoid y (a.J (kappa h (i+blockCount ex i)))
        (a.J (kappa h (i+blockCount ex i+ex i))) := by
  let l := prefixProduct (blockFactors h ex) i
  let t := blockTail h ex i
  have hd := blockGenerator_gap_data h ex i he
  change t≠GoodRow.one ∧ t.cr=kappa h i ∧ l.J t.cr=kappa h (i+blockCount ex i) ∧
    l.J (t.J t.cr)=kappa h (i+blockCount ex i+ex i) at hd
  have hc := canonicalGoodAlgebra.critical_app a t hd.1
  change a.app t≠GoodRow.one ∧ (a.app t).cr=a.J t.cr at hc
  have eδ : (a.app l).J (a.app t).cr=a.J (kappa h (i+blockCount ex i)) := by
    rw [hc.2]
    have ha := canonicalGoodAlgebra.app_action a l t.cr
    change (a.app l).J (a.J t.cr)=a.J (l.J t.cr) at ha
    rw [ha,hd.2.2.1]
  have eμ : (a.app l).J ((a.app t).J (a.app t).cr)=a.J (kappa h (i+blockCount ex i+ex i)) := by
    rw [hc.2]
    have h1 := canonicalGoodAlgebra.app_action a t t.cr
    have h2 := canonicalGoodAlgebra.app_action a l (t.J t.cr)
    change (a.app t).J (a.J t.cr)=a.J (t.J t.cr) at h1
    change (a.app l).J (a.J (t.J t.cr))=a.J (l.J (t.J t.cr)) at h2
    rw [h1,h2,hd.2.2.2]
  have hpos : 0<(a.app l).J (a.app t).cr := by
    rw [eδ]
    have hk := kappa_cofinal h (i+blockCount ex i)
    have ha := a.action_ge (kappa h (i+blockCount ex i))
    omega
  have hp' : ∀ y ∈ canonicalGoodAlgebra.prefixes ((a.app l).comp (a.app t)) xs,
      canonicalGoodAlgebra.CriticalBelow y ((a.app l).J (a.app t).cr) := by
    intro y hy
    change y≠GoodRow.one ∧ y.cr<(a.app l).J (a.app t).cr
    rw [eδ]
    exact hp y (by rwa [hsplit])
  have hg := canonical_alternate_copy_gap (a.app l) (a.app t) hc.1 hpos xs hp'
  rw [eδ,eμ,← hsplit] at hg
  exact hg

#print axioms blockGenerator_eventual_gaps
#print axioms blockGenerator_transported_gap
end LaverTools.FiniteLD.Doubling
