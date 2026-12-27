namespace LaverTools.FiniteLD.Doubling

def indexEx (s : Nat → Nat) : Nat → Nat
  | 0 => s 0
  | i+1 => s (i+1)-s i-1

theorem indexEx_count (s : Nat → Nat) (hs : ∀ i j, i<j → s i<s j) (i : Nat) :
    blockCount (indexEx s) (i+1)=s i-i := by
  induction i with
  | zero => simp [blockCount,indexEx]
  | succ i ih =>
    change blockCount (indexEx s) (i+1)+(s (i+1)-s i-1)=s (i+1)-(i+1)
    rw [ih]
    have hi := LaverGap.nat_strict_cofinal s hs i
    have hh := hs i (i+1) (by omega)
    omega

theorem indexEx_left_endpoint (s : Nat → Nat) (hs : ∀ i j, i<j → s i<s j) (i : Nat) :
    i+1+blockCount (indexEx s) (i+1)=s i+1 := by
  rw [indexEx_count s hs i]
  have hi := LaverGap.nat_strict_cofinal s hs i
  omega

theorem indexEx_right_endpoint (s : Nat → Nat) (hs : ∀ i j, i<j → s i<s j) (i : Nat) :
    i+1+blockCount (indexEx s) (i+1)+indexEx s (i+1)=s (i+1) := by
  rw [indexEx_left_endpoint s hs i]
  change s i+1+(s (i+1)-s i-1)=s (i+1)
  have hh := hs i (i+1) (by omega)
  omega

theorem increasing_band_cover (u : Nat → Nat) (hu : ∀ i j, i<j → u i<u j)
    (z : Nat) (hz : u 0≤z) : ∃ j, u j≤z ∧ z<u (j+1) := by
  have hN : ∃ N, z<u N := ⟨z+1, Nat.lt_of_lt_of_le (by omega) (LaverGap.nat_strict_cofinal u hu (z+1))⟩
  obtain ⟨N,hN⟩ := hN
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : z<u N
    · exact ih h
    · exact ⟨N,by omega,hN⟩

noncomputable def transportedBoundary (h : LT) (a : GoodRow) (j : Nat) : Nat := a.J (kappa h j)

theorem transportedBoundary_strict (h : LT) (a : GoodRow) :
    ∀ i j, i<j → transportedBoundary h a i<transportedBoundary h a j :=
  fun i j hlt => a.strict_mono (kappa h i) (kappa h j) (kappa_strict h hlt)

theorem strict_to_mono (f : Nat → Nat) (hf : ∀ i j, i<j → f i<f j) {i j : Nat}
    (h : i≤j) : f i≤f j := by
  by_cases he : i=j
  · rw [he]
    exact Nat.le_refl _
  · exact Nat.le_of_lt (hf i j (by omega))

/-- For any strictly increasing enumeration s, every fixed iterated
    application path from a*K_s eventually has range only in transported
    bands indexed by s. Empty blocks are never passed to the gap lemma. -/
theorem generator_tail_bands (h : LT) (a : GoodRow) (s : Nat → Nat)
    (hs : ∀ i j, i<j → s i<s j) (i0 : Nat) (he0 : 0<indexEx s i0)
    (xs : List GoodRow) (hx : ∀ x ∈ xs, x≠GoodRow.one) :
    ∃ cut, ∀ y ∈ canonicalGoodAlgebra.prefixes (a.app (blockGenerator h (indexEx s))) xs,
      LaverGap.TailBands (transportedBoundary h a) y.J (fun j => ∃ i, s i=j) cut := by
  obtain ⟨B,hB⟩ := blockGenerator_eventual_transported_gaps h a (indexEx s) i0 he0 xs hx
  let b := transportedBoundary h a
  have hb := transportedBoundary_strict h a
  refine ⟨b (s B),?_⟩
  intro y hy x hxcut
  let z := y.J x
  have hbase : b 0≤z := Nat.le_trans (strict_to_mono b hb (Nat.zero_le _)) hxcut
  obtain ⟨j,hj,hj'⟩ := increasing_band_cover b hb z hbase
  have hjB : s B≤j := by
    by_cases h : j<s B
    · have hh := strict_to_mono b hb (show j+1≤s B by omega)
      omega
    · omega
  have hs0 : s 0≤j := Nat.le_trans (strict_to_mono s hs (Nat.zero_le _)) hjB
  obtain ⟨i,hi,hi'⟩ := increasing_band_cover s hs j hs0
  have hiB : B≤i := by
    by_cases h : i<B
    · have hh := strict_to_mono s hs (show i+1≤B by omega)
      omega
    · omega
  refine ⟨j,?_,hj,hj'⟩
  by_cases he : s i=j
  · exact ⟨i,he⟩
  · exfalso
    have hh : s i<j := by omega
    have hmult : 0<indexEx s (i+1) := by
      change 0<s (i+1)-s i-1
      omega
    have hgap := hB (i+1) (by omega) hmult y hy x
    change z<b (i+1+blockCount (indexEx s) (i+1)) ∨
      b (i+1+blockCount (indexEx s) (i+1)+indexEx s (i+1))≤z at hgap
    rw [indexEx_right_endpoint s hs,indexEx_left_endpoint s hs] at hgap
    have hl := strict_to_mono b hb (show s i+1≤j by omega)
    have hr := strict_to_mono b hb (show j+1≤s (i+1) by omega)
    omega

/-- Disjoint eventual allowed-band families give distinct evaluated elements
    on arbitrary fixed finite right-application paths, with any common
    good left multiplier. -/
theorem generator_path_separation (h : LT) (a : GoodRow) (s t : Nat → Nat)
    (hs : ∀ i j, i<j → s i<s j) (ht : ∀ i j, i<j → t i<t j)
    (is it : Nat) (hes : 0<indexEx s is) (het : 0<indexEx t it)
    (xs ys : List GoodRow)
    (hx : ∀ x ∈ xs, x≠GoodRow.one) (hy : ∀ y ∈ ys, y≠GoodRow.one)
    (N : Nat) (hdis : ∀ j, N≤j → (∃ i, s i=j) → (∃ i, t i=j) → False)
    (u v : GoodRow)
    (hu : u ∈ canonicalGoodAlgebra.prefixes (a.app (blockGenerator h (indexEx s))) xs)
    (hv : v ∈ canonicalGoodAlgebra.prefixes (a.app (blockGenerator h (indexEx t))) ys) :
    u≠v := by
  obtain ⟨cs,hcs⟩ := generator_tail_bands h a s hs is hes xs hx
  obtain ⟨ct,hct⟩ := generator_tail_bands h a t ht it het ys hy
  have hn := LaverGap.eventual_range_separation (transportedBoundary h a) u.J v.J
    (fun j => ∃ i, s i=j) (fun j => ∃ i, t i=j)
    (transportedBoundary_strict h a) u.strict_mono cs ct N (hcs u hu) (hct v hv) hdis
  intro he
  exact hn (congrArg GoodRow.J he)

#print axioms generator_tail_bands
#print axioms generator_path_separation
end LaverTools.FiniteLD.Doubling
