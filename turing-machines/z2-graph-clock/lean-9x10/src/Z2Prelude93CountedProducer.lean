import Z2Prelude93CountedExact

namespace Z2CountedProducer
open TMLib.Sparse Z2WarmExact Z2CountedExact

/-- Canonical cutoff geometry before counting: selected headers are the
    rightmost consecutive headings, and stock indices enumerate every
    X strictly above the cutoff and before EOF. -/
structure Geometry (t : Int → Nat) (p c : Int) (hs xs : Nat → Int) (m : Nat) : Prop where
  positive : 0 < m
  cut : t c = 6
  previous : t (c-1) = 2 ∨ t (c-1) = 3
  pivot : t p = 6
  eof : t (xs m) = 0
  headBounds : ∀ i < m, p < hs i ∧ hs i ≤ c
  stockBounds : ∀ i ≤ m, c < xs i
  headsDesc : ∀ i j, i < j → j < m → hs j < hs i
  stockAsc : ∀ i j, i < j → j ≤ m → xs i < xs j
  headInk : ∀ i < m, t (hs i) = 6
  stockInk : ∀ i < m, t (xs i) = 2
  headCover : ∀ z, p < z → z ≤ c →
    (t z = 1 ∨ t z = 2 ∨ t z = 3) ∨ ∃ j < m, hs j = z
  stockCover : ∀ z, c < z → z < xs m →
    t z = 3 ∨ ∃ j < m, xs j = z

theorem view (t : Int → Nat) (h x : Nat → Int) (i : Nat) (z : Int) :
    (burnTape t h x i z = 1 ∧ ∃ j < i, h j = z) ∨
    (burnTape t h x i z = 5 ∧ ∃ j < i, x j = z) ∨ burnTape t h x i z = t z := by
  induction i with
  | zero => exact Or.inr (Or.inr rfl)
  | succ i ih =>
    by_cases hz : z = h i
    · exact Or.inl ⟨by simp [burnTape,patch,hz],i,Nat.lt_succ_self i,hz.symm⟩
    by_cases xz : z = x i
    · exact Or.inr (Or.inl ⟨by simp [burnTape,patch,xz,show x i ≠ h i by omega],i,Nat.lt_succ_self i,xz.symm⟩)
    have eq : burnTape t h x (i+1) z = burnTape t h x i z := by
      simp [burnTape,patch,hz,xz]
    rw [eq]
    rcases ih with ⟨e,j,hj,jz⟩ | ⟨e,j,hj,jz⟩ | e
    · exact Or.inl ⟨e,j,Nat.lt_trans hj (Nat.lt_succ_self i),jz⟩
    · exact Or.inr (Or.inl ⟨e,j,Nat.lt_trans hj (Nat.lt_succ_self i),jz⟩)
    · exact Or.inr (Or.inr e)

theorem keep {t : Int → Nat} {h x : Nat → Int} {i : Nat} {z : Int}
    (hs : ∀ j < i, h j ≠ z) (xs : ∀ j < i, x j ≠ z) :
    burnTape t h x i z = t z := by
  rcases view t h x i z with ⟨_,j,hj,e⟩ | ⟨_,j,hj,e⟩ | e
  · exact (hs j hj e).elim
  · exact (xs j hj e).elim
  · exact e

theorem headPaint {t : Int → Nat} {p c : Int} {h x : Nat → Int} {m : Nat}
    (g : Geometry t p c h x m) {i j : Nat} (hji : j < i) (hi : i ≤ m) :
    burnTape t h x i (h j) = 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : j = i
    · subst j; simp [burnTape,patch]
    have ji : j < i := by omega
    have hn : h j ≠ h i := by
      have := g.headsDesc j i ji (by omega)
      omega
    have xn : h j ≠ x i := by
      have := (g.headBounds j (by omega)).2
      have := g.stockBounds i (by omega)
      omega
    simp [burnTape,patch,hn,xn,ih ji (by omega)]

theorem stockPaint {t : Int → Nat} {p c : Int} {h x : Nat → Int} {m : Nat}
    (g : Geometry t p c h x m) {i j : Nat} (hji : j < i) (hi : i ≤ m) :
    burnTape t h x i (x j) = 5 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hn : x j ≠ h i := by
      have := (g.headBounds i (by omega)).2
      have := g.stockBounds j (by omega)
      omega
    by_cases e : j = i
    · subst j; simp [burnTape,patch,hn]
    have ji : j < i := by omega
    have xn : x j ≠ x i := by
      have := g.stockAsc j i ji (by omega)
      omega
    simp [burnTape,patch,hn,xn,ih ji (by omega)]

variable {t : Int → Nat} {p c : Int} {h x : Nat → Int} {m : Nat}
variable (g : Geometry t p c h x m)
include g

/-- On the left interval every eligible ink already crossed has become 1. -/
theorem leftClass {i : Nat} (hi : i ≤ m) {z : Int} (zp : p < z) (zc : z ≤ c)
    (crossed : ∀ j < m, h j = z → j < i) :
    burnTape t h x i z = 1 ∨ burnTape t h x i z = 2 ∨ burnTape t h x i z = 3 := by
  rcases g.headCover z zp zc with inx | ⟨j,hj,e⟩
  · rcases view t h x i z with ⟨e,_,_,_⟩ | ⟨_,j,hj,e⟩ | e
    · exact Or.inl e
    · have ax := g.stockBounds j (by omega)
      omega
    · rwa [e]
  · subst z
    exact Or.inl (headPaint g (crossed j hj rfl) hi)

/-- To the right, remaining unsuppressed Xs cannot hide among the R/5 scan. -/
theorem rightClass {i : Nat} (hi : i ≤ m) {z : Int} (zc : c < z) (ze : z < x m)
    (crossed : ∀ j < m, x j = z → j < i) :
    burnTape t h x i z = 3 ∨ burnTape t h x i z = 5 := by
  rcases g.stockCover z zc ze with inx | ⟨j,hj,e⟩
  · rcases view t h x i z with ⟨_,j,hj,e⟩ | ⟨e,_,_,_⟩ | e
    · have ax := (g.headBounds j (by omega)).2
      omega
    · exact Or.inr e
    · exact Or.inl (e.trans inx)
  · subst z
    exact Or.inr (stockPaint g (crossed j hj rfl) hi)

theorem beforeFirst {i : Nat} (hi : i ≤ m) {z : Int} (zc : c < z) (zf : z < x 0) :
    burnTape t h x i z = 3 := by
  have endlt := g.stockAsc 0 m g.positive (by omega)
  have noX : ∀ j ≤ m, x j ≠ z := by
    intro j hj eq
    cases j with
    | zero => omega
    | succ j => have := g.stockAsc 0 (j+1) (by omega) hj; omega
  have same := keep (t:=t) (h:=h) (x:=x) (i:=i) (z:=z)
    (fun j hj eq => by have := (g.headBounds j (by omega)).2; omega)
    (fun j hj => noX j (by omega))
  rcases g.stockCover z zc (by omega) with ink | ⟨j,hj,e⟩
  · exact same.trans ink
  · exact (noX j (by omega) e).elim

theorem headingStill {i : Nat} (hi : i < m) :
    burnTape t h x i (h i) = 6 := by
  rw [keep (t:=t) (h:=h) (x:=x) (i:=i)
    (fun j hj e => by have := g.headsDesc j i hj hi; omega)
    (fun j hj e => by
      have := g.stockBounds j (by omega)
      have := (g.headBounds i hi).2
      omega)]
  exact g.headInk i hi

theorem stockStill {i : Nat} (hi : i < m) :
    burnTape t h x i (x i) = 2 := by
  rw [keep (t:=t) (h:=h) (x:=x) (i:=i)
    (fun j hj e => by
      have := (g.headBounds j (by omega)).2
      have := g.stockBounds i (by omega)
      omega)
    (fun j hj e => by have := g.stockAsc j i hj (by omega); omega)]
  exact g.stockInk i hi

theorem headsInOrder {i j : Nat} (_hi : i < m) (hj : j < m) (e : h i < h j) : j < i := by
  by_cases ji : i < j
  · have := g.headsDesc i j ji hj; omega
  have hne : i ≠ j := by intro z; subst j; omega
  omega

theorem xsInOrder {i j : Nat} (hj : j ≤ m) (e : x j < x i) (_hi : i ≤ m) : j < i := by
  by_cases ji : i < j
  · have := g.stockAsc i j ji hj; omega
  have hne : i ≠ j := by intro z; subst j; omega
  omega

theorem firstInOrder {i : Nat} (hi : i ≤ m) : x 0 ≤ x i := by
  cases i with
  | zero => exact Int.le_refl _
  | succ i => have := g.stockAsc 0 (i+1) (by omega) hi; omega

theorem burnAdmit {i : Nat} (hi : i < m) :
    BurnAdmits (burnTape t h x i) (h i) (x 0) (x i) (x (i+1)) := by
  have hc := (g.headBounds i hi).2
  have cf := g.stockBounds 0 (by omega)
  have fx := firstInOrder g (i:=i) (by omega)
  have xy := g.stockAsc i (i+1) (by omega) (by omega)
  refine ⟨⟨by omega,fx,xy⟩,stockStill g hi,headingStill g hi,?_,?_,?_,?_⟩
  · cases i with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr (stockPaint g (by omega) (by omega))
  · intro z hz zx
    by_cases zl : z ≤ c
    · rcases leftClass g (by omega) (by have := (g.headBounds i hi).1; omega) zl
        (fun j hj e => headsInOrder g hi hj (e.symm ▸ hz)) with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
    · have ze : z < x m := by have := g.stockAsc i m hi (by omega); omega
      rcases rightClass g (by omega) (by omega) ze
        (fun j hj e => xsInOrder g (by omega) (e.symm ▸ zx) (by omega)) with a | a
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr a))
  · intro z hz zf
    by_cases zl : z ≤ c
    · exact leftClass g (by omega) (by have := (g.headBounds i hi).1; omega) zl
        (fun j hj e => headsInOrder g hi hj (e.symm ▸ hz))
    · exact Or.inr (Or.inr (beforeFirst g (by omega) (by omega) zf))
  · intro z zf zy nzx
    have endbound : x (i+1) ≤ x m := by
      by_cases e : i+1 = m
      · simp [e]
      · have := g.stockAsc (i+1) m (by omega) (by omega); omega
    exact rightClass g (by omega) (by omega) (by omega) (fun j hj e => by
      have ji := xsInOrder g (j:=j) (i:=i+1) (by omega) (e.symm ▸ zy) (by omega)
      have nji : j ≠ i := by intro eq; subst j; exact nzx e.symm
      omega)

theorem redeemAdmit :
    RedeemAdmits (burnTape t h x m) p (x 0) (x m) := by
  have pc : p < c := by have := g.headBounds 0 g.positive; omega
  have cf := g.stockBounds 0 (by omega)
  have fE := g.stockAsc 0 m g.positive (by omega)
  refine ⟨⟨by omega,fE⟩,?_,?_,stockPaint g g.positive (by omega),?_,?_,?_⟩
  · rw [keep (t:=t) (h:=h) (x:=x) (i:=m)
      (fun j hj e => by have := (g.headBounds j hj).2; omega)
      (fun j hj e => by have := g.stockAsc j m hj (by omega); omega)]
    exact g.eof
  · rw [keep (t:=t) (h:=h) (x:=x) (i:=m)
      (fun j hj e => by have := (g.headBounds j hj).1; omega)
      (fun j hj e => by have := g.stockBounds j (by omega); omega)]
    exact g.pivot
  · intro z zp zE
    by_cases zc : z ≤ c
    · rcases leftClass g (by omega) zp zc (fun j hj _ => hj) with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
    · rcases rightClass g (by omega) (by omega) zE (fun j hj _ => hj) with a | a
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr a))
  · intro z zp zf
    by_cases zc : z ≤ c
    · exact leftClass g (by omega) zp zc (fun j hj _ => hj)
    · exact Or.inr (Or.inr (beforeFirst g (by omega) (by omega) zf))
  · intro z zf zE
    exact rightClass g (by omega) (by omega) zE (fun j hj _ => hj)

/-- Exact cutoff-to-q6, with no dynamic read-class or successful-run premises. -/
theorem countedGeometry :
    Leg raw (C 12 c t)
      (3+(x 0-(c+1)).toNat +
       ((List.range m).map (fun i => (x i+x (i+1)-2*h i).toNat)).sum +
       (1+(2*(x m-p)).toNat))
      (C 6 (x m-1) (patch (burnTape t h x m) p 27)) [] :=
  countedStock t c p h x m (g.stockBounds 0 (by omega)) g.cut g.previous
    (fun z zl zr => by simpa [burnTape] using (beforeFirst g (i:=0) (Nat.zero_le _) zl zr))
    (fun i hi => burnAdmit g hi) (redeemAdmit g)

#print axioms countedGeometry
#print axioms rightClass
end Z2CountedProducer
