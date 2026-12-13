import Z2Prelude93CountedProducer

namespace Z2CanonicalCut
open TMLib.Sparse Z2WarmExact Z2CountedExact Z2CountedProducer

def offsets (t : Int → Nat) (a b : Int) : List Nat :=
  (List.range (b-(a+1)).toNat).filter (fun i => t (a+1+i) == 2)

def stockAt (t : Int → Nat) (a b : Int) (j : Nat) : Int :=
  a+1+((offsets t a b)[j]?.getD (b-(a+1)).toNat : Nat)

theorem offsetInfo {t : Int → Nat} {a b : Int} {i : Nat}
    (h : i < (offsets t a b).length) :
    a < stockAt t a b i ∧ stockAt t a b i < b ∧ t (stockAt t a b i) = 2 := by
  have e := List.getElem_mem h
  change (offsets t a b)[i] ∈ offsets t a b at e
  have e' := List.mem_filter.mp e
  have r := List.mem_range.mp e'.1
  simp only [stockAt, List.getElem?_eq_getElem h, Option.getD_some]
  refine ⟨by omega,by omega,?_⟩
  exact of_decide_eq_true e'.2

theorem atEOF {t : Int → Nat} {a b : Int} (h : a < b) :
    stockAt t a b (offsets t a b).length = b := by
  simp only [stockAt, List.getElem?_eq_none (Nat.le_refl _),Option.getD_none]
  omega

theorem enumerate {t : Int → Nat} {a b z : Int} (ha : a < z) (hb : z < b) (hx : t z = 2) :
    ∃ j < (offsets t a b).length, stockAt t a b j = z := by
  let d := (z-(a+1)).toNat
  have de : a+1+(d:Int) = z := by dsimp [d]; omega
  have dm : d ∈ offsets t a b := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by dsimp [d]; omega),by simp [de,hx]⟩
  obtain ⟨j,hj,je⟩ := List.mem_iff_getElem.mp dm
  exact ⟨j,hj,by simp [stockAt,List.getElem?_eq_getElem hj,je,de]⟩

theorem stockOrder {t : Int → Nat} {a b : Int} (hab : a < b)
    {i j : Nat} (ij : i < j) (jb : j ≤ (offsets t a b).length) :
    stockAt t a b i < stockAt t a b j := by
  have il : i < (offsets t a b).length := by omega
  by_cases e : j = (offsets t a b).length
  · subst j
    rw [atEOF hab]
    exact (offsetInfo il).2.1
  have jl : j < (offsets t a b).length := by omega
  have so : List.Pairwise (fun a b : Nat => a < b) (offsets t a b) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have lt := List.pairwise_iff_getElem.mp so i j il jl ij
  simp only [stockAt,List.getElem?_eq_getElem il,List.getElem?_eq_getElem jl,Option.getD_some]
  omega

theorem offsetPrefix (t : Int → Nat) (a b e : Int) (be : b ≤ e) :
    (offsets t a b).length ≤ (offsets t a e).length := by
  apply List.Sublist.length_le
  apply List.Sublist.filter
  apply List.range_sublist.mpr
  omega

/-- Physical canonical row layout. The root and EOF are real coordinates.
    Width is the number of headings; head width is the right EOF. Interior
    omission of X is not implicit padding: slot count is bounded per column. -/
structure Canonical (t : Int → Nat) (a : Nat → Int) (width : Nat) : Prop where
  widthPositive : 2 ≤ width
  root : a 0 = -1
  first : a 1 = 0
  order : ∀ i j, i < j → j ≤ width → a i < a j
  heading : ∀ i < width, t (a i) = 6
  eof : ∀ z, a width ≤ z → t z = 0
  farLeft : ∀ z, z < -1 → t z = 0
  firstX : ∀ i, 0 < i → i < width → a i+1 < a (i+1) ∧ t (a i+1) = 2
  body : ∀ i < width, ∀ z, a i < z → z < a (i+1) → t z = 2 ∨ t z = 3
  slots : ∀ i < width, (offsets t (a i) (a (i+1))).length ≤ i

/-- Locate any interior cell by a finite induction on the ordered range of
    header indices. No separate coverage predicate is required. -/
theorem locate (a : Nat → Int) (w : Nat) (z : Int)
    (ord : ∀ i j, i < j → j ≤ w → a i < a j)
    (lo : a 0 ≤ z) (hi : z < a w) :
    ∃ j < w, a j ≤ z ∧ z < a (j+1) := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases zh : z < a w
    · obtain ⟨j,jw,jz,zj⟩ := ih (fun i j ij jw => ord i j ij (by omega)) zh
      exact ⟨j,by omega,jz,zj⟩
    · exact ⟨w,by omega,by omega,hi⟩

theorem Canonical.cover {t : Int → Nat} {a : Nat → Int} {w : Nat}
    (chart : Canonical t a w) (z : Int) (lo : a 0 ≤ z) (hi : z < a w) :
    (∃ i < w, a i = z) ∨ t z = 2 ∨ t z = 3 := by
  obtain ⟨i,iw,iz,zi⟩ := locate a w z chart.order lo hi
  by_cases e : a i = z
  · exact Or.inl ⟨i,iw,e⟩
  · exact Or.inr (chart.body i iw z (by omega) zi)

def clip (t : Int → Nat) (d : Int) (z : Int) : Nat := if z < d then t z else 0

theorem offsetClip {t : Int → Nat} {c d : Int} :
    offsets (clip t d) c d = offsets t c d := by
  unfold offsets
  apply List.filter_congr
  intro k hk
  have lt := List.mem_range.mp hk
  simp [clip,show c+1+(k:Int) < d by omega]

/-- Full physical meaning of the rightmost R in an admitted non-warm cut,
    independently of the actual cleanup execution. -/
structure NonWarmCut (t : Int → Nat) (a : Nat → Int) (w i : Nat) (d : Int) : Prop where
  layout : Canonical t a w
  nonWarm : 2 ≤ i
  index : i < w
  above : a i < d
  below : d < a (i+1)
  r : t d = 3
  lastR : ∀ z, d < z → z < a w → t z ≠ 3

def chosenHeaders (a : Nat → Int) (i : Nat) (j : Nat) : Int := a (i-j)

theorem geometry {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let c := a i
    let m := (offsets t c d).length
    Geometry (clip t d) (a (i-m)) c (chosenHeaders a i) (stockAt t c d) m := by
  dsimp
  let c := a i
  let m := (offsets t c d).length
  let p := a (i-m)
  have hd : c < d := k.above
  have f := k.layout.firstX i (by have := k.nonWarm; omega) k.index
  have firstLt : c+1 < d := by
    have ne : c+1 ≠ d := by
      intro e
      have rr := k.r
      have xx : t (c+1) = 2 := f.2
      rw [e,rr] at xx
      omega
    omega
  have hpos : 0 < m := by
    obtain ⟨j,hj,_⟩ := enumerate (t:=t) (a:=c) (b:=d) (z:=c+1)
      (by omega) firstLt f.2
    exact Nat.zero_lt_of_lt hj
  have mlei : m ≤ i :=
    Nat.le_trans (offsetPrefix t c d (a (i+1)) (by have := k.below; omega))
      (k.layout.slots i k.index)
  change Geometry (clip t d) p c (chosenHeaders a i) (stockAt t c d) m
  have leftIdx (u : Nat) (ui : u ≤ i) : a u ≤ c := by
    by_cases e : u = i
    · simp [c,e]
    · have lk := k.layout.order u i (by omega) (by have := k.index; omega)
      omega
  have op (j : Nat) (hj : j < m) : p < chosenHeaders a i j :=
    k.layout.order (i-m) (i-j) (by omega) (by have := k.index; omega)
  have prevWord : clip t d (c-1) = 2 ∨ clip t d (c-1) = 3 := by
    have xPrev := k.layout.firstX (i-1) (by have := k.nonWarm; omega)
      (by have := k.index; omega)
    have ji : i-1+1 = i := by have := k.nonWarm; omega
    have gl : a (i-1) < c-1 := by
      have z : a (i-1)+1 < a (i-1+1) := xPrev.1
      rw [ji] at z
      omega
    have base := k.layout.body (i-1) (by have := k.index; omega) (c-1) gl
      (by rw [ji]; omega)
    simpa [clip,show c-1 < d by omega] using base
  refine
    { positive := hpos
      cut := by simp [clip,hd,c,k.layout.heading i k.index]
      previous := prevWord
      pivot := ?_
      eof := ?_
      headBounds := fun j hj => ⟨op j hj,leftIdx (i-j) (by omega)⟩
      stockBounds := ?_
      headsDesc := ?_
      stockAsc := fun _ _ ij jb => stockOrder hd ij jb
      headInk := ?_
      stockInk := ?_
      headCover := ?_
      stockCover := ?_ }
  · have hi : a (i-m) ≤ c := leftIdx (i-m) (by omega)
    simp [p,clip,show a (i-m) < d by omega,k.layout.heading (i-m) (by have := k.index; omega)]
  · rw [show stockAt t c d m = d from atEOF hd]
    simp [clip]
  · intro j hj
    by_cases je : j = m
    · rw [je,show stockAt t c d m = d from atEOF hd]
      exact hd
    · exact (offsetInfo (show j < m by omega)).1
  · intro j l jl lm
    exact k.layout.order (i-l) (i-j) (by omega) (by have := k.index; omega)
  · intro j hj
    have hi := leftIdx (i-j) (by omega)
    simp [clip,chosenHeaders,show a (i-j) < d by omega,
      k.layout.heading (i-j) (by have := k.index; omega)]
  · intro j hj
    have e := offsetInfo hj
    simpa [clip,e.2.1] using e.2.2
  · intro z zp zc
    have hroot : a 0 ≤ p := by
      by_cases e : i-m = 0
      · simp [p,e]
      · exact Int.le_of_lt (k.layout.order 0 (i-m) (by omega) (by have := k.index; omega))
    have he : c < a w := k.layout.order i w k.index (by omega)
    simp only [clip,if_pos (show z < d by omega)]
    rcases k.layout.cover z (by omega) (by omega) with ⟨j,hj,e⟩ | tx | tr
    · have ji : j ≤ i := by
        by_cases e' : j ≤ i
        · exact e'
        · have hji := k.layout.order i j (by omega) (by omega)
          rw [e] at hji
          omega
      have lane : i-m < j := by
        by_cases e' : i-m < j
        · exact e'
        · by_cases je : j = i-m
          · have eq : p = z := by simp [p,← je,e]
            omega
          · have hjp := k.layout.order j (i-m) (by omega) (by have := k.index; omega)
            rw [e] at hjp
            omega
      right
      refine ⟨i-j,by omega,?_⟩
      simpa [chosenHeaders,show i-(i-j)=j by omega] using e
    · exact Or.inl (Or.inr (Or.inl tx))
    · exact Or.inl (Or.inr (Or.inr tr))
  · intro z zc ze
    have zz : z < d := by rwa [show stockAt t c d m = d from atEOF hd] at ze
    have ink := k.layout.body i k.index z zc (by have := k.below; omega)
    rcases ink with eq | eq
    · exact Or.inr (enumerate zc zz eq)
    · exact Or.inl (by simp [clip,zz,eq])

/-- The mark-vs-ordinary cutoff test is a structural read at the root, not
    inferred from replay. Every nonroot predecessor is a real payload cell. -/
theorem predecessorIsRoot {t : Int → Nat} {a : Nat → Int} {w i : Nat}
    (layout : Canonical t a w) (ip : 0 < i) (iw : i < w) :
    t (a i-1) = 6 ↔ i = 1 := by
  constructor
  · intro e
    by_cases eq : i = 1
    · exact eq
    have px := (layout.firstX (i-1) (by omega) (by omega)).1
    rw [show i-1+1=i by omega] at px
    have a := layout.body (i-1) (by omega) (a i-1) (by omega)
      (by rw [show i-1+1=i by omega]; omega)
    rcases a with a | a <;> omega
  · intro e
    subst i
    rw [show a 1-1 = a 0 by rw [layout.first,layout.root]; rfl]
    exact layout.heading 0 (by have := layout.widthPositive; omega)

/-- Exact compiled interval, from canonical selected stock after clipping to
    the supplied last-R coordinate, through counted-stock redemption. -/
theorem countedFromCanonical {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let v := clip t d
    let c := a i
    let m := (offsets t c d).length
    let p := a (i-m)
    let hs := chosenHeaders a i
    let xs := stockAt t c d
    Leg raw (C 12 c v)
      (3+(xs 0-(c+1)).toNat +
       ((List.range m).map (fun j => (xs j+xs (j+1)-2*hs j).toNat)).sum +
       (1+(2*(d-p)).toNat))
      (C 6 (d-1) (patch (burnTape v hs xs m) p 27)) [] := by
  dsimp
  have b := countedGeometry (geometry k)
  rwa [show stockAt t (a i) d (offsets t (a i) d).length = d from atEOF k.above] at b

#print axioms predecessorIsRoot
#print axioms countedFromCanonical
#print axioms geometry
#print axioms stockOrder
end Z2CanonicalCut
