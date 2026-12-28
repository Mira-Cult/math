import LaverEmbeddingPeriods.RelativeCap

/-! Exact bridge from the familiar function-graph closure to the
unordered ranges actually sufficient here. The graph contract
allows off-domain entries; projection is explicitly guarded. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y g M N : V} {F f p : V → V}

def SequenceClosed (m : Rel V) (d : V → V → V) (M Γ : V) :=
  ∀ f : V → V, (∀ i, m i Γ → m (f i) M) →
    ∃ g, m g M ∧ Graph m d Γ g f

def projectF : Form :=
  .all (.all (.ex (.all (.bi (.mem 0 1)
    (.ex (.and (.mem 0 4) (hit 3 0 1)))))))

def Projects (m : Rel V) (d : V → V → V) (S : V) :=
  ∀ A, m A S → ∀ g, m g S → ∃ Y, m Y S ∧ ∀ y, m y S →
    (m y Y ↔ ∃ x, m x A ∧ m (pair d x y) g)

theorem projection_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) : Sat m S σ projectF ↔ Projects m d S := by
  change (∀ A, m A S → ∀ g, m g S → ∃ Y, m Y S ∧ ∀ y, m y S →
    (m y Y ↔ ∃ x, m x S ∧ m x A ∧ Hit m S g x y)) ↔ _
  constructor
  · intro h A as' g gs
    obtain ⟨Y,ys,q⟩ := h _ as' _ gs
    refine ⟨Y,ys,?_⟩
    intro y ym
    rw [q _ ym]
    constructor
    · rintro ⟨x,xs,xa,xy⟩
      exact ⟨x,xa,(abs_hit ext dbl tr gs xs ym).mp xy⟩
    · rintro ⟨x,xa,xy⟩
      have xs := tr _ as' _ xa
      exact ⟨x,xs,xa,(abs_hit ext dbl tr gs xs ym).mpr xy⟩
  · intro h A as' g gs
    obtain ⟨Y,ys,q⟩ := h _ as' _ gs
    refine ⟨Y,ys,?_⟩
    intro y ym
    rw [q _ ym]
    constructor
    · rintro ⟨x,xa,xy⟩
      have xs := tr _ as' _ xa
      exact ⟨x,xs,xa,(abs_hit ext dbl tr gs xs ym).mpr xy⟩
    · rintro ⟨x,xs,xa,xy⟩
      exact ⟨x,xa,(abs_hit ext dbl tr gs xs ym).mp xy⟩

universe v
variable {I : Type v} {L : I → V}

theorem projects_low (W : Layers m d S L) : Projects m d S := by
  intro A _ g gs
  obtain ⟨i,gi,_⟩ := W.joint _ _ gs gs
  obtain ⟨Y,ys,q⟩ := W.subsets _ (W.layer i)
    (fun y => ∃ x, m x A ∧ m (pair d x y) g)
  refine ⟨Y,ys,?_⟩
  intro y _
  rw [q]
  refine ⟨fun h => h.2,?_⟩
  intro hit
  obtain ⟨x,xa,xy⟩ := hit
  exact ⟨pair_right W.dbl (W.transL i) gi xy, x,xa,xy⟩

theorem projects_high (W : Layers m d S L) (tr : Transitive m M)
    (E : Elementary m S M F) (xs : m x S) : Projects m d M :=
  (projection_code W.ext W.dbl tr _).mp
    ((E.2 projectF (fun _ => x) (fun _ => xs)).mp
      ((projection_code W.ext W.dbl W.trans _).mpr (projects_low W)))

theorem SequenceClosed.ranges (h : SequenceClosed m d M Γ)
    (proj : Projects m d M) (tr : Transitive m M) (gm : m Γ M) : AtCap m M Γ := by
  intro f into
  obtain ⟨g',g'M,gr⟩ := h f into
  obtain ⟨Y,ym,image⟩ := proj _ gm _ g'M
  refine ⟨Y,ym,?_⟩
  intro z
  constructor
  · intro zy
    obtain ⟨x,xa,xz⟩ := (image _ (tr _ ym _ zy)).mp zy
    exact ⟨x,xa,(gr x xa z).mp xz⟩
  · rintro ⟨x,xa,rfl⟩
    exact (image _ (into _ xa)).mpr ⟨x,xa,(gr x xa _).mpr rfl⟩

theorem from_sequences (wf : WellFounded m) (ext : Ext m) (dbl : Double m d)
    (sep : Intersect m) (k : Ranks m H T) (ot : Ordinal m T)
    (st : m S T) (limS : OpenEnd m S)
    (tr : Transitive m M) (small : Sub m M (H T))
    (E : Elementary m (H S) M F) (ℓ : Nat) (r : Nat → V)
    (low : ∀ i, i≤ℓ+1 → m (r i) S)
    (next : ∀ i, i<ℓ+1 → F (r i)=r (i+1))
    (moved : F (r 0) ≠ r 0) (fixed : ∀ x, m x (r 0) → F x=x)
    (seq : SequenceClosed m d M (r (ℓ+1))) : AtHeight.{u,u} ℓ := by
  have h := k.cut ot st
  have os := ot.child st
  have W := h.tower os limS wf ext dbl sep
  have low' := W.low _ (low ℓ (Nat.le_succ _))
  have gm := E.1 _ low'
  rw [next ℓ (Nat.lt_succ_self _)] at gm
  have cap := seq.ranges (projects_high W.toLayers tr E low') tr gm
  exact from_ranges wf ext dbl sep k ot st limS tr small E ℓ r low next moved fixed cap

/-- If the chosen list repeats an address, its inverse relation
cannot be mistaken for a function, even when the range as an
unordered set still exists. -/
theorem inverse_requires_injection (xs : Image m b p X)
    (gr : Image m b (fun i => pair d (p i) i) g)
    (total : Total m d X b g) : Injects m b p := by
  intro i ib j jb eq
  obtain ⟨z,_,uniq⟩ := total (p i) ((xs _).mpr ⟨i,ib,rfl⟩)
  have iz := (uniq i).mp ((gr _).mpr ⟨i,ib,rfl⟩)
  have zj : m (pair d (p i) j) g := by
    rw [eq]
    exact (gr _).mpr ⟨j,jb,rfl⟩
  exact iz.trans ((uniq j).mp zj).symm

#print axioms projection_code
#print axioms projects_high
#print axioms SequenceClosed.ranges
#print axioms from_sequences
#print axioms inverse_requires_injection
#check from_sequences
#check inverse_requires_injection

end LaverCopy.Traces.Cumulative
