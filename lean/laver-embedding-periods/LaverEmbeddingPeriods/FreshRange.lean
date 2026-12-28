import LaverEmbeddingPeriods.RankCut

/-! Indexed range closure and the price of a missing image.
The recursion uses ambient classical choice on X; it is not
a syntactic proof inside a choice-free object theory. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y g M N : V} {F f p : V → V}

def Image (m : Rel V) (X : V) (f : V → V) (Y : V) :=
  ∀ z, m z Y ↔ ∃ x, m x X ∧ z=f x

def Carries (m : Rel V) (M X : V) (f : V → V) :=
  ∃ Y, m Y M ∧ Image m X f Y

def Closed (m : Rel V) (M Γ : V) :=
  ∀ b, Ordinal m b → Sub m b Γ → ∀ f : V → V,
    (∀ i, m i b → m (f i) M) → Carries m M b f

def Injects (m : Rel V) (b : V) (p : V → V) :=
  ∀ i, m i b → ∀ j, m j b → p i=p j → i=j

def Fresh (m : Rel V) (X : V) (f : V → V) (i : V)
    (prior : ∀ j, m j i → V) (x : V) :=
  m x X ∧ ∀ j, ∀ h : m j i, f (prior j h)≠f x

noncomputable def pick (m : Rel V) (X : V) (f : V → V) (i : V)
    (prior : ∀ j, m j i → V) : V := by
  classical
  exact if h : ∃ x, Fresh m X f i prior x then Classical.choose h else X

theorem picks (i : V) (prior : ∀ j, m j i → V)
    (yes : ∃ x, Fresh m X f i prior x) :
    Fresh m X f i prior (pick m X f i prior) := by
  unfold pick
  rw [dite_eq_left yes]
  exact Classical.choose_spec yes

theorem absent_range (wf : WellFounded m) (closed : Closed m M Γ)
    (ob : Ordinal m b) (small : Sub m b Γ) (into : ∀ x, m x X → m (f x) M)
    (absent : ¬Carries m M X f) :
    ∃ p, (∀ i, m i b → m (p i) X) ∧ Injects m b p := by
  let r := wf.fix (C:=fun _ => V) (pick m X f)
  have hit (i : V) : m i b → Fresh m X f i (fun j _ => r j) (r i) := by
    induction i using wf.induction with
    | h i ih =>
      intro ib
      have eq : r i=pick m X f i (fun j _ => r j) := WellFounded.fix_eq _ _ _
      rw [eq]
      apply picks
      apply Classical.byContradiction
      intro neg
      have im : ∀ j, m j i → m (r j) X :=
        fun j ji => (ih j ji (ob.1 _ ib _ ji)).1
      obtain ⟨Y,ym,map⟩ := closed i (ob.child ib) (incl_trans (ob.1 _ ib) small)
        (fun j => f (r j)) (fun j ji => into _ (im j ji))
      apply absent
      refine ⟨Y,ym,?_⟩
      intro z
      rw [map]
      constructor
      · rintro ⟨j,ji,e⟩
        exact ⟨r j,im j ji,e⟩
      · rintro ⟨x,hx,rfl⟩
        exact Classical.byContradiction (fun missing =>
          neg ⟨x,hx,fun j ji eq' => missing ⟨j,ji,eq'.symm⟩⟩)
  refine ⟨r,fun i ib => (hit _ ib).1,?_⟩
  intro i ib j jb eq
  rcases (ob.2 _ ib).2 _ jb with z|ij|ji
  · exact z
  · exact False.elim ((hit _ jb).2 _ ij (congrArg f eq))
  · exact False.elim ((hit _ ib).2 _ ji (congrArg f eq.symm))

/-- It suffices to have ranges of sequences of exactly one length Γ.
The empty-domain case is not a padding argument. -/
def AtCap (m : Rel V) (M Γ : V) :=
  ∀ f : V → V, (∀ i, m i Γ → m (f i) M) → Carries m M Γ f

theorem bottom (wf : WellFounded m) (tr : Transitive m M) (existsM : ∃ x, m x M) :
    ∃ e, m e M ∧ ∀ x, ¬m x e := by
  obtain ⟨x,h⟩ := existsM
  induction x using wf.induction with
  | h x ih =>
    by_cases q : ∃ y, m y x
    · obtain ⟨y,yx⟩ := q
      exact ih y yx (tr _ h _ yx)
    · exact ⟨x,h,fun y yx => q ⟨y,yx⟩⟩

theorem AtCap.shorter (hit : AtCap m M Γ) (wf : WellFounded m)
    (tr : Transitive m M) (existsM : ∃ x, m x M) : Closed m M Γ := by
  classical
  intro b _ sm f into
  by_cases q : ∃ i, m i b
  · obtain ⟨k,kb⟩ := q
    let p := fun i => if m i b then f i else f k
    have low (i : V) (_ : m i Γ) : m (p i) M := by
      unfold p
      split
      · exact into _ ‹m i b›
      · exact into _ kb
    obtain ⟨Y,ym,eq⟩ := hit p low
    refine ⟨Y,ym,?_⟩
    intro z
    rw [eq]
    constructor
    · rintro ⟨i,_,rfl⟩
      unfold p
      split
      · exact ⟨i,‹m i b›,rfl⟩
      · exact ⟨k,kb,rfl⟩
    · rintro ⟨i,ib,rfl⟩
      exact ⟨i,sm _ ib,(ite_eq_left ib).symm⟩
  · obtain ⟨e,em,empty⟩ := bottom wf tr existsM
    exact ⟨e,em,fun z => ⟨fun ze => False.elim (empty z ze),
      fun ⟨i,ib,_⟩ => False.elim (q ⟨i,ib⟩)⟩⟩

#print axioms absent_range
#print axioms AtCap.shorter
#check absent_range
#check AtCap.shorter

end LaverCopy.Traces.Cumulative
