import LaverEmbeddingPeriods.CriticalTop
import LaverEmbeddingPeriods.HeightBound

/-! All functions on shorter ordinals, not just the original source
functions, are tested after transfer. The return step uses actual
inclusion only: no elementary inclusion of the ambient ranks. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

def RegularIn (m : Rel V) (d : V → V → V) (S B : V) :=
  ∀ A, m A B → Screens m d S A B

def TallIn (m : Rel V) (d : V → V → V) (S B : V) :=
  Live m B ∧ (∃ A, m A B ∧ Live m A) ∧ RegularIn m d S B

def tallF : Form :=
  .and liveF (.and (.ex (.and (.mem 0 1) liveF))
    (.all (.imp (.mem 0 1) screenF)))

theorem tall_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (hb : m (σ 0) S) :
    Sat m S σ tallF ↔ TallIn m d S (σ 0) := by
  constructor
  · rintro ⟨h,⟨A,aS,ab,al⟩,u⟩
    refine ⟨(live_code tr σ hb).mp h,⟨A,ab,(live_code tr (push A σ) aS).mp al⟩,?_⟩
    intro Y yb
    have ys := tr _ hb _ yb
    exact (screen_code ext dbl tr (push Y σ) ys hb).mp (u _ ys yb)
  · rintro ⟨h,⟨A,ab,al⟩,u⟩
    have aS := tr _ hb _ ab
    refine ⟨(live_code tr σ hb).mpr h,⟨A,aS,ab,(live_code tr (push A σ) aS).mpr al⟩,?_⟩
    intro Y ys yb
    exact (screen_code ext dbl tr (push Y σ) ys hb).mpr (u _ yb)

theorem TallIn.initial (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (hb : m B S) (ob : Ordinal m B) (moved : m B (F B)) (fixed : ∀ x, m x B → F x=x) :
    TallIn m d S B :=
  ⟨critical_live E src tgt hb moved fixed, critical_domain E src tgt hb moved fixed,
    fun _ ab => first_screen E ext dbl src tgt hb moved fixed ab ob.1⟩

theorem TallIn.lift (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (hb : m B S) (h : TallIn m d S B) : TallIn m d T (F B) :=
  (tall_code ext dbl tgt _ (E.1 _ hb)).mp
    ((E.2 tallF (fun _ => B) (fun _ => hb)).mp ((tall_code ext dbl src _ hb).mpr h))

theorem TallIn.lower (st : Sub m S T) (h : TallIn m d T B) : TallIn m d S B :=
  ⟨h.1,h.2.1,fun A ab g gs => h.2.2 A ab g (st _ gs)⟩

universe v
variable {I : Type v} {L : I → V}

/-- Readout as an external assertion about all maps, not just
functions found by searching the local set of graph tables. -/
theorem bounded_map (W : Layers m d S L) (hb : m B S)
    (reg : RegularIn m d S B) (ab : m A B) (f : V → V)
    (into : ∀ x, m x A → m (f x) B) :
    ∃ b, m b B ∧ ∀ x, m x A → m (f x) b := by
  have ha := W.trans B hb _ ab
  obtain ⟨g',gs,gr,_⟩ := graph_code W ha hb into
  obtain ⟨b,bb,t⟩ := reg A ab g' gs (fun x xa => ⟨f x,into x xa,gr x xa⟩)
  refine ⟨b,bb,?_⟩
  intro x xa
  obtain ⟨y,yb,uniq⟩ := t x xa
  have fy := (uniq _).mp ((gr x xa _).mpr rfl)
  exact fy.symm ▸ yb

/-- Extend an arbitrary external sequence on the canonical increasing
addresses inside A; pad all unused addresses with f(0). -/
def Extend (ι f : Nat → V) (x y : V) :=
  (∃ i, ι i=x ∧ f i=y) ∨ ((¬∃ i, ι i=x) ∧ f 0=y)

theorem extension_code (W : Layers m d S L)
    (ha : m A S) (hb : m B S) (ι f : Nat → V)
    (ia : ∀ i, m (ι i) A) (inj : Function.Injective ι) (fb : ∀ i, m (f i) B) :
    ∃ g, m g S ∧ Total m d A B g ∧ ∀ i, m (pair d (ι i) (f i)) g := by
  obtain ⟨g',gs,code⟩ := square_code W ha hb (Extend ι f)
  refine ⟨g',gs,?_,?_⟩
  · intro x xa
    by_cases h : ∃ i, ι i=x
    · obtain ⟨i,rfl⟩ := h
      refine ⟨f i,fb i,?_⟩
      intro y
      rw [code.hit W.dbl xa y]
      constructor
      · rintro ⟨_,(⟨j,ji,fy⟩|⟨u,_⟩)⟩
        · exact fy.symm.trans (congrArg f (inj ji))
        · exact False.elim (u ⟨i,rfl⟩)
      · rintro rfl
        exact ⟨fb i,Or.inl ⟨i,rfl,rfl⟩⟩
    · refine ⟨f 0,fb 0,?_⟩
      intro y
      rw [code.hit W.dbl xa y]
      constructor
      · rintro ⟨_,(⟨i,ix,_⟩|⟨_,fy⟩)⟩
        · exact False.elim (h ⟨i,ix⟩)
        · exact fy.symm
      · rintro rfl
        exact ⟨fb 0,Or.inr ⟨h,rfl⟩⟩
  · intro i
    exact (code.hit W.dbl (ia i) _).mpr ⟨fb i,Or.inl ⟨i,rfl,rfl⟩⟩

theorem TallIn.countable (W : Layers m d S L)
    (wf : WellFounded m) (hb : m B S) (ob : Ordinal m B) (h : TallIn m d S B) :
    CountablyBounded m B := by
  intro f fb
  obtain ⟨A,ab,l⟩ := h.2.1
  obtain ⟨s,run⟩ := l.short wf
  obtain ⟨g',gs,t,onSeq⟩ := extension_code W (W.trans _ hb _ ab) hb
    (fun i => (s i).val) f (fun i => (s i).property)
    (run.injective (ob.child ab) wf) fb
  obtain ⟨b,bb,small⟩ := h.2.2 A ab g' gs t
  refine ⟨b,bb,?_⟩
  intro i
  obtain ⟨y,yb,uniq⟩ := small _ (s i).property
  have fy := (uniq _).mp (onSeq i)
  exact fy.symm ▸ yb

#print axioms TallIn.initial
#print axioms TallIn.lift
#print axioms TallIn.lower
#print axioms bounded_map
#print axioms TallIn.countable
#check TallIn.countable

end LaverCopy.Traces.Cumulative
