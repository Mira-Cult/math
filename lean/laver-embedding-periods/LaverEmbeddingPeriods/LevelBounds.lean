import LaverEmbeddingPeriods.FreshRange
import LaverEmbeddingPeriods.RelativeLevels
import LaverEmbeddingPeriods.CriticalRegular

/-! Strengthen the regularity test to *every* set of rank
below the point, not merely the ordinals below that point. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y g M N : V} {F f p : V → V}

def LevelBound (m : Rel V) (d : V → V → V) (S X B : V) :=
  ∀ A, m A X → Screens m d S A B

def boundF : Form := .all (.imp (.mem 0 2) screenF)

theorem bound_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (hb : m (σ 0) S) (hx : m (σ 1) S) :
    Sat m S σ boundF ↔ LevelBound m d S (σ 1) (σ 0) := by
  constructor
  · intro u A ax
    have at' := tr _ hx _ ax
    exact (screen_code ext dbl tr (push A σ) at' hb).mp (u _ at' ax)
  · intro u A at' ax
    exact (screen_code ext dbl tr (push A σ) at' hb).mpr (u _ ax)

theorem LevelBound.lift (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (hb : m B S) (hx : m X S) (h : LevelBound m d S X B) :
    LevelBound m d T (F X) (F B) :=
  (bound_code ext dbl tgt _ (E.1 _ hb) (E.1 _ hx)).mp
    ((E.2 boundF (triple B X X) (triple_in hb hx hx)).mp
      ((bound_code ext dbl src _ hb hx).mpr h))

theorem fixed_bound (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (hb : m B S) (moved : m B (F B)) (fixed : ∀ x, m x B → F x=x)
    (hs : m A S) (hold : F A=A) (inside : ∀ x, m x A → F x=x) :
    Screens m d S A B := by
  intro g gs t
  let σ := triple A B g
  let τ := fun i => F (σ i)
  have img : Total m d (F A) (F B) (F g) :=
    (total_code ext dbl tgt τ (E.1 _ hs) (E.1 _ hb) (E.1 _ gs)).mp
      ((E.2 allGraph σ (triple_in hs hb gs)).mp
        ((total_code ext dbl src σ hs hb gs).mpr t))
  have low : Total m d (F A) B (F g) := by
    intro x h
    obtain ⟨z,_,uniq⟩ := img x h
    rw [hold] at h
    obtain ⟨y,yb,u⟩ := t x h
    have xy := (E.pair_member ext dbl src tgt gs (src _ hs _ h)
      (src _ hb _ yb)).mp ((u y).mpr rfl)
    rw [inside x h,fixed y yb] at xy
    have yz := (uniq y).mp xy
    exact ⟨y,yb,yz.symm ▸ uniq⟩
  exact (shrink_code ext dbl src σ 0 1 2 hs hb gs).mp
    ((E.2 (shrinkF 0 1 2) σ (triple_in hs hb gs)).mpr
      ((shrink_code ext dbl tgt τ 0 1 2 (E.1 _ hs) (E.1 _ hb) (E.1 _ gs)).mpr
        ⟨B,moved,low⟩))

theorem start_bound (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (hb : m b S) (moved : m b (F b)) (fixed : ∀ x, m x b → F x=x)
    (hs : m X S) (tx : Transitive m X) (held : ∀ x, m x X → F x=x) :
    LevelBound m d S X b :=
  fun A ax => fixed_bound E ext dbl src tgt hb moved fixed
    (src X hs A ax) (held A ax) (fun x xa => held x (tx A ax x xa))

/-- Every ambient image of a low set with values in M resides in M.
Only actual external values on that set are constrained. -/
def Images (m : Rel V) (M X : V) :=
  ∀ A, m A X → ∀ f, (∀ x, m x A → m (f x) M) → Carries m M A f

theorem own_graph (dbl : Double m d)
    (g' : Image m A (fun x => pair d x (f x)) g) : Graph m d A g f := by
  intro x xa y
  rw [g']
  constructor
  · rintro ⟨z,_,eq⟩
    obtain ⟨rfl,rfl⟩ := pair_inj dbl eq
    rfl
  · rintro rfl
    exact ⟨x,xa,rfl⟩

theorem total_fn (h : Total m d A B g) :
    ∃ f, (∀ x, m x A → m (f x) B) ∧ Graph m d A g f := by
  classical
  let f := fun x => if p : m x A then Classical.choose (h x p) else B
  refine ⟨f,?_,?_⟩
  · intro x xa
    unfold f
    rw [dite_eq_left xa]
    exact (Classical.choose_spec (h x xa)).1
  · intro x xa y
    unfold f
    rw [dite_eq_left xa]
    exact (Classical.choose_spec (h x xa)).2 y

#print axioms start_bound
#print axioms LevelBound.lift
#print axioms own_graph
#check start_bound

end LaverCopy.Traces.Cumulative
