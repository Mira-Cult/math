import LaverEmbeddingPeriods.SquareGraph

/-! A small regularity test with an unchanged domain. Both the
graph and its bound are genuinely quantified object variables. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

def totalF (a b g : Nat) := scope allGraph none (triple a b g)

theorem total_at (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (a b g : Nat)
    (ha : m (σ a) S) (hb : m (σ b) S) (hg : m (σ g) S) :
    Sat m S σ (totalF a b g) ↔ Total m d (σ a) (σ b) (σ g) := by
  have q : localTo m S σ none := True.intro
  exact (scope_code tr allGraph σ none (triple a b g) q).trans
    (total_code ext dbl tr (fun i => σ (triple a b g i)) ha hb hg)

def Shrinks (m : Rel V) (d : V → V → V) (A B g : V) :=
  ∃ b, m b B ∧ Total m d A b g

def Screens (m : Rel V) (d : V → V → V) (S A B : V) :=
  ∀ g, m g S → Total m d A B g → Shrinks m d A B g

def shrinkF (a b g : Nat) : Form :=
  .ex (.and (.mem 0 (b+1)) (totalF (a+1) 0 (g+1)))

def screenF : Form :=
  .all (.imp (totalF 1 2 0) (shrinkF 1 2 0))

theorem shrink_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (a b g : Nat)
    (ha : m (σ a) S) (hb : m (σ b) S) (hg : m (σ g) S) :
    Sat m S σ (shrinkF a b g) ↔ Shrinks m d (σ a) (σ b) (σ g) := by
  constructor
  · rintro ⟨c,cs,cb,h⟩
    exact ⟨c,cb,(total_at ext dbl tr (push c σ) (a+1) 0 (g+1) ha cs hg).mp h⟩
  · rintro ⟨c,cb,h⟩
    have cs := tr _ hb _ cb
    exact ⟨c,cs,cb,(total_at ext dbl tr (push c σ) (a+1) 0 (g+1) ha cs hg).mpr h⟩

theorem screen_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (ha : m (σ 0) S) (hb : m (σ 1) S) :
    Sat m S σ screenF ↔ Screens m d S (σ 0) (σ 1) := by
  constructor
  · intro f g gs t
    exact (shrink_code ext dbl tr (push g σ) 1 2 0 ha hb gs).mp
      (f g gs ((total_at ext dbl tr (push g σ) 1 2 0 ha hb gs).mpr t))
  · intro f g gs t
    exact (shrink_code ext dbl tr (push g σ) 1 2 0 ha hb gs).mpr
      (f g gs ((total_at ext dbl tr (push g σ) 1 2 0 ha hb gs).mp t))

theorem screen_image (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (ha : m A S) (hb : m B S) (h : Screens m d S A B) :
    Screens m d T (F A) (F B) :=
  (screen_code ext dbl tgt _ (E.1 _ ha) (E.1 _ hb)).mp
    ((E.2 screenF (triple A B B) (triple_in ha hb hb)).mp
      ((screen_code ext dbl src _ ha hb).mpr h))

theorem first_screen (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (hb : m B S) (moved : m B (F B)) (fixed : ∀ x, m x B → F x=x)
    (ha : m A B) (oa : Transitive m B) : Screens m d S A B := by
  have hs := src _ hb _ ha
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
    rw [fixed A ha] at h
    obtain ⟨y,yb,u⟩ := t x h
    have xy := (E.pair_member ext dbl src tgt gs (src _ hs _ h)
      (src _ hb _ yb)).mp ((u y).mpr rfl)
    rw [fixed x (oa _ ha _ h),fixed y yb] at xy
    have yz := (uniq y).mp xy
    exact ⟨y,yb,yz.symm ▸ uniq⟩
  exact (shrink_code ext dbl src σ 0 1 2 hs hb gs).mp
    ((E.2 (shrinkF 0 1 2) σ (triple_in hs hb gs)).mpr
      ((shrink_code ext dbl tgt τ 0 1 2 (E.1 _ hs) (E.1 _ hb) (E.1 _ gs)).mpr
        ⟨B,moved,low⟩))

#print axioms first_screen
#print axioms screen_image
#check first_screen
#check screen_image

end LaverCopy.Traces.Cumulative
