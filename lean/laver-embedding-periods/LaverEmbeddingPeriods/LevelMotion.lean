import LaverEmbeddingPeriods.RankCut
import LaverEmbeddingPeriods.LevelDiagram

/-! Restriction to a resident set, image of a true level, and
pointwise fixation below the first moved ordinal. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

theorem small_set (E : Elementary m S T F) (src : Transitive m S) (tgt : Transitive m T)
    (aS : m A S) : Elementary m A (F A) F := by
  refine ⟨fun x xa => (E.member (src _ aS _ xa) aS).mp xa,?_⟩
  intro p σ val
  have ok : ∀ i, m (push A σ i) S := by
    intro i
    cases i with
    | zero => exact aS
    | succ i => exact src A aS _ (val i)
  have left := scope_code src p (push A σ) (some 0) Nat.succ aS
  have right := scope_code tgt p (fun i => F (push A σ i)) (some 0) Nat.succ (E.1 _ aS)
  exact left.symm.trans ((E.2 _ _ ok).trans right)

theorem make_id (E : Elementary m S T F) (h : ∀ x, m x S → F x=x) :
    Elementary m S T id := by
  refine ⟨fun x xs => ?_,?_⟩
  · change m x T
    have p := E.1 _ xs
    rwa [h x xs] at p
  · intro p σ val
    have same : (fun i => F (σ i))=σ := funext fun i => h _ (val i)
    have q := E.2 p σ val
    rw [same] at q
    exact q

open LevelDiagram

theorem Ranks.label (h : Ranks m H S) (os : Ordinal m S) (lim : OpenEnd m S)
    (wf : WellFounded m) (ext : Ext m) (dbl : Double m d) (sep : Intersect m)
    (aS : m a S) : Label m (H S) namesF a (H a) := by
  let W := h.tower os lim wf ext dbl sep
  have code := names_level W (names_all m S) h.step ⟨a,aS⟩
  exact (names_code ext dbl W.trans (W.low a aS)).mpr code

theorem Ranks.image_below (h : Ranks m H S) (k : Ranks m H T)
    (os : Ordinal m S) (ot : Ordinal m T) (wf : WellFounded m) (ext : Ext m)
    (E : Elementary m (H S) (H T) F) (aS : m a S) : m (F a) T :=
  k.ord_below ot wf ext
    (E.ordinal (h.trans os) (k.trans ot) (h.contains os wf a aS) (os.child aS))
    (E.1 _ (h.contains os wf a aS))

theorem Ranks.image (h : Ranks m H S) (k : Ranks m H T)
    (os : Ordinal m S) (ot : Ordinal m T) (limS : OpenEnd m S) (limT : OpenEnd m T)
    (wf : WellFounded m) (ext : Ext m) (dbl : Double m d) (sep : Intersect m)
    (E : Elementary m (H S) (H T) F) (aS : m a S) : F (H a) = H (F a) := by
  have at' := h.image_below k os ot wf ext E aS
  have ha := k.contains ot wf _ at'
  have low := E.1 _ (h.1.above aS)
  have mapped := map_label E (h.contains os wf _ aS) (h.1.above aS)
    (h.label os limS wf ext dbl sep aS)
  have actual := k.label ot limT wf ext dbl sep at'
  have real := k.1.above at'
  have mono' := mono ext dbl (k.trans ot) wf
  exact incl_eq ext (mono' _ _ _ _ ha low ha real mapped actual (incl _))
    (mono' _ _ _ _ ha real ha low actual mapped (incl _))

theorem pointwise (h : Ranks m H S) (os : Ordinal m S)
    (wf : WellFounded m) (ext : Ext m) (tgt : Transitive m T)
    (E : Elementary m (H S) T F)
    (commute : ∀ c, m c S → F (H c)=H (F c))
    (aS : m a S) (fixed : ∀ c, m c a → F c=c) :
    ∀ x, m x (H a) → F x=x := by
  induction a using wf.induction with
  | h a ih =>
    intro x xa
    obtain ⟨b,ba,xb⟩ := (h.2 _ aS x).mp xa
    have bS := os.1 _ aS _ ba
    have fixB := ih b ba bS (fun c cb => fixed c ((os.child aS).1 _ ba _ cb))
    have xS := h.trans os _ (h.1.above aS) _ xa
    have low := (E.order (h.trans os) tgt xS (h.1.above bS)).mpr xb
    rw [commute b bS,fixed b ba] at low
    apply ext
    intro y
    have test (yb : m y (H b)) : m y x ↔ m y (F x) := by
      have eq := E.member (h.trans os _ (h.1.above bS) _ yb) xS
      rwa [fixB y yb] at eq
    exact ⟨fun p => (test (low _ p)).mpr p, fun p => (test (xb _ p)).mp p⟩

theorem adjacent (h : Ranks m H S) (os : Ordinal m S)
    (wf : WellFounded m) (ext : Ext m) (dbl : Double m d)
    (tgt : Transitive m T) (E : Elementary m (H S) T F)
    (commute : ∀ c, m c S → F (H c)=H (F c))
    (u : Nat → V) (fixed : ∀ x, m x (u 0) → F x=x)
    (n : Nat) (low : ∀ i, i≤n → m (u i) S)
    (next : ∀ i, i<n → F (u i)=u (i+1)) :
    Elementary m (H (u n)) (F (H (u n))) id := by
  induction n with
  | zero =>
    have z := low 0 (Nat.le_refl _)
    exact make_id (small_set E (h.trans os) tgt (h.1.above z))
      (pointwise h os wf ext tgt E commute z fixed)
  | succ n ih =>
    have prev := ih (fun i k => low i (Nat.le_succ_of_le k))
      (fun i k => next i (Nat.lt_succ_of_lt k))
    have z := low n (Nat.le_succ n)
    rw [commute _ z, next n (Nat.lt_succ_self n)] at prev
    have out := E.lift_inside ext dbl (h.trans os) tgt (h.1.above z)
      (h.1.above (low (n+1) (Nat.le_refl _))) prev
    rwa [commute _ z,next n (Nat.lt_succ_self n)] at out

#print axioms small_set
#print axioms make_id
#print axioms Ranks.image
#print axioms pointwise
#print axioms adjacent
#check Ranks.image
#check adjacent

end LaverCopy.Traces.Cumulative
