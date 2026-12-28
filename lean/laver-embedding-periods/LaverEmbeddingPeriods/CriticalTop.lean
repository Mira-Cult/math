import LaverEmbeddingPeriods.RankCut

/-! Critical ordinals have a fixed infinite test domain strictly
below them. We do not need to identify an object-language ω, let
alone postulate that the embedding fixes an encoding of it. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

def Live (m : Rel V) (a : V) := (∃ x, m x a) ∧ OpenEnd m a

def liveF : Form :=
  .and (.ex (.mem 0 1))
    (.all (.imp (.mem 0 1) (.ex (.and (.mem 0 2) (.mem 1 0)))))

theorem live_code (tr : Transitive m S) (σ : Nat → V) (ha : m (σ 0) S) :
    Sat m S σ liveF ↔ Live m (σ 0) := by
  change ((∃ x, m x S ∧ m x (σ 0)) ∧
         ∀ x, m x S → m x (σ 0) → ∃ y, m y S ∧ m y (σ 0) ∧ m x y) ↔ _
  constructor
  · rintro ⟨⟨x,_,xa⟩,f⟩
    refine ⟨⟨x,xa⟩,?_⟩
    intro z za
    obtain ⟨w,_,wa,zw⟩ := f z (tr _ ha _ za) za
    exact ⟨w,wa,zw⟩
  · rintro ⟨⟨x,xa⟩,f⟩
    refine ⟨⟨x,tr _ ha _ xa,xa⟩,?_⟩
    intro z _ za
    obtain ⟨w,wa,zw⟩ := f z za
    exact ⟨w,tr _ ha _ wa,wa,zw⟩

theorem live_image (E : Elementary m S T F) (src : Transitive m S)
    (tgt : Transitive m T) (ha : m a S) (h : Live m a) :
    Live m (F a) := by
  have e := (E.2 liveF (fun _ => a) (fun _ => ha)).mp
    ((live_code src _ ha).mpr h)
  exact (live_code tgt _ (E.1 _ ha)).mp e

theorem critical_live (E : Elementary m S T F) (src : Transitive m S)
    (tgt : Transitive m T) (ha : m a S) (moved : m a (F a))
    (fixed : ∀ x, m x a → F x=x) : Live m a := by
  have at' := tgt _ (E.1 _ ha) _ moved
  constructor
  · obtain ⟨x,_,xa⟩ := (E.2 (.ex (.mem 0 1)) (fun _ => a)
      (fun _ => ha)).mpr ⟨a,at',moved⟩
    exact ⟨x,xa⟩
  · intro x xa
    obtain ⟨y,_,ya,xy⟩ := (E.2 (.ex (.and (.mem 0 2) (.mem 1 0)))
      (triple x a a) (triple_in (src _ ha _ xa) ha ha)).mpr
        ⟨a,at',moved,show m (F x) a from (fixed x xa).symm ▸ xa⟩
    exact ⟨y,ya,xy⟩

theorem critical_domain (E : Elementary m S T F) (src : Transitive m S)
    (tgt : Transitive m T) (ha : m a S) (moved : m a (F a))
    (fixed : ∀ x, m x a → F x=x) : ∃ b, m b a ∧ Live m b := by
  have ta := tgt _ (E.1 _ ha) _ moved
  have live := critical_live E src tgt ha moved fixed
  have read : Sat m T (push a (fun _ => F a)) liveF :=
    (live_code tgt (push a (fun _ => F a)) ta).mpr live
  obtain ⟨b,bs,ba,h⟩ := (E.2 (.ex (.and (.mem 0 1) liveF))
    (fun _ => a) (fun _ => ha)).mpr ⟨a,ta,moved,read⟩
  exact ⟨b,ba,(live_code src (push b (fun _ => a)) bs).mp h⟩

def ShortRun (m : Rel V) (a : V) (f : Nat → Idx m a) :=
  LeastIndex m Subtype.val (fun _ => True) (f 0) ∧
  ∀ i, LeastIndex m Subtype.val (fun x => m (f i).val x.val) (f (i+1))

theorem Live.short (h : Live m a) (wf : WellFounded m) :
    ∃ f, ShortRun m a f := by
  obtain ⟨x,xa⟩ := h.1
  obtain ⟨z,start⟩ := min_level wf (fun i : Idx m a => i.val)
    (P:=fun _ => True) ⟨⟨x,xa⟩,True.intro⟩
  have step (i : Idx m a) :
      ∃ j : Idx m a, LeastIndex m Subtype.val (fun p => m i.val p.val) j := by
    obtain ⟨y,ya,iy⟩ := h.2 i i.property
    exact min_level wf _ ⟨⟨y,ya⟩,iy⟩
  let f := fun i => Nat.rec (motive:=fun _ => Idx m a) z
    (fun _ j => Classical.choose (step j)) i
  exact ⟨f,start,fun i => Classical.choose_spec (step (f i))⟩

theorem short_least (oa : Ordinal m a) {P : Idx m a → Prop} {x y : Idx m a}
    (f : LeastIndex m Subtype.val P x) (g : LeastIndex m Subtype.val P y) : x=y := by
  apply Subtype.ext
  rcases (oa.2 _ x.property).2 _ y.property with eq|u|u
  · exact eq
  · exact False.elim (g.2 _ f.1 u)
  · exact False.elim (f.2 _ g.1 u)

theorem ShortRun.unique (oa : Ordinal m a) {f g : Nat → Idx m a}
    (h : ShortRun m a f) (k : ShortRun m a g) : f=g := by
  funext n
  induction n with
  | zero => exact short_least oa h.1 k.1
  | succ n ih =>
    have hit := h.2 n
    rw [ih] at hit
    exact short_least oa hit (k.2 n)

theorem ShortRun.rise (oa : Ordinal m a) {f : Nat → Idx m a}
    (h : ShortRun m a f) {i j : Nat} (lt : i<j) : m (f i).val (f j).val := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|sm
    · exact (h.2 _).1
    · exact (oa.2 _ (f (j+1)).property).1 _ (h.2 j).1 _ (ih sm)

theorem ShortRun.injective (oa : Ordinal m a) (wf : WellFounded m)
    {f : Nat → Idx m a} (h : ShortRun m a f) :
    Function.Injective (fun n => (f n).val) := by
  intro i j eq
  rcases Nat.lt_trichotomy i j with ij|ij|ji
  · have p := h.rise oa ij
    rw [show (f i).val=(f j).val from eq] at p
    exact False.elim (no_self wf _ p)
  · exact ij
  · have p := h.rise oa ji
    rw [show (f i).val=(f j).val from eq] at p
    exact False.elim (no_self wf _ p)

#print axioms critical_domain
#print axioms live_image
#print axioms Live.short
#print axioms ShortRun.unique
#print axioms ShortRun.injective
#check critical_domain

end LaverCopy.Traces.Cumulative
