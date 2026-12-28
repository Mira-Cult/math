import LaverEmbeddingPeriods.UltraFoundation

/-! Collapse the well-founded relation directly on representatives.
Room is ordinary closure under ranges indexed by one fixed type;
it contains no ultrafilter, equivalence-class or graph assumption. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {I : Type v} {V : Type u} {m : Rel V} {d : V → V → V}
    {B M D S T x y z : V} {U : (I → Prop) → Prop}

def Room (m : Rel V) (T : V) (J : Type w) : Prop :=
  ∀ f : J → V, (∀ i, m (f i) T) → ∃ Y, m Y T ∧ ∀ z, m z Y ↔ ∃ i, z=f i

def LowSets (m : Rel V) (T : V) :=
  ∀ Y, m Y T → ∀ p : V → Prop, ∃ Z, m Z T ∧ ∀ z, m z Z ↔ m z Y ∧ p z

theorem Room.segment {J : Type w} (r : Room m T J)
    (sep : LowSets m T) (base : Idx m T) (P : J → Prop)
    (f : ∀ i, P i → Idx m T) :
    ∃ Y : Idx m T, ∀ z, m z Y.val ↔ ∃ i, ∃ h : P i, z=(f i h).val := by
  classical
  let ext := fun i => if h : P i then f i h else base
  obtain ⟨Y,yt,eq⟩ := r (fun i => (ext i).val) (fun i => (ext i).property)
  obtain ⟨Z,zt,cut⟩ := sep Y yt (fun z => ∃ i, ∃ h : P i, z=(f i h).val)
  refine ⟨⟨Z,zt⟩,?_⟩
  intro z
  refine (cut z).trans ⟨fun q => q.2,?_⟩
  intro p
  refine ⟨(eq z).mpr ?_,p⟩
  obtain ⟨i,h,rfl⟩ := p
  refine ⟨i,?_⟩
  unfold ext
  rw [dite_eq_left h]

structure Reading (m : Rel V) (B : V) (U : (I → Prop) → Prop)
    (M : V) (c : Rep m B I → V) : Prop where
  all : ∀ z, m z M ↔ ∃ f, z=c f
  cut : ∀ g z, m z (c g) ↔ ∃ f, Below m B U f g ∧ z=c f

theorem collapse (wf : WellFounded (Below m B U))
    (r : Room m T (Rep m B I)) (sep : LowSets m T) (base : Idx m T) :
    ∃ M, m M T ∧ ∃ c, Reading m B U M c := by
  let step (g : Rep m B I) (v : ∀ f, Below m B U f g → Idx m T) :=
    Classical.choose (r.segment sep base (fun f => Below m B U f g) v)
  let y := wf.fix (C:=fun _ => Idx m T) step
  obtain ⟨Y,yt,eq⟩ := r (fun f => (y f).val) (fun f => (y f).property)
  refine ⟨Y,yt,(fun f => (y f).val),eq,?_⟩
  intro g z
  have rec' : y g=step g (fun f _ => y f) := WellFounded.fix_eq _ _ _
  change m z (y g).val ↔ ∃ f, Below m B U f g ∧ z=(y f).val
  rw [rec']
  refine (Classical.choose_spec (r.segment sep base (fun f => Below m B U f g)
    (fun f _ => y f)) z).trans ?_
  exact ⟨fun ⟨f,h,hf⟩ => ⟨f,h,hf⟩,fun ⟨f,h,hf⟩ => ⟨f,h,hf⟩⟩

variable {c : Rep m B I → V} {f g : Rep m B I}

theorem Reading.trans (h : Reading m B U M c) : Transitive m M := by
  intro y ym x xy
  obtain ⟨g,rfl⟩ := (h.all y).mp ym
  obtain ⟨f,_,xf⟩ := (h.cut _ _).mp xy
  exact (h.all _).mpr ⟨f,xf⟩

theorem Reading.member (h : Reading m B U M c) (f : Rep m B I) : m (c f) M :=
  (h.all _).mpr ⟨f,rfl⟩

theorem Reading.lower (h : Reading m B U M c) (le : Below m B U f g) : m (c f) (c g) :=
  (h.cut _ _).mpr ⟨f,le,rfl⟩

theorem Reading.collapse_eq (h : Reading m B U M c) (u : Ultra U)
    (ext : Ext m) (same : Same m B U f g) : c f=c g := by
  apply ext
  intro z
  rw [h.cut,h.cut]
  exact ⟨fun ⟨a,af,eq⟩ => ⟨a,same.right u af,eq⟩,
    fun ⟨a,ag,eq⟩ => ⟨a,(same.symm u).right u ag,eq⟩⟩

theorem Reading.reflect_eq (h : Reading m B U M c) (u : Ultra U)
    (ext : Ext m) (tr : Transitive m B) (base : Idx m B)
    (wf : WellFounded (Below m B U)) (eq : c f=c g) : Same m B U f g := by
  induction f using wf.induction generalizing g with
  | h f ih =>
    apply lower_ext u ext tr base
    intro a
    constructor
    · intro af
      have p := h.lower af
      rw [eq] at p
      obtain ⟨b,bg,ab⟩ := (h.cut _ _).mp p
      exact ((ih a af ab).symm u).left u bg
    · intro ag
      have p := h.lower ag
      rw [←eq] at p
      obtain ⟨b,bf,ab⟩ := (h.cut _ _).mp p
      exact (ih b bf ab.symm).left u bf

theorem Reading.reflect_lower (h : Reading m B U M c) (u : Ultra U)
    (ext : Ext m) (tr : Transitive m B) (base : Idx m B)
    (wf : WellFounded (Below m B U)) (hit : m (c f) (c g)) : Below m B U f g := by
  obtain ⟨b,bg,fb⟩ := (h.cut _ _).mp hit
  exact (h.reflect_eq u ext tr base wf fb.symm).left u bg

structure QuotientLaw (m : Rel V) (B : V) (U : (I → Prop) → Prop)
    (M : V) (c : Rep m B I → V) : Prop extends Reading m B U M c where
  same : ∀ f g, c f=c g ↔ Same m B U f g
  below : ∀ f g, m (c f) (c g) ↔ Below m B U f g

theorem Reading.laws (h : Reading m B U M c) (u : Ultra U)
    (ext : Ext m) (tr : Transitive m B) (base : Idx m B)
    (wf : WellFounded (Below m B U)) : QuotientLaw m B U M c :=
  ⟨h,fun _ _ => ⟨h.reflect_eq u ext tr base wf,h.collapse_eq u ext⟩,
    fun _ _ => ⟨h.reflect_lower u ext tr base wf,h.lower⟩⟩

#print axioms collapse
#print axioms Reading.laws
#check collapse
#check Reading.laws

end LaverCopy.Traces.Cumulative.Power
