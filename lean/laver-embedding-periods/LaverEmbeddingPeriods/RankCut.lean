import LaverEmbeddingPeriods.TarskiCut

/-! Cumulative ranks at an arbitrary limit, without taking a tower of
layers as given. The recurrence is on *all* ambient sets, with no
purported absoluteness assertion for arbitrary inner models. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

def Intersect (m : Rel V) : Prop :=
  ∀ X, ∀ p : V → Prop, ∃ Y, ∀ z, m z Y ↔ m z X ∧ p z

def OpenEnd (m : Rel V) (a : V) : Prop :=
  ∀ x, m x a → ∃ y, m y a ∧ m x y

def Stage (m : Rel V) (H : V → V) (a : V) : Prop :=
  ∀ x, m x (H a) ↔ ∃ b, m b a ∧ Sub m x (H b)

def Ranks (m : Rel V) (H : V → V) (a : V) : Prop :=
  Stage m H a ∧ ∀ b, m b a → Stage m H b

theorem Ranks.cut (h : Ranks m H a) (oa : Ordinal m a) (ba : m b a) :
    Ranks m H b := ⟨h.2 b ba,fun c cb => h.2 c (oa.1 b ba c cb)⟩

theorem Stage.above (h : Stage m H a) (ba : m b a) : m (H b) (H a) :=
  (h _).mpr ⟨b,ba,incl _⟩

theorem Stage.mono (h : Stage m H a) (k : Stage m H b)
    (ab : Sub m a b) : Sub m (H a) (H b) := by
  intro x xa
  obtain ⟨z,za,xz⟩ := (h x).mp xa
  exact (k x).mpr ⟨z,ab z za,xz⟩

theorem Ranks.trans (h : Ranks m H a) (oa : Ordinal m a) :
    Transitive m (H a) := by
  intro x xa
  obtain ⟨b,ba,xb⟩ := (h.1 x).mp xa
  exact incl_trans xb ((h.2 b ba).mono h.1 (oa.1 b ba))

theorem Ranks.contains (h : Ranks m H a) (oa : Ordinal m a)
    (wf : WellFounded m) : Sub m a (H a) := by
  induction a using wf.induction with
  | h a ih =>
    intro b ba
    exact (h.1 b).mpr ⟨b,ba,ih b ba (h.cut oa ba) (oa.child ba)⟩

theorem Ranks.no_diag (h : Ranks m H a) (oa : Ordinal m a)
    (wf : WellFounded m) : ¬ m a (H a) := by
  induction a using wf.induction with
  | h a ih =>
    intro aa
    obtain ⟨b,ba,p⟩ := (h.1 a).mp aa
    exact ih b ba (h.cut oa ba) (oa.child ba) (p b ba)

theorem Ranks.ord_below (h : Ranks m H a) (oa : Ordinal m a)
    (wf : WellFounded m) (ext : Ext m) (ob : Ordinal m b) (low : m b (H a)) :
    m b a := by
  rcases oa.sub_or_lt ob wf ext with ab|ba
  · rcases oa.sub_cases ob wf ext ab with rfl|ab'
    · exact False.elim (h.no_diag oa wf low)
    · exact False.elim (h.no_diag oa wf (h.trans oa b low a ab'))
  · exact ba

abbrev Idx (m : Rel V) (a : V) := {x // m x a}

def levels (m : Rel V) (a : V) (H : V → V) (i : Idx m a) := H i.val

theorem names_all (m : Rel V) (a : V) : Full m a (fun i : Idx m a => i.val) :=
  ⟨fun b h => ⟨⟨b,h⟩,rfl⟩, fun _ _ eq => Subtype.ext eq⟩

theorem Ranks.step (h : Ranks m H a) :
    StepUp m (H a) (levels m a H) (fun i => i.val) :=
  fun i j ij x _ p => (h.2 _ j.property x).mpr ⟨i.val,ij,p⟩

theorem CountablyOpen (cf : CountablyBounded m a) : OpenEnd m a := by
  intro x xa
  obtain ⟨b,ba,h⟩ := cf (fun _ => x) (fun _ => xa)
  exact ⟨b,ba,h 0⟩

theorem Ranks.one (h : Ranks m H a) (lim : OpenEnd m a) (low : m x (H a)) :
    ∃ b, m b a ∧ m x (H b) := by
  obtain ⟨c,ca,xc⟩ := (h.1 _).mp low
  obtain ⟨b,ba,cb⟩ := lim c ca
  exact ⟨b,ba,(h.2 b ba _).mpr ⟨c,cb,xc⟩⟩

theorem Ranks.compare (h : Ranks m H a) (oa : Ordinal m a)
    (ba : m b a) (ca : m c a) : Sub m (H b) (H c) ∨ Sub m (H c) (H b) := by
  rcases (oa.2 _ ba).2 _ ca with rfl|bc|cb
  · exact Or.inl (incl _)
  · exact Or.inl ((h.2 _ ba).mono (h.2 _ ca) ((oa.2 _ ca).1 _ bc))
  · exact Or.inr ((h.2 _ ca).mono (h.2 _ ba) ((oa.2 _ ba).1 _ cb))

theorem Ranks.joint (h : Ranks m H a) (oa : Ordinal m a) (lim : OpenEnd m a)
    (hx : m x (H a)) (hy : m y (H a)) : ∃ i : Idx m a, m x (H i.val) ∧ m y (H i.val) := by
  obtain ⟨b,ba,xb⟩ := h.one lim hx
  obtain ⟨c,ca,yc⟩ := h.one lim hy
  rcases h.compare oa ba ca with bc|cb
  · exact ⟨⟨c,ca⟩,bc x xb,yc⟩
  · exact ⟨⟨b,ba⟩,xb,cb y yc⟩

theorem Stage.two (h : Stage m H b) (ab : m a b) (dbl : Double m d)
    (hx : m x (H a)) (hy : m y (H a)) : m (d x y) (H b) := by
  refine (h _).mpr ⟨a,ab,?_⟩
  intro z hz
  rcases (dbl x y z).mp hz with rfl|rfl
  · exact hx
  · exact hy

theorem Ranks.square (h : Ranks m H a) (lim : OpenEnd m a)
    (dbl : Double m d) (ba : m b a) :
    ∃ P, m P (H a) ∧ ∀ x y, m x (H b) → m y (H b) → m (pair d x y) P := by
  obtain ⟨c,ca,bc⟩ := lim b ba
  obtain ⟨t,ta,ct⟩ := lim c ca
  refine ⟨H t,h.1.above ta,?_⟩
  intro x y xb yb
  unfold pair
  exact (h.2 t ta).two ct dbl ((h.2 c ca).two bc dbl xb xb)
    ((h.2 c ca).two bc dbl xb yb)

theorem Ranks.separate (h : Ranks m H a) (sep : Intersect m)
    (P : V) (pa : m P (H a)) (p : V → Prop) :
    ∃ B, m B (H a) ∧ ∀ z, m z B ↔ m z P ∧ p z := by
  obtain ⟨b,ba,pb⟩ := (h.1 P).mp pa
  obtain ⟨B,test⟩ := sep P p
  exact ⟨B,(h.1 B).mpr ⟨b,ba,fun z zb => pb z ((test z).mp zb).1⟩,test⟩

theorem Ranks.tower (h : Ranks m H a) (oa : Ordinal m a) (lim : OpenEnd m a)
    (wf : WellFounded m) (ext : Ext m) (dbl : Double m d) (sep : Intersect m) :
    Tower m d (H a) a (levels m a H) (fun i => i.val) where
  ext := ext
  dbl := dbl
  trans := h.trans oa
  layer := fun i => h.1.above i.property
  transL := fun i => (h.cut oa i.property).trans (oa.child i.property)
  comparable := fun i j => h.compare oa i.property j.property
  joint := fun _ _ x y => h.joint oa lim x y
  bound := fun i => h.square lim dbl i.property
  subsets := h.separate sep
  wf := wf
  ord := oa
  low := h.contains oa wf
  level := fun i => i.property
  contains := fun i => (h.cut oa i.property).contains (oa.child i.property) wf
  above := by
    intro x xa
    obtain ⟨b,ba,xb⟩ := lim x xa
    exact ⟨⟨b,ba⟩,xb⟩
  lower := by
    intro i x hx
    obtain ⟨b,bi,xb⟩ := (h.2 i.val i.property x).mp hx
    exact ⟨⟨b,oa.1 _ i.property _ bi⟩,bi,xb⟩

#print axioms Ranks.tower
#print axioms Ranks.ord_below
#print axioms names_all
#print axioms Ranks.step
#check Ranks.tower

end LaverCopy.Traces.Cumulative
