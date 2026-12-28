import LaverEmbeddingPeriods.SmallWitness

/-! The image of an externally enumerated discrete chain has no
extra points. We need neither an internal omega nor its fixation. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u
variable {V : Type u} {m : Rel V}
    {D N C a b t : V} {F : V → V} {f : Nat → V}

/-- x < y in the intended ordinal chain and y ⊆ every later point.
The weak containment rather than trichotomy makes uniqueness work by
extensionality alone, without assuming the image chain well-ordered. -/
def Adj (m : Rel V) (C x y : V) :=
  m x y ∧ ∀ z, m z C → m x z → SetImage.Sub m y z

def Discrete (m : Rel V) (C a : V) :=
  ∀ y, m y C → y=a ∨ ∃ x, m x C ∧ Adj m C x y

def adjF : Form :=
  .and (.mem 1 2) (.all (.imp (.mem 0 1) (.imp (.mem 2 0) (inc 3 0))))

def discreteF : Form :=
  .all (.imp (.mem 0 1) (.or (.eq 0 2)
    (.ex (.and (.mem 0 2) (scope adjF none (args 2 0 1))))))

theorem adj_code (tr : Transitive m D) (cD : m C D) (bD : m b D) :
    Sat m D (triple C a b) adjF ↔ Adj m C a b := by
  have q (z : V) : Sat m D (push z (triple C a b)) (inc 3 0) ↔ SetImage.Sub m b z :=
    inc_code tr _ _ _ bD
  change (m a b ∧ ∀ z, m z D → m z C → m a z →
    Sat m D (push z (triple C a b)) (inc 3 0)) ↔ _
  exact ⟨fun h => ⟨h.1,fun z zc az => (q z).mp (h.2 z (tr _ cD _ zc) zc az)⟩,
    fun h => ⟨h.1,fun z _ zc az => (q z).mpr (h.2 z zc az)⟩⟩

theorem discrete_code (tr : Transitive m D) (cD : m C D) :
    Sat m D (triple C a a) discreteF ↔ Discrete m C a := by
  have q (x y : V) (yD : m y D) :
      Sat m D (push x (push y (triple C a a))) (scope adjF none (args 2 0 1))
        ↔ Adj m C x y :=
    (scoped3 tr _ _ _ _ _).trans (adj_code tr cD yD)
  constructor
  · intro h y yc
    have yd := tr _ cD _ yc
    rcases h y yd yc with eq|⟨x,_,xc,step⟩
    · exact Or.inl eq
    · exact Or.inr ⟨x,xc,(q x y yd).mp step⟩
  · intro h y yd yc
    rcases h y yc with eq|⟨x,xc,step⟩
    · exact Or.inl eq
    · exact Or.inr ⟨x,tr _ cD _ xc,xc,(q x y yd).mpr step⟩

theorem Adj.unique (ext : Ext m) (ac : m a C) (bc : m b C)
    (h : Adj m C t a) (k : Adj m C t b) : a=b :=
  incl_eq ext (h.2 b bc k.1) (k.2 a ac h.1)

theorem triple_map (F : V → V) (C a b : V) :
    (fun j => F (triple C a b j)) = triple (F C) (F a) (F b) := by
  funext j; match j with
  | 0 | 1 | _+2 => rfl

theorem image_chain (ext : Ext m) (wf : WellFounded m) (src : Transitive m D)
    (tgt : Transitive m N) (E : Elementary m D N F)
    (cD : m C D) (inside : ∀ i, m (f i) C) (disc : Discrete m C (f 0))
    (step : ∀ i, Adj m C (f i) (f (i+1))) :
    ∀ y, m y (F C) ↔ ∃ i, y=F (f i) := by
  have here (i : Nat) := src _ cD _ (inside i)
  have there (i : Nat) := (E.member (here i) cD).mp (inside i)
  have n := E.1 _ cD
  have next (i : Nat) : Adj m (F C) (F (f i)) (F (f (i+1))) := by
    have source := (adj_code (a:=f i) src cD (here (i+1))).mpr (step i)
    have y := (E.2 adjF _ (triple_in cD (here i) (here (i+1)))).mp source
    rw [triple_map] at y
    exact (adj_code tgt n (E.1 _ (here (i+1)))).mp y
  have ds : Discrete m (F C) (F (f 0)) := by
    have source := (discrete_code src cD).mpr disc
    have y := (E.2 discreteF _ (triple_in cD (here 0) (here 0))).mp source
    rw [triple_map] at y
    exact (discrete_code tgt n).mp y
  intro y
  constructor
  · induction y using wf.induction with
    | h y ih =>
      intro yc
      rcases ds y yc with eq|⟨x,xc,ax⟩
      · exact ⟨0,eq⟩
      · obtain ⟨i,rfl⟩ := ih x ax.1 xc
        exact ⟨i+1,ax.unique ext yc (there (i+1)) (next i)⟩
  · rintro ⟨i,rfl⟩
    exact there i

def Joins (m : Rel V) (C t : V) := ∀ y, m y t ↔ ∃ x, m x C ∧ m y x

def joinF : Form :=
  .all (.bi (.mem 0 2) (.ex (.and (.mem 0 2) (.mem 1 0))))

theorem join_code (tr : Transitive m D) (cD : m C D) (tD : m t D) :
    Sat m D (triple C t t) joinF ↔ Joins m C t := by
  change (∀ y, m y D → (m y t ↔ ∃ x, m x D ∧ m x C ∧ m y x)) ↔ _
  constructor
  · intro h y
    constructor
    · intro yt
      obtain ⟨x,_,xc,yx⟩ := (h _ (tr _ tD _ yt)).mp yt
      exact ⟨x,xc,yx⟩
    · rintro ⟨x,xc,yx⟩
      have xd := tr _ cD _ xc
      exact (h _ (tr _ xd _ yx)).mpr ⟨x,xd,xc,yx⟩
  · intro h y _
    constructor
    · intro yt
      obtain ⟨x,xc,yx⟩ := (h y).mp yt
      exact ⟨x,tr _ cD _ xc,xc,yx⟩
    · rintro ⟨x,_,xc,yx⟩
      exact (h y).mpr ⟨x,xc,yx⟩

theorem map_join (src : Transitive m D) (tgt : Transitive m N)
    (E : Elementary m D N F) (cD : m C D) (tD : m t D) (h : Joins m C t) :
    Joins m (F C) (F t) := by
  have y := (E.2 joinF _ (triple_in cD tD tD)).mp ((join_code src cD tD).mpr h)
  rw [triple_map] at y
  exact (join_code tgt (E.1 _ cD) (E.1 _ tD)).mp y

theorem image_below (ext : Ext m) (wf : WellFounded m) (src : Transitive m D)
    (tgt : Transitive m N) (E : Elementary m D N F)
    (cD : m C D) (tD : m t D) (inside : ∀ i, m (f i) C)
    (disc : Discrete m C (f 0)) (step : ∀ i, Adj m C (f i) (f (i+1)))
    (next : ∀ i, F (f i) = f (i+1)) (join : Joins m C t) :
    SetImage.Sub m (F t) t := by
  intro y yh
  obtain ⟨x,xc,yx⟩ := (map_join src tgt E cD tD join y).mp yh
  obtain ⟨i,rfl⟩ := (image_chain ext wf src tgt E cD inside disc step x).mp xc
  rw [next] at yx
  exact (join y).mpr ⟨f (i+1),inside _,yx⟩

#print axioms image_chain
#print axioms image_below

end LaverCopy.Traces
