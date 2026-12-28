import LaverEmbeddingPeriods.OrdImage

/-! The diagonal detects the critical point and transports through
products even when the final image equals the cutoff exactly. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
  {D M cap : V} {L o : Index → V} {F : V → V} {R : Rel V} {c t : V}

/-- Layers Lᵢ=V_{oᵢ} in D=V_cap, with a proper limit cutoff. -/
structure Tower (m : Rel V) (d : V → V → V) (D cap : V) (L o : Index → V)
    : Prop extends Layers m d D L where
  wf : WellFounded m
  ord : Ordinal m cap
  low : Sub m cap D
  level : ∀ i, m (o i) cap
  contains : ∀ i, Sub m (o i) (L i)
  above : ∀ x, m x cap → ∃ i, m x (o i)
  lower : ∀ i x, m x (L i) → ∃ k, m (o k) (o i) ∧ Sub m x (L k)

/-- The additional requirement beyond Acts is the fixed-level law:
when α is fixed, the full lower rank is fixed as a set. -/
def LayerMap (m : Rel V) (D : V) (L o : Index → V) (M : V) (F : V → V) :=
  Acts m D L D M F ∧ ∀ i, F (o i) = o i → F (L i) = L i

def Segment (m : Rel V) (cap : V) (R : Rel V) (c : V) :=
  (m c cap ∨ c=cap) ∧ ∀ x, m x cap → (R x x ↔ Sub m c x)

theorem Segment.le_cap (h : Segment m cap R c) (ord : Ordinal m cap) :
    Sub m c cap := by
  rcases h.1 with lt|eq
  · exact ord.1 _ lt
  · rw [eq]; exact incl _

theorem Segment.le (h : Segment m cap R c) (k : Segment m cap R t)
    (ord : Ordinal m cap) : Sub m c t := by
  rcases k.1 with lt|eq
  · exact (h.2 t lt).mp ((k.2 t lt).mpr (incl _))
  · rw [eq]; exact h.le_cap ord

theorem Segment.unique (h : Segment m cap R c) (k : Segment m cap R t)
    (ext : Ext m) (ord : Ordinal m cap) : c=t :=
  incl_eq ext (h.le k ord) (k.le h ord)

variable (W : Tower m d D cap L o)
include W

theorem Tower.id_segment : Segment m cap (read m D id) cap := by
  refine ⟨Or.inr rfl,?_⟩
  intro x hx
  exact ⟨fun r => False.elim (no_self W.wf x r.2.2),
    fun sub => False.elim (no_self W.wf x (sub _ hx))⟩

theorem Tower.moves (A : LayerMap m D L o M F)
    (sig : Segment m cap (read m D F) cap) :
    ∀ x, m x cap → F x=x := by
  intro x hx
  have xd := W.low _ hx
  rcases A.1.2.2.2.1.rise W.trans A.1.2.2.1 W.wf W.ext xd (W.ord.child hx) with eq|lt
  · exact eq
  · have sub := (sig.2 _ hx).mp ⟨xd,xd,lt⟩
    exact False.elim (no_self W.wf x (sub _ hx))

/-- No moved ordinal implies pointwise identity. The induction uses an
actual lower supporting layer, not a choice of rank codes. -/
theorem Tower.pointwise (A : LayerMap m D L o M F)
    (sig : Segment m cap (read m D F) cap) :
    ∀ x, m x D → F x=x := by
  have fixed (i : Index) := A.2 i (W.moves A sig _ (W.level i))
  have e := A.1.2.2.2.1
  have all : ∀ a i, o i=a → ∀ x, m x (L i) → F x = x := by
    intro a
    induction a using W.wf.induction with
    | h a ih =>
      intro i ai x xi
      subst a
      have xd := W.toLayers.inside xi
      obtain ⟨k,ki,sub⟩ := W.lower _ _ xi
      have img := (e.order W.trans A.1.2.2.1 xd (W.layer k)).mpr sub
      rw [fixed k] at img
      apply W.ext
      intro y
      have atLow (yk : m y (L k)) : m y (F x) ↔ m y x := by
        have r := (e.member (W.toLayers.inside yk) xd).symm
        rw [ih _ ki k rfl y yk] at r
        exact r
      exact ⟨fun h => (atLow (img _ h)).mp h,fun h => (atLow (sub _ h)).mpr h⟩
  intro x xd
  obtain ⟨i,xi,_⟩ := W.joint x x xd xd
  exact all _ i rfl x xi

theorem Tower.is_identity (A : LayerMap m D L o M F)
    (sig : Segment m cap (read m D F) c) :
    c=cap ↔ read m D F = read m D id := by
  constructor
  · intro eq
    subst c
    have point := W.pointwise A sig
    funext x y
    apply propext
    constructor
    · rintro ⟨hx,hy,h⟩
      rw [point x hx] at h
      exact ⟨hx,hy,h⟩
    · rintro ⟨hx,hy,h⟩
      exact ⟨hx,hy,by rw [point x hx]; exact h⟩
  · intro eq
    rw [eq] at sig
    exact sig.unique W.id_segment W.ext W.ord

theorem Tower.diagonal (A : Acts m D L D M F)
    (sig : Segment m cap R c) (hc : m c cap)
    (x : V) (hx : m x cap) :
    star m d D L (read m D F) R x x ↔ Sub m (F c) x := by
  obtain ⟨i,xi⟩ := W.above _ hx
  obtain ⟨B,b⟩ := W.toLayers.code i R
  have oi := W.level i
  have od := W.low _ oi
  have localDiag : Diagonal m d (o i) B c := by
    intro y yi
    have yl := W.contains i _ yi
    rw [b.2 _ _ yl yl,sig.2 y (W.ord.1 _ oi _ yi)]
  have e := A.2.2.2.1
  have transported := e.diag W.ext W.dbl W.trans A.2.2.1 od b.1 (W.low _ hc) localDiag
  have xi' : m x (F (o i)) := by
    rcases e.rise W.trans A.2.2.1 W.wf W.ext od (W.ord.child oi) with eq|lt
    · rw [eq]; exact xi
    · exact (e.ordinal W.trans A.2.2.1 od (W.ord.child oi)).1 _ lt _ xi
  have xl := W.contains i _ xi
  exact (W.toLayers.read_here A b xl xl).trans (transported x xi')

/-- Proper inputs only. If F(c) reaches cap exactly, use the first
branch; the equality case is not dropped. -/
theorem Tower.minimum (A : Acts m D L D M F)
    (sig : Segment m cap R c) (hc : m c cap) :
    ∃ t, Segment m cap (star m d D L (read m D F) R) t ∧
      ((Sub m cap (F c) ∧ t=cap) ∨ (¬Sub m cap (F c) ∧ t=F c)) := by
  have e := A.2.2.2.1
  have image := e.ordinal W.trans A.2.2.1 (W.low _ hc) (W.ord.child hc)
  rcases W.ord.sub_or_lt image W.wf W.ext with hi|lo
  · refine ⟨cap,⟨Or.inr rfl,?_⟩,Or.inl ⟨hi,rfl⟩⟩
    intro x hx
    rw [W.diagonal A sig hc x hx]
    exact ⟨incl_trans hi, fun bad => False.elim (no_self W.wf x (bad _ hx))⟩
  · refine ⟨F c,⟨Or.inl lo,W.diagonal A sig hc⟩,Or.inr ⟨?_,rfl⟩⟩
    exact fun bad => no_self W.wf _ (bad _ lo)

theorem Tower.total_segment {G : V → V} {N : V}
    (A : LayerMap m D L o M F) (B : LayerMap m D L o N G)
    (sig : Segment m cap (read m D G) c) :
    ∃ t, Segment m cap (star m d D L (read m D F) (read m D G)) t := by
  rcases sig.1 with hc|eq
  · obtain ⟨t,h,_⟩ := W.minimum A.1 sig hc
    exact ⟨t,h⟩
  · rw [(W.is_identity B sig).mp eq, W.toLayers.right_identity A.1]
    exact ⟨cap,W.id_segment⟩

#print Tower
#print LayerMap
#print Segment
#check Tower.minimum
#print axioms Tower.pointwise
#print axioms Tower.minimum
#print axioms Tower.total_segment

end LaverCopy.Traces
