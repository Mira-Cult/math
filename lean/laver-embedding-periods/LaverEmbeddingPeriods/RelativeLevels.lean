import LaverEmbeddingPeriods.LevelMotion

/-! A transferred name in an inner target names precisely the
intersection of the external rank with that target. It does not
say that the rank is full. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y g M N : V} {F f p : V → V}

open LevelDiagram

def Relative (m : Rel V) (M A B : V) :=
  ∀ z, m z B ↔ m z A ∧ m z M

theorem Relative.sub (r : Relative m M A B) : Sub m B A :=
  fun z zb => ((r z).mp zb).1

theorem Relative.full (r : Relative m M A B) (ext : Ext m)
    (all : Sub m A M) : B=A :=
  ext B A (fun z => (r z).trans ⟨fun p => p.1,fun q => ⟨q,all _ q⟩⟩)

theorem relative_level (wf : WellFounded m) (tr : Transitive m M)
    (oa : Ordinal m a) (ha : Ranks m H a) (am : m a M) (bm : m B M)
    (name : Names m d M a B) : Relative m M (H a) B := by
  obtain ⟨_,p,_,pane,recurs⟩ := name
  have read (c : V) : (m c a ∨ c=a) → ∀ z, m z M →
      (field m d p c z ↔ m z (H c)) := by
    induction c using wf.induction with
    | h c ih =>
      intro ca z zm
      have aux : Sub m c a ∧ m c M ∧ Stage m H c := by
        rcases ca with h|rfl
        · exact ⟨oa.1 _ h,tr _ am _ h,ha.2 _ h⟩
        · exact ⟨incl _,am,ha.1⟩
      obtain ⟨cb,cm,stage⟩ := aux
      rw [recurs _ cm ca _ zm,stage z]
      constructor
      · rintro ⟨e,ec,k⟩
        exact ⟨e,ec,fun w wz => (ih e ec (Or.inl (cb _ ec)) w
          (tr _ zm _ wz)).mp (k w wz)⟩
      · rintro ⟨e,ec,k⟩
        exact ⟨e,ec,fun w wz => (ih e ec (Or.inl (cb _ ec)) w
          (tr _ zm _ wz)).mpr (k w wz)⟩
  intro z
  have same (zm : m z M) := (pane z zm).symm.trans (read a (Or.inr rfl) z zm)
  exact ⟨fun zb => ⟨(same (tr _ bm _ zb)).mp zb,tr _ bm _ zb⟩,
    fun ⟨za,zm⟩ => (same zm).mpr za⟩

theorem transported_level (wf : WellFounded m) (ext : Ext m) (dbl : Double m d)
    (sep : Intersect m) (k : Ranks m H T) (ot : Ordinal m T)
    (st : m S T) (limS : OpenEnd m S)
    (tr : Transitive m M) (small : Sub m M (H T))
    (E : Elementary m (H S) M F) (aS : m a S) :
    m (F a) T ∧ Relative m M (H (F a)) (F (H a)) := by
  have os := ot.child st
  have h := k.cut ot st
  have lo := h.contains os wf _ aS
  have ord := E.ordinal (h.trans os) tr lo (os.child aS)
  have ft := k.ord_below ot wf ext ord (small _ (E.1 _ lo))
  have lab := map_label E lo (h.1.above aS) (h.label os limS wf ext dbl sep aS)
  exact ⟨ft,relative_level wf tr ord (k.cut ot ft) (E.1 _ lo) (E.1 _ (h.1.above aS))
    ((names_code ext dbl tr (E.1 _ lo)).mp lab)⟩

theorem fixed_pointwise (h : Ranks m H S) (os : Ordinal m S)
    (wf : WellFounded m) (ext : Ext m) (tr : Transitive m M)
    (E : Elementary m (H S) M F)
    (commute : ∀ c, m c S → Sub m (F (H c)) (H (F c)))
    (aS : m a S) (fixed : ∀ c, m c a → F c=c) :
    ∀ x, m x (H a) → F x=x := by
  induction a using wf.induction with
  | h a ih =>
    intro x xa
    obtain ⟨b,ba,xb⟩ := (h.2 _ aS x).mp xa
    have bS := os.1 _ aS _ ba
    have fixB := ih b ba bS (fun c cb => fixed c ((os.child aS).1 _ ba _ cb))
    have xS := h.trans os _ (h.1.above aS) _ xa
    have low := incl_trans ((E.order (h.trans os) tr xS (h.1.above bS)).mpr xb)
      (commute b bS)
    rw [fixed b ba] at low
    apply ext
    intro y
    have test (yb : m y (H b)) : m y x ↔ m y (F x) := by
      have eq := E.member (h.trans os _ (h.1.above bS) _ yb) xS
      rwa [fixB y yb] at eq
    exact ⟨fun p => (test (low _ p)).mpr p, fun p => (test (xb _ p)).mp p⟩

#print axioms relative_level
#print axioms transported_level
#print axioms fixed_pointwise
#check transported_level

end LaverCopy.Traces.Cumulative
