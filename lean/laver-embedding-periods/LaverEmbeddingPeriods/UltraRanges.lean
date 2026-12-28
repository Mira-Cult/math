import LaverEmbeddingPeriods.UltraSemantics
import LaverEmbeddingPeriods.FreshRange

/-! The only range closure needed in the target is the unordered range of
each τ-indexed sequence. At x use the restriction to x, not the whole
sequence, and apply diagonal normality to exclude extra values. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {V : Type u} {m : Rel V} {H : V → V} {B M a b κ τ S T : V}
    {U : (Points m τ → Prop) → Prop} {c : Rep m B (Points m τ) → V}

def Dominates (m : Rel V) (S : V) (J : Type w) :=
  ∀ f : J → V, (∀ i, m (f i) S) → ∃ b, m b S ∧ ∀ i, m (f i) b

theorem Dominates.room {J : Type w} (bound : Dominates m S J)
    (h : Ranks m H S) (os : Ordinal m S) (lim : OpenEnd m S)
    (sep : Intersect m) : Room m (H S) J := by
  intro f into
  let choice := fun i => h.one lim (into i)
  let a := fun i => Classical.choose (choice i)
  have p (i : J) : m (a i) S ∧ m (f i) (H (a i)) :=
    Classical.choose_spec (choice i)
  obtain ⟨b,bs,large⟩ := bound a (fun i => (p i).1)
  obtain ⟨Y,yS,eq⟩ := h.separate sep _ (h.1.above bs) (fun z => ∃ i, z=f i)
  refine ⟨Y,yS,?_⟩
  intro z
  refine (eq z).trans ⟨fun q => q.2,?_⟩
  intro t
  refine ⟨?_,t⟩
  obtain ⟨i,rfl⟩ := t
  exact (h.2 _ (p i).1).mono (h.2 _ bs) ((os.child bs).1 _ (large i)) _ (p i).2

theorem Measure.ranges (h : Measure m κ τ U)
    (q : QuotientLaw m B U M c)
    (room : Room m B (Idx m τ)) (sepB : LowSets m B) (base : Idx m B) :
    AtCap m M τ := by
  intro f into
  let reps := fun a : Idx m τ => (q.all _).mp (into a.val a.property)
  let F := fun a : Idx m τ => Classical.choose (reps a)
  have eq (a : Idx m τ) : f a.val=c (F a) := Classical.choose_spec (reps a)
  let pack := fun x : Points m τ => room.segment sepB base
    (fun a => m a.val x.val) (fun a _ => F a x)
  let R : Rep m B (Points m τ) := fun x => Classical.choose (pack x)
  have hit (x : Points m τ) (z : V) :
      m z (R x).val ↔ ∃ a : Idx m τ, ∃ _ : m a.val x.val, z=(F a x).val :=
    Classical.choose_spec (pack x) z
  refine ⟨c R,q.member R,?_⟩
  intro z
  constructor
  · intro zr
    obtain ⟨g,gg,rfl⟩ := (q.cut R z).mp zr
    let P := fun a (x : Points m τ) => ∃ ha : m a τ, (g x).val=(F ⟨a,ha⟩ x).val
    have point : U (fun x => ∃ a, m a x.val ∧ P a x) := by
      refine h.up gg ?_
      intro x hx
      obtain ⟨a,ax,agree⟩ := (hit x _).mp hx
      exact ⟨a.val,ax,a.property,agree⟩
    obtain ⟨a,ha,hp⟩ := h.press P point
    refine ⟨a,ha,?_⟩
    have same : Same m B U g (F ⟨a,ha⟩) := h.up hp (fun _ t => by
      obtain ⟨_,he⟩ := t
      exact he)
    exact ((q.same _ _).mpr same).trans (eq ⟨a,ha⟩).symm
  · rintro ⟨a,ha,rfl⟩
    have fa : f a=c (F ⟨a,ha⟩) := eq ⟨a,ha⟩
    rw [fa]
    exact q.lower (h.up (h.fine a ha) fun x ax => (hit x _).mpr ⟨⟨a,ha⟩,ax,rfl⟩)

#print axioms Dominates.room
#print axioms Measure.ranges
#check Dominates.room
#check Measure.ranges

end LaverCopy.Traces.Cumulative.Power
