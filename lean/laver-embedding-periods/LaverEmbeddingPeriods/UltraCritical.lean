import LaverEmbeddingPeriods.UltraSemantics

/-! Small ordinals are fixed using completeness, not closure of the
target. This includes the zero ordinal without a selection from zero. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {V : Type u} {m : Rel V} {H : V → V} {B M a b κ τ S T : V}
    {U : (Points m τ → Prop) → Prop} {c : Rep m B (Points m τ) → V}

theorem QuotientLaw.lift_point (q : QuotientLaw m B U M c)
    (u : Ultra U) (base : Idx m B) (ab : m a B) (f : Rep m B (Points m τ)) :
    m (c f) (embed c base a) ↔ U (fun x => m (f x).val a) := by
  refine (q.below f (constantRep _ base a)).trans (u.congr ?_)
  intro i
  rw [constantRep_at base ab]

theorem Measure.bounded (h : Measure m κ τ U) (bk : m b κ)
    (f : Rep m B (Points m τ)) (small : U (fun x => m (f x).val b)) :
    ∃ a, m a b ∧ U (fun x => (f x).val=a) := by
  apply Classical.byContradiction
  intro none
  have no := h.complete b bk (fun a x => (f x).val≠a)
    (fun a ab => h.opp (fun z => none ⟨a,ab,z⟩))
  obtain ⟨x,fb,neg⟩ := h.some (h.meet small no)
  exact neg _ fb rfl

theorem Measure.fixed (h : Measure m κ τ U) (q : QuotientLaw m B U M c)
    (base : Idx m B) (wf : WellFounded m) (ext : Ext m)
    (src : Transitive m B) (kb : m κ B) (ok : Ordinal m κ) :
    ∀ b, m b κ → embed c base b=b := by
  have E := q.elementary h.toUltra base
  intro b
  induction b using wf.induction with
  | h b ih =>
    intro bk
    have bb := src _ kb _ bk
    apply ext
    intro a
    constructor
    · intro ab
      obtain ⟨f,rfl⟩ := (q.all a).mp (q.trans _ (E.1 _ bb) _ ab)
      obtain ⟨z,zb,same⟩ := h.bounded bk f ((q.lift_point h.toUltra base bb f).mp ab)
      have eq : c f=embed c base z := by
        refine (q.same _ _).mpr (h.up same ?_)
        intro x fx
        rw [constantRep_at base (src _ bb _ zb)]
        exact fx
      rwa [eq,ih z zb (ok.1 _ bk _ zb)]
    · intro ab
      have hit := (E.member (src _ bb _ ab) bb).mp ab
      rwa [ih a ab (ok.1 _ bk _ ab)] at hit

#print axioms Measure.bounded
#print axioms Measure.fixed
#check QuotientLaw.lift_point
#check Measure.fixed

end LaverCopy.Traces.Cumulative.Power
