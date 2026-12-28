import LaverEmbeddingPeriods.UltraShift

/-! Hostile control: concentrating only at the full set satisfies
all the filter laws, including diagonal normality and arbitrary
completeness. It cannot realize even one proper order-type jump. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {V : Type u} {m : Rel V} {H : V → V} {B M a b κ τ S T : V}
    {U : (Points m τ → Prop) → Prop} {c : Rep m B (Points m τ) → V}

def delta (m : Rel V) (τ : V) : (Points m τ → Prop) → Prop :=
  fun P => P ⟨τ,incl _⟩

theorem delta_laws (m : Rel V) (κ τ : V) :
    Measure m κ τ (delta m τ) where
  top := True.intro
  bot := fun h => h
  up := fun a k => k _ a
  meet := fun p q => ⟨p,q⟩
  alt := fun P => Classical.em (P ⟨τ,incl _⟩)
  complete := fun _ _ _ k => k
  fine := fun _ h => h
  normal := fun _ k => k

theorem delta_stay (bt : Sub m b τ) :
    delta m τ (fun x => Window m b b x.val) :=
  ⟨id,fun _ h => ⟨bt _ h,h⟩,fun y h _ => ⟨y,h,rfl⟩,fun _ _ _ _ => Iff.rfl⟩

theorem delta_reject (wf : WellFounded m) (ext : Ext m) (ob : Ordinal m b)
    (ab : m a b) (bt : Sub m b τ) :
    ¬ delta m τ (fun x => Window m a b x.val) := by
  rintro ⟨f,into,onto,pres⟩
  have eq : a=b := by
    refine rigid wf ext (ob.child ab).1 ob.1 (fun x y => m x a ∧ f x=y)
      (fun x h => ⟨_,(into _ h).2,h,rfl⟩) ?_ ?_
    · intro y h
      obtain ⟨x,hx,xy⟩ := onto y h (bt y h)
      exact ⟨x,hx,hx,xy⟩
    · rintro x _ y _ ⟨xa,rfl⟩ ⟨ya,rfl⟩
      exact pres x y xa ya
  exact no_self wf b (eq ▸ ab)

/-- In fact the real concentration axiom excludes *every* singleton,
without making nonprincipality another ambient input. -/
theorem Measure.no_atom (h : Measure m κ τ U) (wf : WellFounded m)
    (ext : Ext m) (ob : Ordinal m b) (ab : m a b) (bt : Sub m b τ)
    (win : U (fun x => Window m a b x.val)) (x : Points m τ) :
    ¬ U (fun y => y=x) := by
  intro atom
  have top : x.val=τ := by
    apply ext
    intro z
    refine ⟨x.property z,?_⟩
    intro zt
    obtain ⟨y,rfl,zy⟩ := h.some (h.meet atom (h.fine z zt))
    exact zy
  obtain ⟨y,eq,yes⟩ := h.some (h.meet atom win)
  apply delta_reject wf ext ob ab bt
  change Window m a b τ
  rw [eq,top] at yes
  exact yes

#print axioms delta_laws
#print axioms delta_reject
#print axioms Measure.no_atom
#check delta_stay
#check delta_reject
#check Measure.no_atom

end LaverCopy.Traces.Cumulative.Power
