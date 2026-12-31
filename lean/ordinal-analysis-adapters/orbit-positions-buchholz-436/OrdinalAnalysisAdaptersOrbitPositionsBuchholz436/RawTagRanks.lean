import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.RawIndexInterpretation
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeTop
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal
noncomputable section
variable {I : Index}

def tagLT (a b : TagCarrier I) := I.before a.val b.val=true

theorem tagTotal (e : Encoding I) (a b : TagCarrier I) :
    tagLT a b ∨ a=b ∨ tagLT b a := by
  rcases Key.trichotomy (e.encode a.val) (e.encode b.val) with h|h|h
  · exact Or.inl ((e.exactOrder _ _ a.property b.property).mp h)
  · exact Or.inr (Or.inl (Subtype.ext (e.inj a.property b.property h)))
  · exact Or.inr (Or.inr ((e.exactOrder _ _ b.property a.property).mp h))

theorem tagOrder (e : Encoding I) (wf : WellFounded (@tagLT I)) : IsWellOrder (TagCarrier I) tagLT where
  wf := wf
  trichotomous a b h h' := by
    rcases tagTotal e a b with l|eq|r
    · exact False.elim (h l)
    · exact eq
    · exact False.elim (h' r)

variable [IsWellOrder (TagCarrier I) (@tagLT I)] (G : GreatestTag I)
abbrev tagHeight : Ordinal := Ordinal.typein tagLT (⟨I.top,G.valid⟩ : TagCarrier I)

theorem tagBelow (a : TagCarrier I) (h : a≠⟨I.top,G.valid⟩) :
    Ordinal.typein tagLT a<tagHeight G := by
  apply (Ordinal.typein_lt_typein tagLT).mpr
  rcases G.max a.val a.property with eq|lt
  · exact False.elim (h (Subtype.ext eq))
  · exact lt

def tagRank (a : TagCarrier I) : ClassicalBuchholz.Generalized.Index (tagHeight G) :=
  if h : a=⟨I.top,G.valid⟩ then ⊤
  else ((Ordinal.ToType.mk ⟨Ordinal.typein tagLT a, tagBelow G a h⟩ :
    (tagHeight G).ToType) : WithTop (tagHeight G).ToType)

theorem tagRank_top (a : TagCarrier I) (h : a=⟨I.top,G.valid⟩) :
    tagRank G a=⊤ := by
  unfold tagRank; exact dite_eq_left h

theorem tagRank_below (a : TagCarrier I) (h : a≠⟨I.top,G.valid⟩) :
    tagRank G a=((Ordinal.ToType.mk ⟨Ordinal.typein tagLT a, tagBelow G a h⟩ :
    (tagHeight G).ToType) : WithTop (tagHeight G).ToType) := by
  unfold tagRank; exact dite_eq_right h

theorem tagRank_exact (a b : TagCarrier I) :
    tagLT a b ↔ tagRank G a<tagRank G b := by
  by_cases ha : a=⟨I.top,G.valid⟩ <;> by_cases hb : b=⟨I.top,G.valid⟩
  · subst a; subst b
    simp [tagRank,←Ordinal.typein_lt_typein tagLT]
  · rw [tagRank_top G a ha,tagRank_below G b hb]
    constructor
    · intro h
      exfalso
      rcases G.max b.val b.property with eq|lt
      · exact hb (Subtype.ext eq)
      · have l : tagLT b a := ha.symm ▸ lt
        exact (lt_asymm ((Ordinal.typein_lt_typein tagLT).mpr h) ((Ordinal.typein_lt_typein tagLT).mpr l))
    · intro h; exact False.elim (not_top_lt h)
  · rw [tagRank_below G a ha,tagRank_top G b hb]
    constructor
    · intro _; exact WithTop.coe_lt_top _
    · intro _
      rcases G.max a.val a.property with eq|lt
      · exact False.elim (ha (Subtype.ext eq))
      · exact hb.symm ▸ lt
  · rw [tagRank_below G a ha,tagRank_below G b hb]
    rw [WithTop.coe_lt_coe,Ordinal.ToType.mk.lt_iff_lt]
    exact (Ordinal.typein_lt_typein tagLT).symm

theorem tagRank_inj : Function.Injective (tagRank G) := by
  intro a b h
  by_contra hn
  -- Use trichotomy of ordinal positions rather than a global Nat order.
  have ine : Ordinal.typein tagLT a≠Ordinal.typein tagLT b := fun e=>hn (Ordinal.typein_injective tagLT e)
  rcases lt_or_gt_of_ne ine with l|r
  · exact (tagRank_exact G a b).mp ((Ordinal.typein_lt_typein tagLT).mp l) |>.ne h
  · exact (tagRank_exact G b a).mp ((Ordinal.typein_lt_typein tagLT).mp r) |>.ne h.symm

theorem tagRank_surj : Function.Surjective (tagRank G) := by
  intro j
  cases j with
  | none => exact ⟨⟨I.top,G.valid⟩,by exact tagRank_top G _ rfl⟩
  | some j =>
    have h : j.toOrd.val<tagHeight G := j.toOrd.property
    have h' : j.toOrd.val<Ordinal.type (@tagLT I) :=
      h.trans (Ordinal.typein_lt_type _ _)
    obtain ⟨a,ha⟩ := Ordinal.typein_surj tagLT h'
    have hn : a≠⟨I.top,G.valid⟩ := by
      rintro rfl
      exact h.ne ha.symm
    refine ⟨a,?_⟩
    rw [tagRank_below G a hn]
    congr 1
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simpa only [OrderIso.symm_apply_apply,Ordinal.ToType.toOrd] using ha

noncomputable def ordinalTags (C : CoherentTags I) : OrdinalTags I (tagHeight G) where
  equiv := Equiv.ofBijective (tagRank G) ⟨tagRank_inj G,tagRank_surj G⟩
  beforeExact := tagRank_exact G
  bottomValid := C.bottomValid
  topValid := G.valid

#print axioms ordinalTags
end
end NativeLongAsk.OrderSemantic.OrbitPosition
