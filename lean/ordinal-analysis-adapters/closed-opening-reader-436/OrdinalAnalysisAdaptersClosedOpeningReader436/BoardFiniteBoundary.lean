import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBetaFixed
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz
open Ordinal ClassicalBuchholz
open scoped Ordinal

theorem countableTypeinValue (t : CountableTerm) : Ordinal.typein countableRelation t=unionValue t.val := by
  induction t using countableWellOrder.wf.induction with
  | h t ih =>
    apply le_antisymm
    · by_contra! H
      obtain ⟨u,hu⟩ := Ordinal.typein_surj countableRelation (H.trans (Ordinal.typein_lt_type _ _))
      have hlu : countableRelation u t := (Ordinal.typein_lt_typein countableRelation).1 (hu ▸ H)
      exact ((unionValue_compare u t).1 hlu).ne ((ih u hlu).symm.trans hu)
    · by_contra! H
      obtain ⟨u,hu⟩ := unionValue_surjective (H.trans (unionValue_lt t))
      have hlu : countableRelation u t := (unionValue_compare u t).2 (hu ▸ H)
      exact ((Ordinal.typein_lt_typein countableRelation).2 hlu).ne ((ih u hlu).trans hu)

theorem finiteLevelOrdinary (m : Nat) (hm : 0<m) : finiteLevelOrdinal m=benchmark m := by
  let c : CountableTerm := ⟨freshMarker m,freshMarker_countable m⟩
  change Ordinal.typein countableRelation c=benchmark m
  rw [countableTypeinValue]
  apply le_antisymm
  · by_contra! h
    obtain ⟨u,hu⟩:=unionValue_surjective (h.trans (unionValue_lt c))
    have hu' := (unionValue_compare u c).2 (hu ▸ h)
    let z : FreshCut m := ⟨u.val,u.property.1,hu'⟩
    have hval := fresh_value_lt hm z
    rw [←unionValue_eq hm u.property.1 (fresh_bounded z.property),hu] at hval
    exact hval.false
  · by_contra! h
    obtain ⟨u,hu⟩:=fresh_surjective (m:=m) h
    let z : CountableTerm := ⟨u.val,fresh_below_countable m u.property⟩
    have hlt := (unionValue_compare z c).1 u.property.2
    rw [unionValue_eq hm u.property.1 (fresh_bounded u.property),hu] at hlt
    exact hlt.false

#print axioms countableTypeinValue
#print axioms finiteLevelOrdinary
end ParameterFreeReaders.Buchholz
