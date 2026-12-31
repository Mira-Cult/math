import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.CollapseOrdinalValue
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.PrependOrdinalValue
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz Generalized Ordinal
noncomputable section

/-- Actual coherent numerical index together with its derived
well-foundedness, not a semantic ordinal label. -/
structure CoherentOrdinalIndex where
  source : CoherentEffectiveIndex
  wo : IsWellOrder (TagCarrier source.effective.index) (@tagLT source.effective.index)

abbrev CoherentOrdinalIndex.height (a : CoherentOrdinalIndex) : Ord :=
  @tagHeight a.source.effective.index a.wo a.source.greatest

def CoherentOrdinalIndex.prependOne (a : CoherentOrdinalIndex) : CoherentOrdinalIndex :=
  ⟨a.source.prependOne,@prependWO a.source.effective.index a.source.tags a.source.effective.encoding a.wo⟩

theorem CoherentOrdinalIndex.prependHeight (a : CoherentOrdinalIndex) :
    a.prependOne.height=1+a.height :=
  @prependHeightExact a.source.effective.index a.source.tags a.source.effective.encoding a.source.greatest a.wo

def CoherentOrdinalIndex.labels (a : CoherentOrdinalIndex) :
    OrdinalTags a.source.effective.index a.height :=
  @ordinalTags a.source.effective.index a.wo a.source.greatest a.source.tags

instance CoherentOrdinalIndex.countableLabels (a : CoherentOrdinalIndex) :
    Countable (Generalized.Index a.height) :=
  a.labels.equiv.symm.injective.countable

instance CoherentOrdinalIndex.positivePrepend (a : CoherentOrdinalIndex) :
    Fact (0<a.prependOne.height) := ⟨by rw [a.prependHeight]; exact zero_lt_one.trans_le le_self_add⟩

/-- Same literal G used by the operational numerical index algebra. -/
noncomputable def CoherentOrdinalIndex.G (a : CoherentOrdinalIndex) : CoherentOrdinalIndex :=
  ⟨a.source.G,collapseOrdinalWO a.prependOne.labels a.prependOne.source.tags⟩

theorem CoherentOrdinalIndex.G_source (a : CoherentOrdinalIndex) :
    a.G.source=a.source.G := rfl

theorem CoherentOrdinalIndex.G_height (a : CoherentOrdinalIndex) :
    a.G.height=Generalized.benchmark a.prependOne.height :=
  collapseHeightExact a.prependOne.labels a.prependOne.source.tags

theorem CoherentOrdinalIndex.G_strict (a : CoherentOrdinalIndex) :
    a.height<a.G.height := by
  rw [a.G_height]
  exact (show a.height≤a.prependOne.height by rw [a.prependHeight]; exact le_add_self).trans_lt
    (benchmark_strict (κ:=a.prependOne.height))

noncomputable def CoherentOrdinalIndex.G_iterate (a : CoherentOrdinalIndex) : Nat→CoherentOrdinalIndex
  | 0=>a
  | n+1=>(a.G_iterate n).G

theorem CoherentOrdinalIndex.G_iterate_source (a : CoherentOrdinalIndex) (n : Nat) :
    (a.G_iterate (n+1)).source=(a.G_iterate n).source.G := rfl

theorem CoherentOrdinalIndex.G_iterate_strict (a : CoherentOrdinalIndex) (n : Nat) :
    (a.G_iterate n).height < (a.G_iterate (n+1)).height :=
  (a.G_iterate n).G_strict

#print axioms CoherentOrdinalIndex.G_height
#print axioms CoherentOrdinalIndex.G_iterate_strict
end
end NativeLongAsk.OrderSemantic.OrbitPosition
