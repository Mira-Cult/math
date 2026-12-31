import NativeExactRankSelector
import NativeExactMasterRankSelector
import GradeRankNamePR
import OrdinalAnalysis.Adapters

/-! Exact rank selection over actual numerical names and selected
reader programs. Host rank extraction uses the unique quiet state;
the selected term itself is executable and independent of that
choice. This adapter does not instantiate an unrelated recursive
machine model. -/
namespace OrdinalAnalysisAdapters.LaverConcrete
open OrdinalAnalysis OrdinalAnalysis.Adapters
open NativeLongAsk NativeLongAsk.HistoricalQuietGraph NativeLazyReceipt NativeConcreteOrdinal
open Ordinal
noncomputable section
namespace FixedRankSelector
open NativeQuery.GradeRankSelector

abbrev Program (g : Nat) :=
  {t : Term // ∃ q : State, Silent t q.val ∧ GradeRoot (g+2) q}
def root (g : Nat) (p : Program g) : State := Classical.choose p.property
def rank (g : Nat) (p : Program g) : Ordinal.{0} := sourceOrdinalRank source (root g p)
def select (g a : Nat) : Program g :=
  ⟨selectTerm g a,by obtain ⟨q,hq,hg,_⟩ := selectTermExact g a; exact ⟨q,hq,hg⟩⟩
theorem selectValue (g a : Nat) : (select g a).val=selectTerm g a := rfl
theorem selectedRank (g a : Nat) :
    rank g (select g a)=Ordinal.typein (nameOrder g).lt a := by
  obtain ⟨q,hs,hg,hr⟩ := selectTermExact g a
  have h := (Classical.choose_spec (select g a).property).1
  have e : root g (select g a)=q :=
    Subtype.ext (silentUnique h hs (root g (select g a)).property.2 q.property.2)
  unfold rank
  rw [e,hr]
theorem cutExhaustion (g : Nat) :
    Capability.Calibration.CutExhaustion (·<·) (·=·)
      (Ordinal.typein (nameOrder g).lt) (gradeNorm (g+2)) := by
  constructor; intro b
  rw [←nameNorm]
  exact ⟨fun h=>by obtain ⟨a,ha⟩ := Ordinal.typein_surj _ h; exact ⟨a,ha.symm⟩,
    fun ⟨a,ha⟩=>ha.symm ▸ Ordinal.typein_lt_type _ a⟩
def selector (g : Nat) : Capability.Calibration.ExactRankSelector
    RealizationBackend.host (Ordinal.typein (nameOrder g).lt) (rank g) (·=·) where
  select := select g
  realization := PUnit.unit
  exact a := (selectedRank g a).symm
def profile (g : Nat) : Profile ⟨s!"Z_{g+2}", "native effective rank names and selected readers", none⟩ Nat := ⟨g⟩
abbrev Dictionary (g : Nat) := Capability.Calibration.ExactRankSelector RealizationBackend.host
  (Ordinal.typein (nameOrder g).lt) (rank g) (·=·)
abbrev CutDictionary (g : Nat) := Capability.Calibration.CutExhaustion (·<·) (·=·)
  (Ordinal.typein (nameOrder g).lt) (gradeNorm (g+2))
instance providesSelector (g : Nat) : Provides (profile g) Dictionary := provide _ _ (selector g)
instance providesCut (g : Nat) : Provides (profile g) CutDictionary := provide _ _ (cutExhaustion g)
example (g : Nat) : Provides (profile g) Dictionary := inferInstance
example (g : Nat) : Provides (profile g) CutDictionary := inferInstance
#print axioms cutExhaustion
#print axioms selector
#print axioms providesSelector
#print axioms providesCut
end FixedRankSelector

namespace GlobalRankSelector
open NativeQuery.LocalMasterSelector
abbrev Program := {t : Term // ∃ g : Nat, ∃ q : State, Silent t q.val ∧ GradeRoot (g+2) q}
def root (p : Program) : State := Classical.choose (Classical.choose_spec p.property)
def rank (p : Program) : Ordinal.{0} := sourceOrdinalRank source (root p)
def select (a : Nat) : Program :=
  ⟨selectTerm a,by obtain ⟨q,hq,hg,_⟩ := selectTermExact a; exact ⟨selectGrade a,q,hq,hg⟩⟩
theorem selectValue (a : Nat) : (select a).val=selectTerm a := rfl
theorem selectedRank (a : Nat) :
    rank (select a)=Ordinal.typein nameOrder.lt a := by
  obtain ⟨q,hs,hg,hr⟩ := selectTermExact a
  have h := (Classical.choose_spec (Classical.choose_spec (select a).property)).1
  have e : root (select a)=q :=
    Subtype.ext (silentUnique h hs (root (select a)).property.2 q.property.2)
  unfold rank
  rw [e,hr]
theorem cutExhaustion :
    Capability.Calibration.CutExhaustion (·<·) (·=·)
      (Ordinal.typein nameOrder.lt) unionCeiling := by
  constructor; intro b
  rw [←nameNorm]
  exact ⟨fun h=>by obtain ⟨a,ha⟩ := Ordinal.typein_surj _ h; exact ⟨a,ha.symm⟩,
    fun ⟨a,ha⟩=>ha.symm ▸ Ordinal.typein_lt_type _ a⟩
def selector : Capability.Calibration.ExactRankSelector RealizationBackend.host
    (Ordinal.typein nameOrder.lt) rank (·=·) where
  select := select
  realization := PUnit.unit
  exact a := (selectedRank a).symm
def profile : Profile ⟨"Z_omega", "native effective rank names and selected readers", none⟩ Unit := ⟨()⟩
abbrev Dictionary (_ : Unit) := Capability.Calibration.ExactRankSelector RealizationBackend.host
  (Ordinal.typein nameOrder.lt) rank (·=·)
abbrev CutDictionary (_ : Unit) := Capability.Calibration.CutExhaustion (·<·) (·=·)
  (Ordinal.typein nameOrder.lt) unionCeiling
instance providesSelector : Provides profile Dictionary := provide _ _ selector
instance providesCut : Provides profile CutDictionary := provide _ _ cutExhaustion
example : Provides profile Dictionary := inferInstance
example : Provides profile CutDictionary := inferInstance
#print axioms cutExhaustion
#print axioms selector
#print axioms providesSelector
#print axioms providesCut
end GlobalRankSelector
end
end OrdinalAnalysisAdapters.LaverConcrete
