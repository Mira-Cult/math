import AggregateCapabilities
import NativeGradeRootOrdinals
import OrdinalAnalysis.Refutation

/-! Exact source-theory threshold for the actual rooted width-choice
comparison. Unlike numerical controlled termination this is a literal
second-order well-order sentence, for the nominated numerical order itself. -/
set_option autoImplicit false
namespace FiniteOrderAnalysis.MasterGradePositions.WideRefutations
open OrdinalAnalysis OrdinalAnalysis.Adapters Aperture Aperture.Bridge Z3Source
open NativeLongAsk.OrderSemantic.AggregateCalibration (stockNamedBase literalOrder numericalWFMeaning)

structure WideClaim where
  grade : Nat
  ceiling : Nat

abbrev WideFormula (c : WideClaim) := WO (Formula.formula (Graded.Wide.program c.grade))
abbrev WideWF (c : WideClaim) :=
  Capability.Justification.ObjectWF (stockNamedBase c.ceiling)
    (literalOrder (Graded.Wide.program c.grade))
    (Aperture.Model.holds Aperture.Model.initial) (WideFormula c)

def key : AdapterKey := ⟨"finite-order arithmetic", "rooted all-width physical clock comparison", none⟩
def profile (g k : Nat) : Profile key WideClaim := ⟨⟨g,k⟩⟩

/-- Exact grade threshold from the original Stock proof checker. -/
theorem belowThreshold (g k : Nat) (h : k < g+3) : WideWF (profile g k).target → False := by
  intro w
  have e : Aperture.Levels.Zero.AcceptedAt g k :=
    ⟨w.derivation.proof, of_decide_eq_true w.derivation.accepted⟩
  exact Nat.not_le_of_gt h ((Aperture.Levels.Zero.sharp g k).mp e)

scoped instance sameSortRefuted (g : Nat) : Refutes (profile g (g+2)) WideWF :=
  refute _ _ (belowThreshold g (g+2) (by omega))

noncomputable def atNextSort (g : Nat) : WideWF (profile g (g+3)).target where
  meaning := ⟨numericalWFMeaning _⟩
  derivation := ⟨Classical.choose (Aperture.Levels.Zero.allWidths g),
    decide_eq_true (Classical.choose_spec (Aperture.Levels.Zero.allWidths g))⟩

noncomputable scoped instance nextSortProvided (g : Nat) : Provides (profile g (g+3)) WideWF :=
  provide _ _ (atNextSort g)

open scoped FiniteOrderAnalysis.MasterGradePositions.WideRefutations in
noncomputable def nextCertificate (g : Nat) : WideWF (profile g (g+3)).target :=
  evidence (profile g (g+3)) WideWF

open scoped FiniteOrderAnalysis.MasterGradePositions.WideRefutations in
theorem notSameCertificate (g : Nat) : WideWF (profile g (g+2)).target → False :=
  refutation (profile g (g+2)) WideWF

#print axioms sameSortRefuted
#print axioms nextSortProvided
#print axioms notSameCertificate
end FiniteOrderAnalysis.MasterGradePositions.WideRefutations
