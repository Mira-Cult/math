import GradedClockReflection.StockUpper
import FiniteOrderAnalysis.Internal.ApertureGlassSeparation

namespace GradedClockReflection.StockUpper
open Z3Source
open Aperture.Levels.Zero
open GradedClockReflection.Matrix

/-- The numerical matrix of controlled termination has a literal source
proof of its represented totality in the next finite sort. The formula
uses the repository's existing PR graph representation; conversion to
a first-order arithmetical computation formula is a separate result. -/
theorem nextSort (g : Nat) :
    ∃ p : Pf, infer (Ctx.empty (g+3)) p =
      some ⟨[],[sentence (gradeMatrix g)]⟩ :=
  fromStock (by omega) g (allWidths g)

#print axioms nextSort
end GradedClockReflection.StockUpper
