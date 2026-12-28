import GradedClocks.Internal.ApertureHistory
import GradedClocks.Internal.ApertureKBAdapter

namespace Aperture.KB
open Bridge
-- Abstract interface. ApertureCalibration supplies the PR compiler and
-- isolates the remaining checked proof of each closed history sentence.
def Generated (rep : Representation) :=
  ∀ d, ∃ i : Input rep, ∀ y x, test i.code y x = checker d y x

theorem generated {rep} (gen : Generated rep) : ProvesKB rep := by
  intro d
  obtain ⟨i,h⟩ := gen d
  exact ⟨i,fun y x => (h y x).trans (checkerExact d y x)⟩

end Aperture.KB
