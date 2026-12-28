import GradedClocks.Internal.ApertureKB
import GradedClocks.Internal.ApertureBridge

namespace Aperture.KB
open Tree Descent Bridge Batch
-- Internal target specialized to the explicit KB relation. The concrete
-- compiler and the separate proof obligation are in ApertureCalibration.
def ProvesKB (rep : Representation) :=
  ∀ d, ∃ i : Input rep, ∀ y x, test i.code y x =
    (if (order (Q true d)).lt y x then 1 else 0)

theorem internal {rep} (kb : ProvesKB rep) : Internal rep := by
  intro d
  obtain ⟨i,hi⟩ := kb d
  exact ⟨⟨i,order (Q true d),hi⟩,label,labels _⟩

#print axioms internal
end Aperture.KB
