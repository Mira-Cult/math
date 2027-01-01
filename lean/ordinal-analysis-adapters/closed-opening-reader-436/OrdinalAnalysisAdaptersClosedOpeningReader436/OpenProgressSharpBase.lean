import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressTopModel
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeBank
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeAtoms
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 120000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin PRSource
open Aperture.Graded Aperture.Graded.Port Aperture.Graded.Port.Numerical
open Aperture.PRA.Packed
open Ordinal
noncomputable section

abbrev sharpTruth (n d : Nat) : Nat→List Nat→Bool :=
  nativeBaseTruth (topPR n d)

abbrev sharpParity (n d : Nat) : GraphParity (sharpTruth n d) :=
  nativeBaseParity (topPR n d)

theorem sharpTruthExact (n d x y : Nat) : sharpTruth n d 0 [x,y]=true ↔ topRelation n d x y := by
  change combinedTruth _ 0 [x,y]=true ↔ _
  rw [combinedZero]
  change (test (topPR n d) x y==1)=true ↔ _
  rw [beq_iff_eq]; exact topPRExact n d x y

end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
