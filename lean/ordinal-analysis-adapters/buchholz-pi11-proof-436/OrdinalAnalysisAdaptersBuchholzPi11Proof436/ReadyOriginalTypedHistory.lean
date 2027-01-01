import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCompleteRelativeOfBranch
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeBranchTotalR
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank}
/-- Supply the actual finite proof-producing branch family. -/
def completeRelativeReady (history : PR 2) (op : PR 3) : RelativeCompleteReady B history op :=
  completeRelativeOfBranch history op (relativeBranchTotalR history op)
end ParameterFreeReaders.Buchholz.ID.ND
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Numeric
/-- The literal Pi11 arithmetic derivation of the original chronological order, with no external source-axiom discharge assumption. -/
theorem originalTypedHistoryWO (p : PR 3) {t : ParameterFreeReaders.Term} {A : Ty} (h : Typed [] t A) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) :=
  originalTypedHistoryWOOfRelative p h (_root_.ParameterFreeReaders.Buchholz.ID.ND.completeRelativeReady (augmentedHistoryPR p t) p)
theorem originalLevelTypedHistoryWO (p : PR 3) {m : Nat} {t : ParameterFreeReaders.Term} {A : Ty}
    (h : LevelTyped m [] t A) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) :=
  originalTypedHistoryWO p h.typed
#print axioms originalTypedHistoryWO
#print axioms originalLevelTypedHistoryWO
end ParameterFreeReaders.Buchholz.ID.Candidates
