import OriginalSeedRecoder.Transport.ZeroPreservation
import OriginalSeedRecoder.Transport.SourceEndpoint

/-!
One all-grade conditional endpoint. The matrices use the stable proof
checker and numerical compiler, not the auxiliary witnesses. Only unpadded source certification
remains as an all-model hypothesis. No rule of the quantifier-free theory is added.
-/
namespace Aperture.PRA.Finite.Expr.Native
open Bridge Object Graded.PrimitiveDescent DescentReview Data.Passage

def matrix := conclusion Q.uniform Walk.buildCode
def staticMatrix (g : Nat) := fixedConclusion Q.uniform Walk.buildCode g

variable {raw : PR 1}

theorem source (h : Plain.Builds raw) : Source Q.uniform Walk.buildCode (Plain.printed raw) :=
  Plain.convertBuild h

theorem uniform (h : Plain.Builds raw) :
    Derives Object.plain [] matrix :=
  Data.descentFromSource (source h)

theorem fixed (h : Plain.Builds raw) (g : Nat) :
    Derives Object.plain [] (staticMatrix g) :=
  Data.fixedFromSource (source h) g

#print axioms source
#print axioms uniform
#print axioms fixed
end Aperture.PRA.Finite.Expr.Native
