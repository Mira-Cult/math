import OriginalSeedRecoder.Transport.NativeEndpoint
import OriginalSeedRecoder.Arithmetic.PRAWords

/-! Legality and exact shape are also arithmetic consequences. The
    certificate occurs only in the proofs, not in the matrices. -/
namespace Aperture.PRA.Finite.Expr.Native
open Bridge Object Graded.PrimitiveDescent DescentReview Data.Passage

def neutral := (package Q.uniform Walk.buildCode .zero .zero).joint
def legalMatrix := neutral.wordShape
def legalGrade (g : Nat) := neutral.staticValid g

variable {raw : PR 1}

theorem legal (h : Plain.Builds raw) : Derives Object.plain [] legalMatrix :=
  Transfer.deriveShape (package Q.uniform Walk.buildCode (Plain.printed raw) Data.updateCode)
    (sufficient (source h) Data.preserved)

theorem legalFixed (h : Plain.Builds raw) (g : Nat) : Derives Object.plain [] (legalGrade g) :=
  Transfer.deriveValid (package Q.uniform Walk.buildCode (Plain.printed raw) Data.updateCode)
    (sufficient (source h) Data.preserved) g

#print axioms legal
#print axioms legalFixed
end Aperture.PRA.Finite.Expr.Native
