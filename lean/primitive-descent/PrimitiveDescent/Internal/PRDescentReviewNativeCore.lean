import PrimitiveDescent.Internal.PRDescentReviewChecker
import PrimitiveDescent.Internal.PRDescentReviewRawCore

namespace DescentReview.Native
open Aperture.Bridge Aperture.Batch Aperture.Graded Aperture.Graded.PrimitiveDescent
open Aperture.Code (unary)
open Aperture.Levels.Widths (bare)
open Walk (proof input)
open Z3Source

def minLocal := Encoded.compose localChain Scan.inputAtMin
def minWide := Encoded.compose wideChain Scan.inputAtMin

/-- The same three conventions with the arithmetic target ⊢ 0 = 1. -/
def falseSeq : Seq := ⟨[],[zo]⟩
end DescentReview.Native
