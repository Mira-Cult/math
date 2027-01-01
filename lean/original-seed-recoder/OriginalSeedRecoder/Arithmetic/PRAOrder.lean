import ArithmeticCoding.Primitive
import PRALogic.Model
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureKB
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureHistory
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import ArithmeticCoding.Numeric
import PRALogic.ModelArithmetic
import PRALogic.ModelAutomation.PackedArithmetic

/-! Historical import interface. The generic arithmetic
implementation is shared with all PRA models in PRALogic. -/
namespace Aperture.PRA
export Packed (
  LEq LTh subZero subSS subSelf subAdd cancelRight
  cancelLeft addBack invSub leZ leR leParts leParts'
  leStep leSucc lePred leTrans noSuccZ notLT ltNe
  leAddRight leAddLeft ltOrEq ltDiff eqIfSame eqIfDiff
)
infix:50 " ≤ₚ " => LEq
infix:50 " <ₚ " => LTh
end Aperture.PRA
