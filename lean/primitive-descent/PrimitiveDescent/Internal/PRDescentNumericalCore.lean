import PrimitiveDescent.Internal.PRDescentCompiler

/-!
One uniform pair of *literal PR programs*. The first input is the
requested physical tick. The second is a raw stock proof tree (Z₂) or
its pairing with a finite grade (the uniform theorem).
-/

namespace Aperture.Graded.PrimitiveDescent
open Aperture.Bridge Aperture.Batch Z3Source
open Walk
open Aperture.Code (unary pair constant)

def localChain : PR 2 := Encoded.compose Encoded.fixed buildCode
def wideChain : PR 2 := Encoded.compose Encoded.allGrades buildCode

def z2Code : PR 1 := via buildCode (pair (constant 0) arg)
def z2Chain : PR 2 := Encoded.compose Encoded.fixed z2Code

def bottomInput : PR 1 := pair (Aperture.Code.left arg) (toBottom (Aperture.Code.right arg))
def bottomChain : PR 2 := Encoded.compose localChain bottomInput

end Aperture.Graded.PrimitiveDescent
