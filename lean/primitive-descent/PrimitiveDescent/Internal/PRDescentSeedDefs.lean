import PrimitiveDescent.Internal.PRDescentCost
import PrimitiveDescent.Internal.PRDescentFold

namespace Aperture.Graded.PrimitiveDescent.Syntax
open Types Source Z3Source Aperture.Bridge
variable {g : Nat} {p : Pf}

def width (g : Nat) (p : Pf) := max (reserve g p) (code g p).width

theorem positive (g : Nat) (p : Pf) : 0 < width g p := by
  unfold width reserve
  omega

def startSeed (g : Nat) (p : Pf) := Source.seed g p (reserve g p)

end Aperture.Graded.PrimitiveDescent.Syntax
