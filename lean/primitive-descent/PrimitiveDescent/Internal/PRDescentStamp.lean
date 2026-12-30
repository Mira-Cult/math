import PrimitiveDescent.Internal.PRDescentTicket
import PrimitiveDescent.Internal.PRDescentSeedDefs

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

def stamp (grade budget p : E) :=
  let d := maximum budget (left (right p))
  pair d (pair grade (writeProg d (left p) p))

theorem stampSpec {grade b x : E} {s : Nat} {p : Pf}
    (t : unary grade s = g) (h : unary b s = Syntax.reserve g p)
    (k : unary x s = prog (Source.code g p)) :
    unary (stamp grade b x) s = Syntax.startSeed g p := by
  have i := writeProgSpec (d:=maximum b (left (right x))) (n:=left x) (p:=x)
    (i:=Syntax.width g p) (j:=(Source.code g p).height)
    (by simp only [Syntax.width,clock_code,h,k])
    (by simp only [clock_code,k]) k
  simp only [stamp,clock_code,i,k,t,h]
  rfl

#print axioms stampSpec

end Aperture.Graded.PrimitiveDescent.Walk