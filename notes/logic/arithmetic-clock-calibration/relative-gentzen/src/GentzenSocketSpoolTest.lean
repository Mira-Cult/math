import GentzenSocketStrataTest
import GentzenSocketPostfix

/-! Closed and open two-use order-three examples. Local width is unbounded in the theorem; the regression computes the precise length of the printed proof. -/
namespace Gentzen.Reducer.Mix.Output
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

variable {c : Ctx} {L R I J K : List Fm} {a b : Fm} {w : World} {n : Nat}

open Gentzen.Reducer.Mix.Twice

theorem closedBuild : exec (emit (staged closedOK).out.code) [] = some [(staged closedOK).out.code] :=
  literal _ _


#guard (lines core,lines (staged localOK).out.code,lines full,lines (staged closedOK).out.code) == (20,92,28,137)
#guard ((emit (staged localOK).out.code).length,(emit (staged closedOK).out.code).length) == (92,137)
#guard (staged closedOK).receipt.charge + lines (staged closedOK).out.code == 5819
#guard exec (emit (staged closedOK).out.code) [] == some [(staged closedOK).out.code]
#guard exec [.cut .bot] [] == none

end Gentzen.Reducer.Mix.Output

#print axioms Gentzen.Reducer.Mix.Output.closedBuild
