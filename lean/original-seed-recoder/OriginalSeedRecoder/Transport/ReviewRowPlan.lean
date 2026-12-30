import OriginalSeedRecoder.Transport.ReviewValues
import OriginalSeedRecoder.Transport.PrinterRowSchema

namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

open Lean.Parser.Tactic in
macro "review_row " c:term:max d:term:max p:term:max q:term:max extra:simpArgs : tactic => do
  let `(simpArgs| [$extras,*]) := extra | Lean.Macro.throwUnsupported
  `(tactic| rw [infer,visitRow Q.machine _ $d $p $q $c (by decide)] <;>
    simp (config := {decide := true}) only [rowInputs,ite_eq_left,ite_eq_right,
      at1,Q.machine,Q.before,Q.finish,pra_eval,taskN,nodeN,guarded,matched,outputOK,$extras,*] <;> rfl)

end Aperture.PRA.Finite.Checker
