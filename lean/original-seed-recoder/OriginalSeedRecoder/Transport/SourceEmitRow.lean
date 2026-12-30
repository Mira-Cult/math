import OriginalSeedRecoder.Transport.SourceEmit
import OriginalSeedRecoder.Transport.PrinterRowSchema

namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

macro "source_emit_row " d:term:max p:term:max q:term:max : tactic =>
  `(tactic| rw [emitN,visitRow emitter _ $d $p $q _ (by decide)] <;>
    simp (config := {decide := true}) only [rowInputs,ite_eq_left,ite_eq_right,at1,
      emitter,route,route2,attach,taskN,nodeN,grade,nums,ants,succs,level,
      plus2,plus3,portsN,rs,Exec.getAtE,pra_eval] <;> rfl)

end Aperture.PRA.Finite.Expr.Plain
