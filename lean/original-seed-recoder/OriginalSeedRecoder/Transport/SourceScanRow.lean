import OriginalSeedRecoder.Transport.SourceScanDef
import OriginalSeedRecoder.Transport.PrinterRowSchema

namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

macro "source_scan_row " d:term:max p:term:max q:term:max : tactic =>
  `(tactic| rw [rowN,visitRow scanner _ $d $p $q _ (by decide)] <;>
    simp (config := {decide := true}) only [rowInputs,ite_eq_left,ite_eq_right,at1,scanner,scanAt,stat,ls,rs,
      Walk.singleton,taskN,nodeN,moveHead,pra_eval] <;> rfl)

end Aperture.PRA.Finite.Expr.Plain
