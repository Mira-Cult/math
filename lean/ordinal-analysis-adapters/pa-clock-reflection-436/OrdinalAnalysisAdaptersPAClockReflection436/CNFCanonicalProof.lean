import OrdinalAnalysisAdaptersPAClockReflection436.SchemaHenkin
import OrdinalAnalysisAdaptersPAClockReflection436.CNFCanonicalSchema

/-! The canonical macro formulas have actual fixed finite schematic
Hilbert proofs, with no comprehension and no predicate erasure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace BeeperPA.Ordinal.Coding.Model.Canonical
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.PredicateMacro L2Logic.L2
open SchemaProofReplay.L2Logic.ACA0.ArithmeticHenkin

theorem stepProof : Nonempty (PALogic.Schematic.Derives (compile step Fin.elim0)) := by
  apply PALogic.Schematic.diagramComplete
  intro s
  let Dg:=s.diagram
  let : Aperture.PRA.Ops (Number Dg) := numberOps Dg
  let : Aperture.PRA.Model (Number Dg) := numberModel Dg
  have hz := (ZValue Dg).symm
  have hs := fun t=>(succValue Dg t).symm
  apply (macroTruth Dg hz hs step Fin.elim0).mpr
  have vv : (fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact stepModel (fullInduction Dg hz hs)

theorem baseProof : Nonempty (PALogic.Schematic.Derives (compile base Fin.elim0)) := by
  apply PALogic.Schematic.diagramComplete
  intro s
  let Dg:=s.diagram
  let : Aperture.PRA.Ops (Number Dg) := numberOps Dg
  let : Aperture.PRA.Model (Number Dg) := numberModel Dg
  have hz := (ZValue Dg).symm
  have hs := fun t=>(succValue Dg t).symm
  apply (macroTruth Dg hz hs base Fin.elim0).mpr
  have vv : (fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact baseModel _

#print axioms stepProof
#print axioms baseProof
end BeeperPA.Ordinal.Coding.Model.Canonical
