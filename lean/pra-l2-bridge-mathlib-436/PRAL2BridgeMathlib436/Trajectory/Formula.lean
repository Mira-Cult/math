import PRAL2BridgeMathlib436.Trajectory.Steps
import L2Logic.RelationExistential
import L2Logic.ArithmeticTrichotomy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.ModelArithmetic
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def initial : Relation 3 :=
  .check (composeInputs (graphValueCheck lookupLiteral) (v3 (.proj 2) (.proj 0) .zero))

def stepHistory (r:Relation 2) : Relation 3 :=
  (steps r).project (v2 0 1)

def lastInvariant (inv:Relation 1) : Relation 3 :=
  inv.mapPRInputs (fun _=>projectPR lookupLiteral (v2 0 1))

def body (r:Relation 2)(inv:Relation 1) : Relation 3 :=
  .and initial (.and (stepHistory r) (lastInvariant inv))

def existsHistory (r:Relation 2)(inv:Relation 1) : Relation 2 := .ex (body r inv)

def nextBody (r:Relation 2)(inv:Relation 1) : Relation 2 :=
  .and (inv.project (fun _=>0)) (r.project (v2 1 0))

def totalStep (r:Relation 2)(inv:Relation 1) : Relation 0 :=
  .all (.imp inv (.ex (nextBody r inv)))

end L2Logic.Arithmetized.Trajectory
