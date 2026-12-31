import GradedClockACAProof.ArrowFloorLiteral
import ArithmeticHenkin.CanonicalPRAInduction
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.ACA0.Context
open Aperture.Graded.ArrowFloor.Model
variable {T:Form→Prop}

theorem literalLeast (d X:Nat) :
    D T [] ((leastF d X).compile Fin.elim0) :=
  literalLeastOfModel (fun Dg=>numberModel Dg) (fun Dg=>(ZValue Dg).symm)
    (fun Dg t=>(succValue Dg t).symm) d X

theorem literalLeastAll (d X:Nat) :
    L2Logic.ACA0.Derives T (.all1 X ((leastF d X).compile Fin.elim0)) :=
  gen1 (literalLeast (T:=T) d X) (by simp)

#print axioms literalLeast
#print axioms literalLeastAll
end L2Logic.ACA0.ArithmeticHenkin
