import LeanToPRA
import LeanToPRA.NatProofTests
import LeanToPRA.FeatureTests
import LeanToPRA.OperationRegistrationTests
import LeanToPRA.NatCertificateTests
import LeanToPRA.RunPlusAcceptance
import LeanToPRA.PRDefinitionTests
import LeanToPRA.ProducerSharingTests
import LeanToPRA.MultiplicationTests
import LeanToPRA.ConditionalTests
import LeanToPRA.BrecTests
import LeanToPRA.QFCompactTests
import LeanToPRA.CompositeRepresentationTests
import PRALogic.QuantifiedCertificateTests
import LeanToPRA.QuantifiedTests
import LeanToPRA.CompactArithmeticTests

set_option autoImplicit false
namespace LeanToPRA.Tests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates

def identityData : Checked ⟨[],pra_matrix[x]{x = x -> x = x}⟩ := by
  pra_certificate

theorem codeAccepted : rawCheck identityData.request=true := identityData.raw_check_true
#print axioms codeAccepted
end LeanToPRA.Tests

namespace LeanToPRA.Tests
open Lean Elab Command
open Aperture.PRA Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed

run_cmd do
  let env ← getEnv
  let p := LeanToCalculus.plan env `LeanToPRA.Examples.secondModel
  unless p.order == #[`LeanToPRA.Examples.firstModel,`LeanToPRA.Examples.secondModel] do
    throwError "Unexpected selected dependency plan: {p.order}"
  for n in p.order do
    unless (LeanToCalculus.cached env `PRA n).isSome do
      throwError "Missing checked cache entry for {n}"

example (g : FiniteGraph.Graph) :
    fromPRA (Key:=FiniteGraph.PackedAdjacencyKey)
      (toPRA (Key:=FiniteGraph.PackedAdjacencyKey) g)=some g :=
  FiniteGraph.readCode g

example (g : FiniteGraph.Graph) : unary FiniteGraph.graphRepresentation.guardPR
    (toPRA (Key:=FiniteGraph.PackedAdjacencyKey) g)=1 :=
  (FiniteGraph.graphValidExact _).mpr (FiniteGraph.validCode g)

end LeanToPRA.Tests

namespace LeanToPRA.Tests
-- Importing the optional DSL must not reserve the ordinary Bool identifier.
def ordinaryFalse : Bool := false
example : ordinaryFalse=false := rfl
example : (pra_matrix[x]{¬ (x = x) ∨ ⊥}) =
    Aperture.PRA.Object.Fm.disj (.neg (.eq (.var 0) (.var 0))) .bot := rfl
end LeanToPRA.Tests

namespace LeanToPRA.Tests
def ordinaryTrue : Bool := true
def not (x : Bool) : Bool := Bool.not x
example : not ordinaryFalse=ordinaryTrue := rfl
end LeanToPRA.Tests
