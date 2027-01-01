import LeanToPRA.Quantified
import LeanToPRA.RunPlusAcceptance

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace LeanToPRA.QuantifiedTests
open Aperture.PRA Aperture.PRA.Object

-- The existing original library theorem has a portable compact proof.
pra_compile_nat_sentence Aperture.Code.runPlus
pra_compile_nat_sentence Aperture.Code.runPlus

example : Quantified.Derives []
    (universalClosure 2 (.matrix Aperture.Code.runPlus_nat_pra.formula)) :=
  Aperture.Code.runPlus_nat_sentence.derives

theorem reflexive (n : Nat) : n=n := rfl
pra_compile_nat_certificate reflexive

def existsBody : Quantified.Formula := .matrix (.eq (.var 0) (.var 1))

-- Actual witness term, not a proof of existential truth in the host.
def existsProof : Quantified.Certificates.Checked ⟨[],.all (.ex existsBody)⟩ :=
  Quantified.Certificates.Checked.allI
    (Quantified.Certificates.Checked.exI (.var 0) (matrixFromPacked reflexive_nat_certificate))

example : Quantified.Derives [] (.all (.ex existsBody)) := existsProof.derives
example : Quantified.Certificates.check existsProof.proof ⟨[],.all (.ex existsBody)⟩ = true :=
  existsProof.accepted

example : Aperture.PRA.Object.Certificates.Compact.tokenCheckFor reflexive_nat_tokens ⟨[],.bot⟩ = false := by decide

#print axioms existsProof
#print axioms Aperture.Code.runPlus_nat_sentence
end LeanToPRA.QuantifiedTests
