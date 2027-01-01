import LeanToPRA.ComputationProof
import OrdinalAnalysisAdaptersPAClockReflection436.ReflectionFormula
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option pra.compactFuel 48

-- Original existing reflection theorem: no restatement of its proof.
pra_certify_nat_computation OrdinalAnalysis.PAReflection.packedTwoExact

open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact
example : Derives plain [] OrdinalAnalysis.PAReflection.packedTwoExact_nat_pra.formula :=
  OrdinalAnalysis.PAReflection.packedTwoExact_nat_certificate.derives
#print axioms OrdinalAnalysis.PAReflection.packedTwoExact_nat_certificate
#eval (OrdinalAnalysis.PAReflection.packedTwoExact_nat_certificate.table.rows.length,
  OrdinalAnalysis.PAReflection.packedTwoExact_nat_tokens.length,
  (text OrdinalAnalysis.PAReflection.packedTwoExact_nat_certificate.table).utf8ByteSize)

namespace LeanToPRA.ReflectionPackingAcceptance
open Aperture.Bridge Aperture.KB OrdinalAnalysis.PAReflection

-- A genuine arithmetic instance of the existing source theorem, compiled
-- by actual proof-body dependency inspection and compact table substitution.
theorem packedShift (x y : Nat) :
    test packedTwo (x+1) (y+2)=pack [x+1,y+2] :=
  packedTwoExact _ _

pra_compile_nat_certificate packedShift
#print axioms packedShift_nat_certificate
#eval (packedShift_nat_certificate.table.rows.length,packedShift_nat_tokens.length,
  (text packedShift_nat_certificate.table).utf8ByteSize)
end LeanToPRA.ReflectionPackingAcceptance
