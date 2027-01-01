import LeanToPRA.NatCertificate
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact

-- Compile the actual existing theorem, not a copied or restated proof.
pra_compile_nat_certificate Aperture.Code.runPlus

example : Aperture.Code.runPlus_nat_pra.formula =
    .eq (.two Aperture.Code.plus (.var 0) (.var 1))
        (.two Aperture.Code.plus (.var 0) (.var 1)) := rfl

example : Derives plain [] Aperture.Code.runPlus_nat_pra.formula :=
  Aperture.Code.runPlus_nat_certificate.derives

#print axioms Aperture.Code.runPlus_nat_model
#print axioms Aperture.Code.runPlus_nat_certificate
#eval (Aperture.Code.runPlus_nat_certificate.table.rows.length,
  Aperture.Code.runPlus_nat_tokens.length,
  (text Aperture.Code.runPlus_nat_certificate.table).utf8ByteSize)
