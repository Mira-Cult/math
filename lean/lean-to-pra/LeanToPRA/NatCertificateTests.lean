import LeanToPRA.NatCertificate
import LeanToPRA.OperationRegistrationTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace LeanToPRA.NatCertificateTests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact
open LeanToPRA.OperationRegistrationTests

theorem simple (x : Nat) : x=x :=
  Eq.trans (Eq.refl x).symm (Eq.refl x)

pra_compile_nat_certificate simple

example : simple_nat_accepted = simple_nat_accepted := rfl
example : Derives plain [] simple_nat_pra.formula := simple_nat_certificate.derives

#print axioms simple_nat_certificate
#eval simple_nat_certificate.table.rows.length

pra_compile_nat_certificate twiceUnfold
example : Derives plain [] twiceUnfold_nat_pra.formula := twiceUnfold_nat_certificate.derives
#print axioms twiceUnfold_nat_certificate

end LeanToPRA.NatCertificateTests

namespace LeanToPRA.NatCertificateTests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact

theorem recAddZero (x : Nat) : 0+x=x := by
  induction x with
  | zero=>rfl
  | succ i ih=>exact congrArg Nat.succ ih

pra_compile_nat_certificate recAddZero

example : Derives plain [] recAddZero_nat_pra.formula := recAddZero_nat_certificate.derives
#print axioms recAddZero_nat_certificate
#eval (recAddZero_nat_certificate.table.rows.length, recAddZero_nat_tokens.length)

theorem actualAddZ (x : Nat) : x+0=x := Nat.add_zero x
pra_compile_nat_certificate actualAddZ
#print axioms actualAddZ_nat_certificate
#eval (actualAddZ_nat_certificate.table.rows.length, actualAddZ_nat_tokens.length)
end LeanToPRA.NatCertificateTests

namespace LeanToPRA.NatCertificateTests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact
@[calculus_source] theorem dependency (x : Nat) : x+0=x := Nat.add_zero x
theorem reuseDependent (x : Nat) : (x+1)+0=x+1 := dependency (x+1)
pra_compile_nat_certificate reuseDependent
#print axioms reuseDependent_nat_certificate
#eval (reuseDependent_nat_certificate.table.rows.length,reuseDependent_nat_tokens.length)

end LeanToPRA.NatCertificateTests

namespace LeanToPRA.NatCertificateTests
open Lean Elab Command
theorem semanticOnly (x y : Nat) : x+y=y+x := Nat.add_comm x y
pra_compile_nat semanticOnly
run_cmd do
  let decl := `LeanToPRA.NatCertificateTests.semanticOnly
  let ok ← try
    let _ ← LeanToCalculus.run LeanToPRA.NatCertificate.backend decl
    pure true
  catch _ => pure false
  if ok then throwError "Unsupported compact proof dependency unexpectedly compiled"
  unless (LeanToCalculus.cached (←getEnv) `PRA.NatCertificate decl).isNone do
    throwError "Rejected compact proof acquired a cache entry"
end LeanToPRA.NatCertificateTests

namespace LeanToPRA.NatCertificateTests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact
@[calculus_source] theorem priorZero (x : Nat) : 0+x=x := by
  induction x with
  | zero=>rfl
  | succ i ih=>exact congrArg Nat.succ ih

theorem reuseUnderInduction (x : Nat) : 0+x=x := by
  induction x with
  | zero=>rfl
  | succ i _=>exact priorZero (i+1)

pra_compile_nat_certificate reuseUnderInduction
#print axioms reuseUnderInduction_nat_certificate
#eval (reuseUnderInduction_nat_certificate.table.rows.length,reuseUnderInduction_nat_tokens.length)
end LeanToPRA.NatCertificateTests
