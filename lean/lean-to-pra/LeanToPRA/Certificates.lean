import LeanToPRA.Backend
import PRALogic.CertificateBuilder

/-! Keep literal derivability separate from executable certificates.
For actual certificate data use the already verified constructive rule
assembler; existence from a semantic model theorem is not a program. -/
set_option autoImplicit false
namespace LeanToPRA
open Aperture.PRA.Object Aperture.PRA.Object.Certificates

theorem Compiled.certificateExists (c : Compiled) : ∃ p,Accepted p ⟨[],c.formula⟩ :=
  complete c.derivation

/-- Small deterministic constructor tactic. It assembles an actual Type
valued certificate, not a proof of existence. It leaves unsupported
arithmetic obligations to the caller. -/
macro "pra_certificate" : tactic =>
  `(tactic| repeat' first
      | exact Checked.refl _ _
      | exact Checked.identity _ _
      | (apply Checked.hyp; simp)
      | apply Checked.impI)

end LeanToPRA

namespace LeanToPRA
open Aperture.PRA Aperture.PRA.Object

/-- Quantifier introduction in the real quantified shell, with the newest
free slot bound first. Repeated closure gives a universal sentence
once sufficiently many free slots are covered. -/
def universalClosure : Nat → Quantified.Formula → Quantified.Formula
  | 0,p=>p
  | n+1,p=>.all (universalClosure n p)

theorem Compiled.universal (c : Compiled) (n : Nat) :
    Quantified.Derives [] (universalClosure n (.matrix c.formula)) := by
  induction n with
  | zero=>exact .matrix c.derivation
  | succ n ih=>exact .allI ih

end LeanToPRA
