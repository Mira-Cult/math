import LeanToPRA.Quantified

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
namespace LeanToPRA.CompactArithmeticTests
open Aperture.PRA.Object Aperture.PRA.Object.Certificates.Compact

#guard tokenCheckFor (encodePacked leftZeroTable) ⟨[],leftZeroFormula (.var 0)⟩
#guard tokenCheckFor (encodePacked leftSuccTable) ⟨[],leftSuccFormula (.var 0) (.var 1)⟩
#guard tokenCheckFor (encodePacked addAssocTable) ⟨[],addAssocFormula (.var 0) (.var 1) (.var 2)⟩
#guard tokenCheckFor (encodePacked addCommTable) ⟨[],addCommFormula (.var 0) (.var 1)⟩

theorem commute (x y : Nat) : x+y=y+x := Nat.add_comm x y
pra_compile_nat_certificate commute
pra_compile_nat_sentence commute

theorem assoc (x y z : Nat) : (x+y)+z=x+(y+z) := Nat.add_assoc _ _ _
pra_compile_nat_certificate assoc

-- Instantiate the actual portable source proof at nontrivial terms.
theorem nested (x y : Nat) : (x+1)+(y+2)=(y+2)+(x+1) := commute _ _
pra_compile_nat_certificate nested

#print axioms commute_nat_certificate
#print axioms assoc_nat_certificate
#print axioms nested_nat_certificate
end LeanToPRA.CompactArithmeticTests

