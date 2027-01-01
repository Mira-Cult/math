import PASigmaReceiptModel436.ReceiptModelIntro
import PAAnalysis.SigmaReceipt.SigmaSyntaxTop
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

theorem verifyDynamicExact (f e r:M) : at3 verifyPR f e r=O ↔ at1 formValidPR f=O ∧ ⟦mode I,r⟧=O ∧ ⟦form I,r⟧=Aperture.PRA.Packed.G f ∧ ⟦env I,r⟧=e ∧ acceptedM r := by
  classical
  unfold verifyPR at3
  simp only [eqIfE',oneE,constE,Equations.proj,Equations.zero]
  change (if at1 formValidPR f=O then if ⟦mode I,r⟧=O then if ⟦form I,r⟧=Aperture.PRA.Packed.G f then if ⟦env I,r⟧=e then at1 checkPR r else Z else Z else Z else Z)=O ↔ _
  simp only [mode,form,env,runFM,runTM,runIM]
  by_cases a:at1 formValidPR f=O <;> by_cases b:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G r)=O <;>
    by_cases c:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r))=Aperture.PRA.Packed.G f <;>
    by_cases d:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r)))=e <;>
    simp [a,b,c,d,acceptedM,show (Z:M)≠O from Ne.symm (Equations.nz Z)]

theorem syntaxDynamicExact (f e r:M) : at3 syntaxPR f e r=O ↔ at1 formValidPR f=O ∧ ⟦mode I,r⟧=Z ∧ ⟦form I,r⟧=Aperture.PRA.Packed.G f ∧ ⟦env I,r⟧=e ∧ acceptedM r := by
  classical
  unfold syntaxPR at3
  simp only [eqIfE',oneE,constE,Equations.proj,Equations.zero]
  change (if at1 formValidPR f=O then if ⟦mode I,r⟧=Z then if ⟦form I,r⟧=Aperture.PRA.Packed.G f then if ⟦env I,r⟧=e then at1 checkPR r else Z else Z else Z else Z)=O ↔ _
  simp only [mode,form,env,runFM,runTM,runIM]
  by_cases a:at1 formValidPR f=O <;> by_cases b:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G r)=Z <;>
    by_cases c:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r))=Aperture.PRA.Packed.G f <;>
    by_cases d:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r)))=e <;>
    simp [a,b,c,d,acceptedM,show (Z:M)≠O from Ne.symm (Equations.nz Z)]
#print axioms verifyDynamicExact
#print axioms syntaxDynamicExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
