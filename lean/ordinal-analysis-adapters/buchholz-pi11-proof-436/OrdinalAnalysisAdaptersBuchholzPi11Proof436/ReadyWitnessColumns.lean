import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessEquiv
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessPair
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option warning.simp.otherHead false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank}
attribute [local simp] Formula.rename inst2_rename familyInRename sliceInRename sliceBodyAt PRSource.graphRename PRSource.graphBody
theorem sliceFamilyEqReady (Q : Formula) (tag x : NTerm) (ρ : Nat→NTerm) :
    inst (Q.subst (fun | 0=>.var 0 | 1=>tag.rename Nat.succ | i+2=>.var (i+1))) x ρ =
      inst2 Q x (tag.subst ρ) ρ := by
  unfold inst inst2
  rw [Formula.subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    cases i with
    | zero=>rw [NTerm.rename_subst]; rfl
    | succ i=>rfl
attribute [local simp] sliceFamilyEqReady instSliceFamily
theorem sliceFamilyEquiv_ready (history : PR 2) (p : PR 3) (Q : Formula) (tag : NTerm) :
    (sliceFamilyEquiv (B:=B) history p Q tag).ready history p := by
  constructor <;> intro x ρ <;> unfold sliceFamilyEquiv <;>
    repeat' first
    | strip_ready_cast
    | apply sliceElim_ready
    | apply sliceIntro_ready
    | simp [instSliceFamily,sliceFamilyEqReady]
  all_goals first | exact (sliceFamilyEqReady Q tag x ρ).symm | exact congrArg Formula.neg (sliceFamilyEqReady Q tag x ρ).symm
  all_goals first | exact (sliceFamilyEqReady Q tag x ρ).symm | exact congrArg Formula.neg (sliceFamilyEqReady Q tag x ρ).symm
#print axioms sliceFamilyEquiv_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
