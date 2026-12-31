import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOBridge
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOAlpha

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.CodedOmega L2Logic.ACA0.Context
variable {T:L2Logic.L2.Form→Prop}

/-- The selected finite-alphabet uniform well-order statement literally
implies the actual canonical Goodstein totality formula in ACA0.
No claim is made here that ACA0 proves this uniform well-order premise. -/
theorem nativeUniformWOImpliesTermination :
    L2Logic.ACA0.Derives T (.imp nativeUniformWO (extraFormula nativeZeroFormula)) := by
  let Γ:List L2Logic.L2.Form:=[nativeUniformWO]
  change D T [] (.imp nativeUniformWO (extraFormula nativeZeroFormula))
  apply introImp
  change D T Γ (extraFormula nativeZeroFormula)
  have ww:D T Γ nativeUniformWO:=hyp (by simp [Γ])
  have w:D T Γ (nativeWOAt (.var 4)):=all0Self (x:=4) ww
  have h:D T Γ (nativeTerminationAt (.var 4)):=mp (lift nativeWOImpliesTerminationAt) w
  have all:D T Γ (.all0 4 (nativeTerminationAt (.var 4))):=by
    apply gen0 h
    intro f hf
    simp [Γ] at hf
    subst f
    unfold nativeUniformWO
    simp only [L2Logic.L2.Form.freeNumVars,List.mem_filter]
    simp
  exact nativeTerminationRename.mp all

#print axioms nativeUniformWOImpliesTermination
end OrdinalProperties.Goodstein.Coded
