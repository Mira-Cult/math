import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWODefs
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.CodedOmega L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

/-- The source derivation's fresh variable allocation is merely
alpha-conversion of the exact canonical compiled zero-test sentence. -/
theorem nativeTerminationRename :
    D T Γ (.all0 4 (nativeTerminationAt (.var 4))) ↔ D T Γ (extraFormula nativeZeroFormula):=by
  let P:=L2Logic.L2.Form.all0 4 (nativeTerminationAt (.var 4))
  let Q:=extraFormula nativeZeroFormula
  let used:=P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q
  let n:=freshVar used
  have low (x:Nat)(h:x∈used):x<n:=by unfold n freshVar;have :=le_maxVar h;omega
  have hP:NamesBelow P n:=by
    intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hQ:NamesBelow Q n:=by
    intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq:alphaNormalize P n=alphaNormalize Q n:=by
    rw [←alphaEnvIdentity _ _ hP,←alphaEnvIdentity _ _ hQ]
    let e:=updateEnv (updateEnv Term.var 4 (.var n)) 0 (.var (n+1))
    let e':=updateEnv (updateEnv Term.var 0 (.var n)) 1 (.var (n+1))
    change L2Logic.L2.Form.all0 n (.ex0 (n+1)
      (alphaEnv e (graph sourceRunProgram (v2 (.var 4) (.var 0)) .zero) (n+2)))=
      L2Logic.L2.Form.all0 n (.ex0 (n+1)
      (alphaEnv e' (graph sourceRunProgram (v2 (.var 0) (.var 1)) .zero) (n+2)))
    have g:=compileAlpha sourceRunProgram (v2 (.var 4) (.var 0)) (v2 (.var 0) (.var 1)) .zero .zero
      e e' (n+2) (by
        intro i
        refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i
        · change renameTerm e (.var 4)=renameTerm e' (.var 0);rfl
        · change renameTerm e (.var 0)=renameTerm e' (.var 1);rfl) (by rfl)
    exact congrArg (L2Logic.L2.Form.all0 n ∘ L2Logic.L2.Form.ex0 (n+1)) g
  exact ⟨alphaTransport hP hQ eq,alphaTransport hQ hP eq.symm⟩

#print axioms nativeTerminationRename
end OrdinalProperties.Goodstein.Coded
