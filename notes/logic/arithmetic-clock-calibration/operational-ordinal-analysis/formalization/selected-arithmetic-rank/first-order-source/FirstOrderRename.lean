import ArithmeticCalculusL2

/-! Literal named alpha conversion is identity in the actual scoped
first-order source syntax. -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Named
open ArithmeticCalculusL2.Scoped L2Logic.L2
open PALogic.Spec.PA (Term)
variable {n r:Nat}
theorem rename0Parity (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(x y:Nat)
    (_xy:x≠y)(fresh:y∉p.freeNumVars)(safe:SafeSubst0 x (.var y) p):
    formula ρ σ (.all0 y (p.subst0 x (.var y)))=formula ρ σ (.all0 x p):=by
  simp only [formula,formulaSubN _ _ _ _ _ safe]
  apply congrArg F.allN
  apply formulaCong p _ (fun _ _=>rfl)
  intro z hz
  by_cases zx:z=x
  · subst z
    simp [putName,numUp,number]
  · have zy:z≠y:=fun h=>fresh (h ▸ hz)
    simp [putName,numUp,zx,zy]
#print axioms rename0Parity
end ArithmeticCalculusL2.Named
