import PRAL2Bridge.PRProjectionRoster

/-! An impossible projected arithmetic roster yields the literal
object contradiction, rather than a spurious Boolean endpoint. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.PRA
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem projectedRosterFalse {n:Nat}(fs:List (ProjectedCheck n))
    (law:∀ (M:Type)[Ops M][Model M],∀ xs:Fin n→M,(∀ f∈fs,f.value xs=O)→False)
    (ts:Fin n→Term)(hs:∀ f∈fs,D T Γ (f.formula ts))(goal:L2Logic.L2.Form):
    D T Γ goal:=by
  let g:=projected (n:=n) (.zero : PR 0) Fin.elim0
  have d:=projectedRoster fs g (fun M _ _ xs h=>False.elim (law M xs h)) ts hs
  change D T Γ (.eq .zero (.succ .zero)) at d
  have q:=eqSymm d
  have a:D T Γ (.neg (.eq (.succ .zero) .zero)):=lift (.ax (.pa1 .zero))
  exact mp (mp ((under T Γ).ex_falso _ _) a) q

#print axioms projectedRosterFalse
end L2Logic.ACA0.Context
