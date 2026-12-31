import PRAL2BridgeMathlib436.LiteralCodedTheorem
import PRAL2BridgeMathlib436.LiteralFixedSubstitution

/-! Uniform computed-assignment version of the fixed source theorem
transfer. Exact raw code membership and actual graph values connect
the source proof certificate to each computed assignment. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem literalComputedTheorem {R S m:Nat}(h:ModelClauses T Γ R S)(p:L2Logic.L2.Form)
    (d:L2Logic.ACA0.Derives harmlessTheory p)(a b:PR m)(ts:Fin m→Term):
    D T Γ ((satCode S (fixedL2Code p) a b).compile ts):=by
  apply withGraphValue a ts _ []
  intro u _ ua
  let Δ:=Γ++[graph a ts (.var u)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue b ts _ []
  intro v _ vb
  let Ξ:=Δ++[graph b ts (.var v)]
  have ex2:∀ f∈Δ,f∈Ξ:=fun f hf=>List.mem_append_left _ hf
  have h':=ModelClauses.weaken' h (fun f hf=>ex2 f (ext f hf))
  have q:=literalCodedTheorem h' p d (.var u) (.var v)
  exact (satValue S (fixedL2Code p) a b ts (.num (formCode p)) (.var u) (.var v)
      (constantGraphLiteral _ ts) (weaken ua ex2) vb).mpr q

#print axioms literalComputedTheorem
end L2Logic.CodedOmega.Literal.L2Transfer
