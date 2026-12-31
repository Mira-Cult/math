import PRAL2BridgeMathlib436.LiteralFixedSubstitution

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem computedScopeFromModel {R S m:Nat}(h:InstanceRules T Γ R S)(p:L2.Form)(a b c d:PR m)(ts:Fin m→Term)
    (law:∀ (M:Type)[Ops M][Model M],∀ (xs:Fin m→M) i,
      lookupM (eval a xs) i=lookupM (eval c xs) i ∧ lookupM (eval b xs) i=lookupM (eval d xs) i):
    D T Γ ((satCode S (fixedL2Code p) a b).compile ts)↔
      D T Γ ((satCode S (fixedL2Code p) c d).compile ts):=by
  apply computedScopeIff h _ _ _ _ _ ts
  apply graphFromModelPredicateImp (constant 1) _ ?_ ts
    (graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _))
  intro M _ _ xs _
  apply (scopeGuardIff _ _ _ _ _ xs).mpr
  simp only [scopedInputs,fixedL2Code,constE]
  exact ⟨fixedFormValid p,fun i _ _=>(law M xs i).1,fun i _ _=>(law M xs i).2⟩

theorem fixedL2CodeValid {m:Nat}(p:L2.Form)(ts:Fin m→Term):
    D T Γ ((formValid (fixedL2Code p)).compile ts):=by
  apply (graphFromModelEquality (formValidProgram (fixedL2Code p)) (constant 1) ?_ ts (.num 1)).mpr
  · exact graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
  · intro M _ _ xs
    rw [constE];apply (formValidModel _ _).mpr
    rw [fixedL2Code,constE];exact fixedFormValid _

theorem fixedL2ImpSat {m:Nat}(S:Nat)(p q:L2.Form)(a b:PR m)(ts:Fin m→Term):
    D T Γ ((satCode S (fixedL2Code (.imp p q)) a b).compile ts)↔
      D T Γ ((satCode S (code2 3 (fixedL2Code p) (fixedL2Code q)) a b).compile ts):=by
  apply satCodeCongr
  intro M _ _ xs
  simp only [fixedL2Code,constE,formCode,litCodeTwo,code2Model]

theorem fixedL2AllSat {m:Nat}(S x:Nat)(p:L2.Form)(a b:PR m)(ts:Fin m→Term):
    D T Γ ((satCode S (fixedL2Code (.all0 x p)) a b).compile ts)↔
      D T Γ ((satCode S (code2 5 (constant x) (fixedL2Code p)) a b).compile ts):=by
  apply satCodeCongr
  intro M _ _ xs
  simp only [fixedL2Code,constE,formCode,litCodeTwo,code2Model]

#print axioms computedScopeFromModel
#print axioms fixedL2CodeValid
#print axioms fixedL2AllSat
end L2Logic.CodedOmega.Literal.L2Transfer
