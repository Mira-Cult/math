import OrdinalAnalysis.OrdinaryBH
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH.Syntax
universe u
variable {F : OrderFunctor.{u}} {S : Capability.Operator.FiniteSupport F}
variable {A B : RelationalOrder.{u}}

def leastClosedOrder (C : Collapse S B) : RelationalOrder.{u} :=
  B.suborder (fun x=>∀ P : B.Carrier→Prop,Closed C P→P x)

/-- The exact order isomorphism between an exhaustive formal BH syntax
and the least closed suborder of any of its actual collapse models. -/
noncomputable def leastClosedIso (T : Syntax S A) (C : Collapse S B)
    (surj : Function.Surjective T.label) :
    Capability.Notation.OrderIsomorphism (totalOrder A) (totalOrder (leastClosedOrder C)) where
  forward := {
    embed:=fun a=>⟨⟨(T.embed C).embed a.val,
      (T.imageExact C surj _).mp ⟨a.val,rfl⟩⟩,trivial⟩
    injective:=by
      intro a b h
      apply Subtype.ext
      apply (T.embed C).injective
      exact congrArg (fun z=>z.val.val) h
    exact:=fun a b=>(T.embed C).exact a.val b.val }
  inverse:=fun x=>⟨Classical.choose ((T.imageExact C surj _).mpr x.val.property),trivial⟩
  leftInverse:=by
    intro a
    apply Subtype.ext
    apply (T.embed C).injective
    exact Classical.choose_spec ((T.imageExact C surj ((T.embed C).embed a.val)).mpr
      ((T.imageExact C surj _).mp ⟨a.val,rfl⟩))
  rightInverse:=by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact Classical.choose_spec ((T.imageExact C surj x.val.val).mpr x.val.property)

#print axioms leastClosedIso
end OrdinalAnalysis.OrdinaryBH.Syntax
