import OrdinalAnalysis.OperatorClosure
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Countable

/-!
# Testing preservation of well-orders on countable inputs

Search terms · dilator | order functor | countable union of finite supports |
pullback of a descending chain | restriction to a suborder
-/
set_option autoImplicit false

namespace OrdinalAnalysis.Capability.Operator

/-- A countable suborder suffices, even when the input has no countable
initial segment containing all the supports. -/
theorem FiniteSupport.preservationOfCountable {F : OrderFunctor.{0}} (S : FiniteSupport F)
    (hF : ∀ A, Countable A.Carrier → WellFounded A.lt → WellFounded (F.obj A).lt) :
    WellOrderPreservation F where
  wf A hA := by
    classical
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨chain, hchain⟩
    let used (x : A.Carrier) := ∃ n : Nat, x ∈ S.support A (chain n)
    let B := A.suborder used
    let e := A.subembed used
    have small : Countable B.Carrier := by
      let (n : Nat) : Countable {x : A.Carrier // x ∈ S.support A (chain n)} :=
        (S.support A (chain n)).finite_toSet.countable.to_subtype
      let Ix := Σ n : Nat, {x : A.Carrier // x ∈ S.support A (chain n)}
      apply Function.Surjective.countable
        (f := fun i : Ix => (⟨i.2.val, i.1, i.2.property⟩ : B.Carrier))
      rintro ⟨x, n, h⟩
      exact ⟨⟨n, x, h⟩, rfl⟩
    have pre (n : Nat) : ∃ t, (F.map e).embed t = chain n :=
      (S.range e _).mpr fun x hx => ⟨⟨x, n, hx⟩, rfl⟩
    choose back hb using pre
    have step (n : Nat) : (F.obj B).lt (back (n+1)) (back n) := by
      apply ((F.map e).exact _ _).mp
      rw [hb, hb]
      exact hchain n
    have wf : WellFounded B.lt := InvImage.wf Subtype.val hA
    exact (wellFounded_iff_isEmpty_descending_chain.mp (hF B small wf)).false ⟨back, step⟩

end OrdinalAnalysis.Capability.Operator
