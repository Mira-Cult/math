import PRAL2Bridge.PRAProgramsModelTransfer
import PRALogic.ModelAutomation.PackedArithmetic
import L2Logic.PRGraphAddition
import L2Logic.ArithmeticDivisionBound

/-! Transfer exact conditional PR equalities and strict comparisons from
arbitrary PRA models to literal equality and order in the target calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (Tm Fm)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

namespace Source
open Aperture.PRA Aperture.PRA.Object

theorem conditionalEqualityProof {k : Nat} (p f g : PR k)
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin k→M,eval p xs=O→eval f xs=eval g xs) :
    Aperture.PRA.Object.Derives plain [] (.imp (predicateFormula p) (programEquality f g)) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ d
  apply law M
  simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,O] using d
end Source

theorem graphConditionalEquality {k : Nat} (p f g : PR k)
    (law : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval p xs=Aperture.PRA.O→Aperture.PRA.eval f xs=Aperture.PRA.eval g xs)
    (ts : Fin k→Term) (out : Term) (d : D T Γ (graph p ts (.num 1))) :
    D T Γ (graph f ts out) ↔ D T Γ (graph g ts out) := by
  have h : D T [] (.imp (translate (envTerms ts) (predicateFormula p)) (translate (envTerms ts) (programEquality f g))) :=
    praLiteralTransfer (Source.conditionalEqualityProof p f g law) (envTerms ts)
  exact programEqRead f g ts out (mp (weaken h (by simp)) ((predicateRead p ts).mpr d))

theorem graphConditionalEqValues {k : Nat} (p f g : PR k)
    (law : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval p xs=Aperture.PRA.O→Aperture.PRA.eval f xs=Aperture.PRA.eval g xs)
    (ts : Fin k→Term) (x y : Term) (d : D T Γ (graph p ts (.num 1)))
    (dx : D T Γ (graph f ts x)) (dy : D T Γ (graph g ts y)) : D T Γ (.eq x y) :=
  compileFunctional g Γ ts x y ((graphConditionalEquality p f g law ts x d).mp dx) dy

open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed

theorem graphConditionalLtValues {k : Nat} (p f g : PR k)
    (law : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval p xs=Aperture.PRA.O→Aperture.PRA.eval f xs<ₚAperture.PRA.eval g xs)
    (ts : Fin k→Term) (x y : Term) (d : D T Γ (graph p ts (.num 1)))
    (dx : D T Γ (graph f ts x)) (dy : D T Γ (graph g ts y)) : D T Γ (.lt x y) := by
  let gap:=sub g (inc f)
  let sum:=add (inc f) gap
  have modelLaw : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M],∀ xs : Fin k→M,
      Aperture.PRA.eval p xs=Aperture.PRA.O→Aperture.PRA.eval sum xs=Aperture.PRA.eval g xs := by
    intro M _ _ xs h
    have lt:=law M xs h
    simp only [sum,gap,addE,subE,incE]
    exact invSub _ _ lt
  apply withGraphValue gap ts _ []
  intro z _ dz
  let Δ:=Γ++[graph gap ts (.var z)]
  have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
  have ds : D T Δ (graph (inc f) ts (.succ x)) :=
    graphCompIntro .succ (fun _=>f) ts (fun _=>x) (.succ x) (fun _=>weaken dx ext) (eqRefl _)
  have dm : D T Δ (graph sum ts (.add (.succ x) (.var z))) := by
    change D T Δ (graph (two plus gap (inc f)) ts _)
    apply graphCompIntro plus (Fin.cases gap (Fin.cases (inc f) Fin.elim0)) ts
      (Fin.cases (.var z) (Fin.cases (.succ x) Fin.elim0)) _
    · intro i
      refine Fin.cases dz (fun j=>Fin.cases ds (fun l=>Fin.elim0 l) j) i
    · exact weaken (graphPlus (.succ x) (.var z)) (by simp)
  have eq:=graphConditionalEqValues p sum g modelLaw ts (.add (.succ x) (.var z)) y (weaken d ext) dm (weaken dy ext)
  have eq' : D T Δ (.eq (.succ (.add x (.var z))) y) :=
    eqTrans (eqSymm (liftPA (succ_add x (.var z)))) eq
  exact mp (ltRwRight x eq') (lift (ltAddSucc x (.var z)))

#print axioms graphConditionalEqValues
#print axioms graphConditionalLtValues
end L2Logic.ACA0.Context
