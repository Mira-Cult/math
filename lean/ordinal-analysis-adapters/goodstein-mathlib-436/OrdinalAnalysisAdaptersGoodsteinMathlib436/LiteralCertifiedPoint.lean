import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralOmegaReflection
import PRAL2BridgeMathlib436.LiteralFiniteWitnessModel

/-! Guarded finite-square evaluation witnesses for the original
numerical source verifier. Raw pair indices require no decoding guard.
Rejection permits the zero witness; acceptance requires the exact
universal evaluator flag. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}
attribute [local instance] Classical.propDecidable

def verifyPair (extra:PALogic.Spec.PA.Form) (d:PR 3) : PR 1 :=
  two (sourceVerifierLiteral extra d) first second

def evaluatePair (d:PR 3) : PR 3 :=
  three d (one first (.proj 0)) (.proj 1) (.proj 2)

def guardedPoint (extra:PALogic.Spec.PA.Form) (d:PR 3) : PR 3 :=
  eqIf (one (verifyPair extra d) (.proj 0)) (constant 1) (evaluatePair d) (constant 1)

theorem guardedPointModel {M : Type} [Ops M] [Model M] (extra:PALogic.Spec.PA.Form) (d:PR 3) (q x k:M) :
    at3 (guardedPoint extra d) q x k =
      if at2 (sourceVerifierLiteral extra d) (F q) (G q)=O then at3 d (F q) x k else O := by
  unfold guardedPoint at3
  rw [eqIfE',oneE,Equations.proj,constE]
  change (if at1 (verifyPair extra d) q=O then at3 (evaluatePair d) q x k else O)=_
  unfold verifyPair evaluatePair at1 at3
  rw [twoE,threeEActual,oneE,Equations.proj,Equations.proj,Equations.proj]
  rfl

def pointAtZero (extra:PALogic.Spec.PA.Form) (d:PR 3) : PR 2 :=
  three (guardedPoint extra d) (.proj 0) (.proj 1) .zero

theorem rejectedPoint (extra:PALogic.Spec.PA.Form) (d:PR 3) (q x:Term) (left:Bool)
    (bad:D T Γ (graph (if left then ltFlag (verifyPair extra d) (constant 1)
      else ltFlag (constant 1) (verifyPair extra d)) (fun _=>q) (.num 1))) :
    D T Γ (graph (guardedPoint extra d) (terms3 q x .zero) (.num 1)) := by
  let ts:=terms2 q x
  let r:=if left then ltFlag (verifyPair extra d) (constant 1) else ltFlag (constant 1) (verifyPair extra d)
  have bad':D T Γ (graph (one r (.proj 0)) ts (.num 1)):=
    (graphCompValues r (fun _=>.proj 0) ts (fun _=>q) (.num 1) (fun _=>eqRefl _)).mpr bad
  have good:D T Γ (graph (pointAtZero extra d) ts (.num 1)):=by
    apply graphFromModelPredicateImp (one r (.proj 0)) (pointAtZero extra d) ?_ ts bad'
    intro M _ _ xs h
    rw [oneE,Equations.proj] at h
    rw [pointAtZero,threeEActual,Equations.proj,Equations.proj,Equations.zero,guardedPointModel]
    have ne : at1 (verifyPair extra d) (xs 0)≠O := by
      by_cases hl:left
      · have h' : at1 (ltFlag (verifyPair extra d) (constant 1)) (xs 0)=O := by
          simpa [r,hl] using h
        have lt:at1 (verifyPair extra d) (xs 0)<ₚO:=by
          unfold at1 at h' ⊢
          have z:=(ltFlagIff _ _ _).mp h'
          rw [constE] at z
          exact z
        exact fun e=>notLT O (e ▸ lt)
      · have h' : at1 (ltFlag (constant 1) (verifyPair extra d)) (xs 0)=O := by
          simpa [r,hl] using h
        have lt:O<ₚat1 (verifyPair extra d) (xs 0):=by
          unfold at1 at h' ⊢
          have z:=(ltFlagIff _ _ _).mp h'
          rw [constE] at z
          exact z
        exact fun e=>notLT O (e ▸ lt)
    have same:at1 (verifyPair extra d) (xs 0)=at2 (sourceVerifierLiteral extra d) (F (xs 0)) (G (xs 0)):=by
      unfold verifyPair at1
      rw [twoE];rfl
    rw [ite_eq_right (same ▸ ne)]
  let gs : Fin 3→PR 2:=Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun _=>.zero))
  let zs:=terms3 q x .zero
  have ds:∀ i,D T Γ (graph (gs i) ts (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Γ (graph (gs i) ts (zs i))) (eqRefl q)
      (fun j=>Fin.cases (eqRefl x) (fun k=>Fin.cases (eqRefl .zero) (fun z=>Fin.elim0 z) k) j) i
  exact (graphCompValues (guardedPoint extra d) gs ts zs (.num 1) ds).mp good

#print axioms guardedPointModel
#print axioms rejectedPoint
end OrdinalProperties.Goodstein.Coded
