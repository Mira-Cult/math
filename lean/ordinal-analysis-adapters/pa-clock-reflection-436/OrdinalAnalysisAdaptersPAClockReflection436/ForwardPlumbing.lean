import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierPlumbing

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalAnalysis.PAReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.PRA.LiteralDiagonal (remainingPR)
attribute [local simp] subVar subZero subOne subTwo subThree subSucc
attribute [local irreducible] syntaxPR verifyPR freeOnlyPR sentencePR checkedPR remainingPR packedTwo

def pairTerm (x y : Tm) : Tm := .two (Aperture.Code.pair (.proj 0) (.proj 1)) x y
/-- Fixed four-coordinate numeral coding; it contains only the source
formula code, certificate, syntax-only receipt and numerical argument. -/
def inputTerm (f c s n : Tm) : Tm := pairTerm f (pairTerm c (pairTerm s n))

def syntaxMatrix (f s : Tm) : Fm := .eq (.three syntaxPR f .zero s) (.succ .zero)
def freeMatrix (f : Tm) : Fm := .eq (.one (one freeOnlyPR (one second (.proj 0))) f) (.succ .zero)
def checkedMatrix (f c : Tm) : Fm := .eq (.two checkedPR c (.one sentencePR f)) (.succ .zero)
def stopMatrix (x t : Tm) : Fm := .eq (.two remainingPR x t) .zero
def truthMatrix (f n w r : Tm) : Fm := .eq (.three verifyPR f (.two packedTwo n w) r) (.succ .zero)

def inputVal : Tm := inputTerm (.var 4) (.var 3) (.var 2) (.var 1)
/-- The entire remaining forward reduction after quantifier manipulation:
from actual accepted source and syntax-only guards plus the actual chosen
clock receipt, produce *both* a witness and a finite true receipt in the
original arithmetic signature. This is an explicit matrix proof premise,
not a postulate or inferred from standard-model truth. -/
structure ForwardNumerical (challenge : PR 1) (witness receipt : PR 2) : Prop where
  extract : Object.Derives plain
      [syntaxMatrix (.var 4) (.var 2),freeMatrix (.var 4),checkedMatrix (.var 4) (.var 3),
       stopMatrix (.one challenge inputVal) (.var 0)]
      (truthMatrix (.var 4) (.var 1) (.two witness inputVal (.var 0)) (.two receipt inputVal (.var 0)))

private theorem clockShiftF : clockFormula.shift=clockFormula := by
  simp only [clockFormula,Formula.shift,Formula.sub,Fm.sub,subVar,subZero,subTwo,liftSub,extend]

/-- Actual literal quantified PRA proof, conditional only on the named
finite numerical matrix proof construction. -/
theorem forwardReductionOf (challenge : PR 1) (witness receipt : PR 2)
    (A : ForwardNumerical challenge witness receipt) :
    Quantified.Derives [] (.imp clockFormula literalReflection) := by
  apply Quantified.Derives.impI
  unfold literalReflection reflectionFormula
  apply Quantified.Derives.allI
  apply Quantified.Derives.allI
  apply Quantified.Derives.allI
  apply Quantified.Derives.impI
  apply Quantified.Derives.impI
  apply Quantified.Derives.impI
  apply Quantified.Derives.allI
  simp only [Quantified.shifted,List.map,clockShiftF]
  simp only [Formula.shift,Formula.sub,isOne,literalThree,Fm.sub,
    subVar,subZero,subOne,subTwo,subThree,subSucc]
  let Γ : List QF := [.matrix (checkedMatrix (.var 3) (.var 2)), .matrix (freeMatrix (.var 3)), .matrix (syntaxMatrix (.var 3) (.var 1)), clockFormula]
  change Quantified.Derives Γ (.ex (.ex (.matrix (truthMatrix (.var 5) (.var 2) (.var 1) (.var 0)))) )
  have hc : Quantified.Derives Γ clockFormula := .hyp (by simp [Γ])
  let x := Tm.one challenge (inputTerm (.var 3) (.var 2) (.var 1) (.var 0))
  have ht := Quantified.Derives.allE hc x
  change Quantified.Derives Γ ((Formula.ex (.matrix (stopMatrix (.var 1) (.var 0)))).plug x) at ht
  simp only [Formula.plug,Formula.sub,stopMatrix,Fm.sub,subVar,subZero,subOne,subTwo,
    liftSub,extend,x,inputTerm,pairTerm] at ht
  let Δ : List QF := [.matrix (stopMatrix (.one challenge inputVal) (.var 0)),
    .matrix (checkedMatrix (.var 4) (.var 3)), .matrix (freeMatrix (.var 4)), .matrix (syntaxMatrix (.var 4) (.var 2)),clockFormula]
  apply Quantified.Derives.exE ht
  have ctx : Formula.matrix (stopMatrix (.one challenge inputVal) (.var 0)) :: Quantified.shifted Γ = Δ := by
    unfold Δ Γ inputVal inputTerm pairTerm stopMatrix checkedMatrix freeMatrix syntaxMatrix
    simp only [Quantified.shifted,List.map,clockShiftF]
    simp only [Formula.shift,Formula.sub,Fm.sub,subVar,subZero,subOne,subTwo,subThree,subSucc]
  change Quantified.Derives (Formula.matrix (stopMatrix (.one challenge inputVal) (.var 0)) :: Quantified.shifted Γ) _
  rw [ctx]
  simp only [Formula.shift,Formula.sub,truthMatrix,Fm.sub,subVar,subZero,subTwo,subThree,subSucc,liftSub,extend]
  change Quantified.Derives Δ (.ex (.ex (.matrix (truthMatrix (.var 6) (.var 3) (.var 1) (.var 0)))) )
  apply Quantified.Derives.exI (.two witness inputVal (.var 0))
  simp only [Formula.plug,Formula.sub,truthMatrix,Fm.sub,subVar,subZero,subTwo,subThree,subSucc,liftSub,extend]
  apply Quantified.Derives.exI (.two receipt inputVal (.var 0))
  simp only [Formula.plug,Formula.sub,Fm.sub,subVar,subZero,subTwo,subThree,subSucc,extend,inputVal,inputTerm,pairTerm]
  apply Quantified.Derives.matrixRule A.extract
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> exact .hyp (by simp [Δ])

#print axioms forwardReductionOf
end OrdinalAnalysis.PAReflection
