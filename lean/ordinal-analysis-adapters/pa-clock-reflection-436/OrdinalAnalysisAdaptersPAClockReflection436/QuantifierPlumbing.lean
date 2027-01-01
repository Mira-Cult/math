import OrdinalAnalysisAdaptersPAClockReflection436.ReflectionFormula

/-! Reusable literal logical plumbing for the reflection reductions. The
remaining theorem is numerical: find the accepted source certificates
and true receipts uniformly in the original PRA model. These lemmas do
not assert that the numerical premises have been supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalAnalysis.PAReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.PRA.LiteralDiagonal (remainingPR)
attribute [local irreducible] syntaxPR verifyPR freeOnlyPR sentencePR checkedPR remainingPR packedTwo

@[local simp] theorem subVar (s : Nat→Tm) (i : Nat) : (Tm.var i).sub s=s i := rfl
@[local simp] theorem subZero (s : Nat→Tm) : Tm.zero.sub s=Tm.zero := by
  unfold Tm.zero Tm.sub
  congr 1; funext i;exact Fin.elim0 i
@[local simp] theorem subOne (s : Nat→Tm) (p : PR 1) (t : Tm) :
    (Tm.one p t).sub s = Tm.one p (t.sub s) := by
  unfold Tm.one;rw [Tm.sub];congr 1;funext i
  exact Fin.cases rfl (fun j=>j.elim0) i
@[local simp] theorem subTwo (s : Nat→Tm) (p : PR 2) (t u : Tm) :
    (Tm.two p t u).sub s = Tm.two p (t.sub s) (u.sub s) := by
  unfold Tm.two;rw [Tm.sub];congr 1;funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>k.elim0) j) i
@[local simp] theorem subThree (s : Nat→Tm) (p : PR 3) (t u v : Tm) :
    (Tm.three p t u v).sub s = Tm.three p (t.sub s) (u.sub s) (v.sub s) := by
  unfold Tm.three;rw [Tm.sub];congr 1;funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>l.elim0) k) j) i
@[local simp] theorem subSucc (s : Nat→Tm) (t : Tm) : (Tm.succ t).sub s = Tm.succ (t.sub s) := subOne ..

private theorem reflectionShift : literalReflection.shift=literalReflection := by
  simp only [literalReflection,reflectionFormula,Formula.shift,Formula.sub,isOne,literalThree,
    Fm.sub,subVar,subZero,subOne,subTwo,subThree,subSucc,liftSub,extend]

private theorem clockShift : clockFormula.shift=clockFormula := by
  simp only [clockFormula,Formula.shift,Formula.sub,Fm.sub,subVar,subZero,subTwo,liftSub,extend]

/-- Actual numerical premises sufficient for the reverse proof: the three
closed matrix guards certify a source family indexed by x; the final
matrix maps arbitrary truth receipts to an actual stopping time. The
input family is not permitted to depend on the truth receipt. -/
structure ReverseNumerical (f c s : PR 1) (time : PR 3) : Prop where
  formhood : Object.Derives plain [] (.eq (.three syntaxPR (.one f (.var 0)) .zero (.one s (.var 0))) (.succ .zero))
  free : Object.Derives plain [] (.eq (.one (one freeOnlyPR (one second (.proj 0))) (.one f (.var 0))) (.succ .zero))
  accepted : Object.Derives plain [] (.eq (.two checkedPR (.one c (.var 0)) (.one sentencePR (.one f (.var 0)))) (.succ .zero))
  stop : Object.Derives plain
    [.eq (.three verifyPR (.one f (.var 2)) (.two packedTwo .zero (.var 1)) (.var 0)) (.succ .zero)]
    (.eq (.two remainingPR (.var 2) (.three time (.var 2) (.var 1) (.var 0))) .zero)

/-- This is an actual proof constructor in the quantified PRA shell,
not a semantic implication using the standard-model correctness theorem. -/
theorem reverseReductionOf (f c s : PR 1) (time : PR 3) (A : ReverseNumerical f c s time) :
    Quantified.Derives [] (.imp literalReflection clockFormula) := by
  apply Quantified.Derives.impI
  apply Quantified.Derives.allI
  change Quantified.Derives [literalReflection.shift]
    (.ex (.matrix (.eq (.two remainingPR (.var 1) (.var 0)) .zero)))
  rw [reflectionShift]
  let Γ := [literalReflection]
  have h : Quantified.Derives Γ literalReflection := .hyp (by simp [Γ])
  let F := Tm.one f (.var 0)
  let C := Tm.one c (.var 0)
  let S := Tm.one s (.var 0)
  unfold literalReflection reflectionFormula at h
  have h1 := Quantified.Derives.allE h F
  have h2 := Quantified.Derives.allE h1 C
  have h3 := Quantified.Derives.allE h2 S
  simp only [F,C,S,Formula.plug,Formula.sub,isOne,literalThree,Fm.sub,
    subVar,subZero,subOne,subTwo,subThree,subSucc,liftSub,extend] at h3
  have hc := Quantified.Derives.impE (Quantified.Derives.impE (Quantified.Derives.impE h3 (.matrix A.formhood)) (.matrix A.free)) (.matrix A.accepted)
  have hd := Quantified.Derives.allE hc .zero
  simp only [Formula.plug,Formula.sub,Fm.sub,
    subVar,subZero,subOne,subTwo,subThree,subSucc,liftSub,extend] at hd
  apply Quantified.Derives.exE hd
  let M := Formula.matrix (.eq (.three verifyPR (.one f (.var 2)) (.two packedTwo .zero (.var 1)) (.var 0)) (.succ .zero))
  have he : Quantified.Derives (M.ex :: Quantified.shifted Γ) M.ex := .hyp List.mem_cons_self
  apply Quantified.Derives.exE he
  simp only [Formula.shift,Formula.sub,Fm.sub,subVar,subZero,subTwo,liftSub,extend]
  change Quantified.Derives _ (.ex (.matrix (.eq (.two remainingPR (.var 3) (.var 0)) .zero)))
  apply Quantified.Derives.exI (.three time (.var 2) (.var 1) (.var 0))
  simp only [Formula.plug,Formula.sub,Fm.sub,subVar,subZero,subTwo,extend]
  exact .matrixCut A.stop (.hyp List.mem_cons_self)

#print axioms reverseReductionOf
end OrdinalAnalysis.PAReflection
