import GradedClockArithmetic.ModelCones

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.Graded.ArrowFloor.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic Aperture.Bridge Aperture.Code
open Candidate L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def runF (d X:Nat):Relation 2:=
  .all (.imp (eqF (prFinish (transition d) (.proj 0) (constant (Graded.Code.initial+1)))
    (inc (pair (.proj 1) (.proj 2)))) (.neg (defectF d X (.proj 0))))

def Run (d:Nat)(P:M→Prop)(x k:M):Prop:=
  ∀ w,finalState d w=out x k→¬Defect d P w

theorem runFExact (B:Nat→M→Prop)(d X:Nat)(x k:M):
    runFormula B (runF d X) x k↔Run d (B X) x k:=by
  unfold runFormula runF Run
  simp only [modelHolds,eqModel,prFinishE,constE,incE,pairE,Equations.proj,defectFExact]
  rfl

theorem finishChild {B:Nat→M→Prop}(I:FullInduction B)(d:Nat){w x k:M}
    (h:finalState d w=out x k)(i:M):
    finalState d (Child w i)=at2 (transition d) (pairN x k) i:=by
  unfold Child
  rw [finalCat I,h,out,finishPush,finishZero]

theorem runClosed {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat):
    Closed (Run d (B X)) d:=by
  intro x k h w state defect
  obtain ⟨i,bad⟩:=lowerDefect I d X w defect
  have childValid:valid d (Child w i):=by
    obtain ⟨a,⟨va,t,e⟩,_⟩:=bad.1
    rw [←e] at va
    exact prefixValid I d va
  have z:=finishChild I d state i
  rcases casesZS (at2 (transition d) (pairN x k) i) with a|⟨n,a⟩
  · exact childValid (z.trans a)
  · have eq:at2 (transition d) (pairN x k) i=out (F n) (G n):=by
      rw [a,out,decodePair]
    exact h i _ _ eq _ (z.trans eq) bad

theorem formulaClosed {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat):
    Closed (runFormula B (runF d X)) d:=by
  intro x k h
  apply (runFExact B d X x k).mpr
  apply runClosed I d X
  intro a y z e
  exact (runFExact B d X y z).mp (h a y z e)

theorem rootExact (d:Nat):finalState d (Z:M)=out Arithmetic.dot (put 0 Z Z):=by
  unfold finalState rootState
  rw [finishZero,initialEq];rfl

/-- Entire actual padded arrow-only history comparison is well founded in
the internal least-element sense in every arithmetic model with the
ordinary number-induction schema for formulas with free predicates.
This is semantic first-order completeness input, not a literal
Hilbert or LK derivation. -/
theorem modelNoDescent {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat):
    ¬WholeDefect d (B X):=by
  have launch:=arithmeticLaunch B (runF d X) d I.simple (formulaClosed I d X)
  have good:Run d (B X) Arithmetic.dot (put 0 Z Z):=(runFExact B d X _ _).mp launch
  intro bad
  exact good Z (rootExact d) (rootDefect I d X bad)

theorem modelLeast {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat)(p:∃ x,B X x):
    ∃ x,B X x ∧ ∀ y,before d y x→¬B X y:=by
  classical
  by_cases h:∃ x,B X x ∧ ∀ y,before d y x→¬B X y
  · exact h
  · exfalso;apply modelNoDescent I d X
    refine ⟨p,?_⟩
    intro x px
    apply Classical.byContradiction
    intro a
    apply h
    exact ⟨x,px,fun y e py=>a ⟨y,py,e⟩⟩

def leastF (d X:Nat):Relation 0:=
  .imp (.ex (.mem X (.proj 0)))
    (.ex (.and (.mem X (.proj 0)) (.all (.imp (beforeF d (.proj 0) (.proj 1)) (.neg (.mem X (.proj 0)))))))

theorem leastFExact (B:Nat→M→Prop)(d X:Nat):
    modelHolds B (leastF d X) Fin.elim0↔
      (∃ x,B X x)→∃ x,B X x ∧ ∀ y,before d y x→¬B X y:=by
  unfold leastF
  simp only [modelHolds,modelEx,modelAnd,beforeFExact,Equations.proj,Fin.cases_zero]
  rfl

theorem modelLeastFormula {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat):
    modelHolds B (leastF d X) Fin.elim0:=(leastFExact B d X).mpr (modelLeast I d X)

theorem leastArithmetic (d X:Nat):L2Logic.L2.IsArith ((leastF d X).compile Fin.elim0):=
  compile_arith _ _

#print axioms modelNoDescent
#print axioms modelLeastFormula
#print axioms leastArithmetic
end Aperture.Graded.ArrowFloor.Model
