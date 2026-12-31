import PRAL2BridgeMathlib436.LiteralProofModel
import PRALogic.ModelAutomation.PackedInduction

/-! Model-internal Boolean range of the actual arithmetic-fragment syntax
recognizer. The proof is literal PRA strong arithmetic induction. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.Parametric
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def arithM (n : M) := at1 arithLiteral n

theorem arithCourse (n : M) : arithM n=courseM arithStepPR Z n := by
  unfold arithM at1 arithLiteral
  rw [twoE,Equations.proj,Equations.zero];rfl

theorem arithUnfold (n : M) : arithM n=eval arithStepPR (environment3 Z n (tableM arithStepPR Z n)) := by
  rw [arithCourse,courseEq];rfl

theorem orPRModel {n : Nat} (p q : PR n) (xs : Fin n→M) :
    eval (orPR p q) xs=if eval p xs=Z then eval q xs else O := by
  rw [orPR,chooseE,constE,condModel];rfl

theorem lePRModel {n : Nat} (p q r s : PR n) (xs : Fin n→M) :
    eval (lePR p q r s) xs=if eval p xs≤ₚeval q xs then eval r xs else eval s xs := by
  unfold lePR
  rcases leOrLt (eval p xs) (eval q xs) with h|h
  · rw [ltIfNo _ _ _ _ _ h];simp [h]
  · rw [ltIfYes _ _ _ _ _ h]
    have no : ¬eval p xs≤ₚeval q xs := fun q=>notLT _ (leTrans h q)
    simp [no]

def arithBoolCheck : PR 1 :=
  orPR (isEqPR arithLiteral .zero) (isEqPR arithLiteral (constant 1))

theorem arithBoolCheckIff (n : M) : at1 arithBoolCheck n=O ↔ arithM n=Z∨arithM n=O := by
  unfold arithBoolCheck arithM at1
  simp only [orPRModel,isEqPRModel,Equations.zero,constE]
  change (if (if eval arithLiteral (push n Fin.elim0)=Z then S Z else Z)=Z then
    (if eval arithLiteral (push n Fin.elim0)=O then S Z else Z) else O)=O↔_
  by_cases hz:eval arithLiteral (push n Fin.elim0)=Z <;> by_cases ho:eval arithLiteral (push n Fin.elim0)=S Z <;>
    simp [hz,ho,Equations.nz,O]; exact fun h=>Equations.nz Z h.symm

theorem arithModelBool (n : M) : arithM n=Z∨arithM n=O := by
  apply (arithBoolCheckIff n).mp
  apply strongBool1 arithBoolCheck
  intro v ih
  apply (arithBoolCheckIff v).mpr
  let C:=environment3 Z v (tableM arithStepPR Z v)
  have backSmall (p : PR 3) (h:eval p C<ₚv) :
      eval (back p) C=Z∨eval (back p) C=O := by
    have e:=backValue arithStepPR Z v p h
    change eval (back p) C=courseM arithStepPR Z (eval p C) at e
    rw [e,←arithCourse]
    exact (arithBoolCheckIff _).mp (ih _ h)
  have gSmall (h:F v≠Z) : G v<ₚv := by
    conv_rhs=>rw [←decodePair v]
    exact pairRightStrict _ _ h
  have lSmall (h:F v≠Z) : F (G v)<ₚv := by
    have le:=fstSmall (F (G v)) (G (G v))
    rw [decodePair] at le
    exact leTrans (leSucc le) (gSmall h)
  have rSmall (h:F v≠Z) : G (G v)<ₚv := by
    have le:=sndSmall (F (G v)) (G (G v))
    rw [decodePair] at le
    exact leTrans (leSucc le) (gSmall h)
  rw [arithUnfold]
  change eval arithStepPR C=Z∨eval arithStepPR C=O
  simp only [arithStepPR,lePRModel,constE]
  rw [show eval tag C=F v from tagValue _ _ _]
  change (if F v≤ₚlit 2 then O else eval (isTag 3 (andPR (back childL) (back childR)) (isTag 4 (back body) (isTag 5 (back childR) PR.zero))) C)=Z∨(if F v≤ₚlit 2 then O else eval (isTag 3 (andPR (back childL) (back childR)) (isTag 4 (back body) (isTag 5 (back childR) PR.zero))) C)=O
  by_cases hle:F v≤ₚlit 2
  · rw [ite_eq_left hle]
    exact Or.inr rfl
  · rw [ite_eq_right hle,isTagValue]
    by_cases h3:F v=lit 3
    · rw [ite_eq_left h3,andPRModel]
      have h:F v≠Z:=fun e=>by have :=litInjective 3 0 (h3.symm.trans e);omega
      have left:=backSmall childL (by rw [show eval childL C=F (G v) from leftValue _ _ _];exact lSmall h)
      have right:=backSmall childR (by rw [show eval childR C=G (G v) from rightValue _ _ _];exact rSmall h)
      change (if eval (back childL) C=Z then Z else eval (back childR) C)=Z∨(if eval (back childL) C=Z then Z else eval (back childR) C)=O
      rcases left with l|l
      · rw [ite_eq_left l]; exact Or.inl rfl
      · rw [ite_eq_right (l ▸ Equations.nz Z)]; exact right
    · rw [ite_eq_right h3,isTagValue]
      by_cases h4:F v=lit 4
      · rw [ite_eq_left h4]
        have h:F v≠Z:=fun e=>by have :=litInjective 4 0 (h4.symm.trans e);omega
        exact backSmall body (by rw [show eval body C=G v from bodyValue _ _ _];exact gSmall h)
      · rw [ite_eq_right h4,isTagValue]
        by_cases h5:F v=lit 5
        · rw [ite_eq_left h5]
          have h:F v≠Z:=fun e=>by have :=litInjective 5 0 (h5.symm.trans e);omega
          exact backSmall childR (by rw [show eval childR C=G (G v) from rightValue _ _ _];exact rSmall h)
        · rw [ite_eq_right h5,Equations.zero]
          exact Or.inl rfl

#print axioms arithModelBool
end L2Logic.CodedOmega.Literal.ModelArithmetic
