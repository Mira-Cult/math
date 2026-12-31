import PRAL2BridgeMathlib436.LiteralSyntaxCases

/-! Constructor equations of the actual term occurrence tester and
substitution program, in arbitrary (including nonstandard) PRA models. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def occursM (x n : M) := at2 termOccursLiteral x n
def subTermM (x t n : M) := at2 termSubLiteral (pairN x t) n

theorem occursCourse (x n : M) : occursM x n=courseM termOccursStepPR x n := by
  unfold occursM at2 termOccursLiteral
  rw [twoE,Equations.proj,Equations.proj];rfl
theorem subTermCourse (x t n : M) : subTermM x t n=courseM termSubStepPR (pairN x t) n := by
  unfold subTermM at2 termSubLiteral
  rw [twoE,Equations.proj,Equations.proj];rfl
theorem occursUnfold (x n : M) : occursM x n=eval termOccursStepPR (environment3 x n (tableM termOccursStepPR x n)) := by
  rw [occursCourse,courseEq];rfl
theorem subTermUnfold (x t n : M) : subTermM x t n=eval termSubStepPR (environment3 (pairN x t) n (tableM termSubStepPR (pairN x t) n)) := by
  rw [subTermCourse,courseEq];rfl

theorem occursVar (x y : M) : occursM x (codeOneM 0 y)=if x=y then O else Z := by
  let n:=codeOneM 0 y
  rw [occursUnfold]
  change eval termOccursStepPR (environment3 x n (tableM termOccursStepPR x n))=_
  simp only [termOccursStepPR,isTagValue,show F n=lit 0 from fstPair _ _,ite_true]
  change eval (isEqPR (.proj 0) body) (environment3 x n (tableM termOccursStepPR x n))=_
  rw [isEqPRModel,Equations.proj,bodyValue,show G n=y from sndPair _ _]
  rfl

theorem occursZero (x : M) : occursM x (codeOneM 1 Z)=Z := by
  let n:=codeOneM 1 (Z:M)
  rw [occursUnfold]
  change eval termOccursStepPR (environment3 x n (tableM termOccursStepPR x n))=Z
  simp only [termOccursStepPR,isTagValue,show F n=lit 1 from fstPair _ _,show (lit 1:M)≠lit 0 from fun e=>by have :=litInjective 1 0 e;omega,ite_false,ite_true,Equations.zero]

theorem occursSucc (x y : M) : occursM x (codeOneM 2 y)=occursM x y := by
  let n:=codeOneM 2 y
  let C:=environment3 x n (tableM termOccursStepPR x n)
  rw [occursUnfold x n]
  change eval termOccursStepPR C=_
  have t : F n=lit 2:=fstPair _ _
  have b : eval body C=y:=by change eval body (environment3 x n (tableM termOccursStepPR x n))=y;rw [bodyValue,show G n=y from sndPair _ _]
  have r:=backValue termOccursStepPR x n body (by change eval body C<ₚn;rw [b];exact codeOneSmall 2 (by decide) _)
  have eq:eval termOccursStepPR C=eval (back body) C:=by
    change eval termOccursStepPR (environment3 x n (tableM termOccursStepPR x n))=_
    simp only [termOccursStepPR,isTagValue,t,show (lit 2:M)≠lit 0 from fun e=>by have :=litInjective 2 0 e;omega,show (lit 2:M)≠lit 1 from fun e=>by have :=litInjective 2 1 e;omega,ite_false,ite_true]
    rfl
  rw [eq]
  change eval (back body) C=courseM termOccursStepPR x (eval body C) at r
  rw [r,b,←occursCourse]

theorem occursBin (tag : Nat) (ht:tag=3∨tag=4) (x y z : M) :
    occursM x (codeTwoM tag y z)=if occursM x y=Z then occursM x z else O := by
  let n:=codeTwoM tag y z
  let C:=environment3 x n (tableM termOccursStepPR x n)
  rw [occursUnfold x n]
  change eval termOccursStepPR C=_
  have t:F n=lit tag:=fstPair _ _
  have b:G n=pairN y z:=sndPair _ _
  have yl:eval childL C=y:=by change eval childL (environment3 x n (tableM termOccursStepPR x n))=y;rw [leftValue,b,fstPair]
  have zr:eval childR C=z:=by change eval childR (environment3 x n (tableM termOccursStepPR x n))=z;rw [rightValue,b,sndPair]
  have l:=backValue termOccursStepPR x n childL (by change eval childL C<ₚn;rw [yl];exact codeTwoLeftSmall tag (by omega) _ _)
  have r:=backValue termOccursStepPR x n childR (by change eval childR C<ₚn;rw [zr];exact codeTwoRightSmall tag (by omega) _ _)
  have eq:eval termOccursStepPR C=eval (orPR (back childL) (back childR)) C:=by
    change eval termOccursStepPR (environment3 x n (tableM termOccursStepPR x n))=_
    simp only [termOccursStepPR,isTagValue,t]
    rcases ht with rfl|rfl <;> simp [show (lit 3:M)≠lit 0 from fun e=>by have :=litInjective 3 0 e;omega,
      show (lit 3:M)≠lit 1 from fun e=>by have :=litInjective 3 1 e;omega,
      show (lit 3:M)≠lit 2 from fun e=>by have :=litInjective 3 2 e;omega,
      show (lit 4:M)≠lit 0 from fun e=>by have :=litInjective 4 0 e;omega,
      show (lit 4:M)≠lit 1 from fun e=>by have :=litInjective 4 1 e;omega,
      show (lit 4:M)≠lit 2 from fun e=>by have :=litInjective 4 2 e;omega,
      show (lit 4:M)≠lit 3 from fun e=>by have :=litInjective 4 3 e;omega] <;> rfl
  rw [eq,orPRModel]
  change eval (back childL) C=courseM termOccursStepPR x (eval childL C) at l
  change eval (back childR) C=courseM termOccursStepPR x (eval childR C) at r
  rw [l,r,yl,zr,←occursCourse,←occursCourse]

#print axioms occursVar
#print axioms occursBin
end L2Logic.CodedOmega.Literal.ModelArithmetic
