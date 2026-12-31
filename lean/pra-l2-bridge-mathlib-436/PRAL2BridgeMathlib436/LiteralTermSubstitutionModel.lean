import PRAL2BridgeMathlib436.LiteralTermOccurrenceModel

/-! Actual raw term substitution constructor laws over any PRA model. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

private theorem tagNe (i j : Nat) (h:i≠j) : (lit i:M)≠lit j:=fun e=>h (litInjective i j e)

theorem subTermVar (x t y : M) : subTermM x t (codeOneM 0 y)=if x=y then t else codeOneM 0 y := by
  let n:=codeOneM 0 y
  rw [subTermUnfold]
  change eval termSubStepPR (environment3 (pairN x t) n (tableM termSubStepPR (pairN x t) n))=_
  simp only [termSubStepPR,isTagValue,show F n=lit 0 from fstPair _ _,ite_true]
  simp only [eqIfE',parameterL,parameterR,oneE,Equations.proj,bodyValue,pairE,constE,show G n=y from sndPair _ _]
  change (if F (pairN x t)=y then G (pairN x t) else pairN (lit 0) y)=_
  rw [fstPair,sndPair];rfl

theorem subTermZero (x t : M) : subTermM x t (codeOneM 1 Z)=codeOneM 1 Z := by
  let n:=codeOneM 1 (Z:M)
  rw [subTermUnfold]
  change eval termSubStepPR (environment3 (pairN x t) n (tableM termSubStepPR (pairN x t) n))=_
  simp only [termSubStepPR,isTagValue,show F n=lit 1 from fstPair _ _,tagNe 1 0 (by decide),ite_false,ite_true,chooseE,bodyValue,show G n=Z from sndPair _ _,pairE,constE,Equations.zero,condZ]
  rfl

theorem subTermSucc (x t y : M) : subTermM x t (codeOneM 2 y)=codeOneM 2 (subTermM x t y) := by
  let n:=codeOneM 2 y
  let a:=pairN x t
  let C:=environment3 a n (tableM termSubStepPR a n)
  rw [subTermUnfold x t n]
  change eval termSubStepPR C=_
  have tag:F n=lit 2:=fstPair _ _
  have b:eval body C=y:=by change eval body (environment3 a n (tableM termSubStepPR a n))=y;rw [bodyValue,show G n=y from sndPair _ _]
  have r:=backValue termSubStepPR a n body (by change eval body C<ₚn;rw [b];exact codeOneSmall 2 (by decide) _)
  have eq:eval termSubStepPR C=pairN (lit 2) (eval (back body) C):=by
    change eval termSubStepPR (environment3 a n (tableM termSubStepPR a n))=_
    simp only [termSubStepPR,isTagValue,tag,tagNe 2 0 (by decide),tagNe 2 1 (by decide),ite_false,ite_true,pairE,constE]
    rfl
  rw [eq]
  change eval (back body) C=courseM termSubStepPR a (eval body C) at r
  rw [r,b]
  rw [subTermCourse];rfl

theorem subTermBin (tag : Nat) (ht:tag=3∨tag=4) (x t y z : M) :
    subTermM x t (codeTwoM tag y z)=codeTwoM tag (subTermM x t y) (subTermM x t z) := by
  let n:=codeTwoM tag y z
  let a:=pairN x t
  let C:=environment3 a n (tableM termSubStepPR a n)
  rw [subTermUnfold x t n]
  change eval termSubStepPR C=_
  have tt:F n=lit tag:=fstPair _ _
  have b:G n=pairN y z:=sndPair _ _
  have yl:eval childL C=y:=by change eval childL (environment3 a n (tableM termSubStepPR a n))=y;rw [leftValue,b,fstPair]
  have zr:eval childR C=z:=by change eval childR (environment3 a n (tableM termSubStepPR a n))=z;rw [rightValue,b,sndPair]
  have l:=backValue termSubStepPR a n childL (by change eval childL C<ₚn;rw [yl];exact codeTwoLeftSmall tag (by omega) _ _)
  have r:=backValue termSubStepPR a n childR (by change eval childR C<ₚn;rw [zr];exact codeTwoRightSmall tag (by omega) _ _)
  have eq:eval termSubStepPR C=pairN (lit tag) (pairN (eval (back childL) C) (eval (back childR) C)):=by
    change eval termSubStepPR (environment3 a n (tableM termSubStepPR a n))=_
    simp only [termSubStepPR,isTagValue,tt]
    rcases ht with rfl|rfl <;> simp [tagNe 3 0 (by decide),tagNe 3 1 (by decide),tagNe 3 2 (by decide),
      tagNe 4 0 (by decide),tagNe 4 1 (by decide),tagNe 4 2 (by decide),tagNe 4 3 (by decide),pairE,constE] <;> rfl
  rw [eq]
  change eval (back childL) C=courseM termSubStepPR a (eval childL C) at l
  change eval (back childR) C=courseM termSubStepPR a (eval childR C) at r
  rw [l,r,yl,zr]
  rw [subTermCourse,subTermCourse];rfl

#print axioms subTermVar
#print axioms subTermBin
end L2Logic.CodedOmega.Literal.ModelArithmetic
