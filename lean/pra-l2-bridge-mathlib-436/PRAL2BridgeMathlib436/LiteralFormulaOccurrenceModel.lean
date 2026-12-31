import PRAL2BridgeMathlib436.LiteralTermSubstitutionSound

/-! Uniform constructor equations for the two actual free-variable
recognizers on the original numerical formula codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def freeStep (number : Bool) : PR 3:=if number then numFreeStepPR else setFreeStepPR
def freePR (number : Bool) : PR 2:=if number then numFreeLiteral else setFreeLiteral
def freeM (number : Bool) (x n : M) := at2 (freePR number) x n

theorem freeCourse (number : Bool) (x n : M) : freeM number x n=courseM (freeStep number) x n := by
  unfold freeM at2 freePR freeStep
  cases number <;> simp only [Bool.false_eq_true,ite_false,ite_true,numFreeLiteral,setFreeLiteral,twoE,Equations.proj] <;> rfl

theorem freeUnfold (number : Bool) (x n : M) : freeM number x n=eval (freeStep number) (environment3 x n (tableM (freeStep number) x n)) := by
  rw [freeCourse,courseEq];rfl

private theorem tagNe (i j : Nat) (h:i≠j) : (lit i:M)≠lit j:=fun e=>h (litInjective i j e)

theorem freeImp (number : Bool) (x y z : M) :
    freeM number x (codeTwoM 3 y z)=if freeM number x y=Z then freeM number x z else O := by
  let s:=freeStep number
  let n:=codeTwoM 3 y z
  let C:=environment3 x n (tableM s x n)
  rw [freeUnfold number x n]
  change eval s C=_
  have t:F n=lit 3:=fstPair _ _
  have b:G n=pairN y z:=sndPair _ _
  have yl:eval childL C=y:=by change eval childL (environment3 x n (tableM s x n))=y;rw [leftValue,b,fstPair]
  have zr:eval childR C=z:=by change eval childR (environment3 x n (tableM s x n))=z;rw [rightValue,b,sndPair]
  have l:=backValue s x n childL (by change eval childL C<ₚn;rw [yl];exact codeTwoLeftSmall 3 (by decide) _ _)
  have r:=backValue s x n childR (by change eval childR C<ₚn;rw [zr];exact codeTwoRightSmall 3 (by decide) _ _)
  have ne:¬(lit 3:M)≤ₚlit 2:=fun h=>notLT _ (leTrans ((show (lit 2:M)<ₚlit 3 from leR _)) h)
  have eq:eval s C=eval (orPR (back childL) (back childR)) C:=by
    change eval (freeStep number) (environment3 x n (tableM s x n))=_
    cases number <;> simp only [freeStep,Bool.false_eq_true,ite_false,ite_true,numFreeStepPR,setFreeStepPR,lePRModel,tagValue,constE,t,ne,isTagValue] <;> rfl
  rw [eq,orPRModel]
  change eval (back childL) C=courseM s x (eval childL C) at l
  change eval (back childR) C=courseM s x (eval childR C) at r
  rw [l,r,yl,zr,←freeCourse,←freeCourse]

theorem freeNeg (number : Bool) (x y : M) : freeM number x (codeOneM 4 y)=freeM number x y := by
  let s:=freeStep number
  let n:=codeOneM 4 y
  let C:=environment3 x n (tableM s x n)
  rw [freeUnfold number x n]
  change eval s C=_
  have t:F n=lit 4:=fstPair _ _
  have b:eval body C=y:=by change eval body (environment3 x n (tableM s x n))=y;rw [bodyValue,show G n=y from sndPair _ _]
  have r:=backValue s x n body (by change eval body C<ₚn;rw [b];exact codeOneSmall 4 (by decide) _)
  have ne:¬(lit 4:M)≤ₚlit 2:=fun h=>notLT _ (leTrans ((show (lit 2:M)<ₚlit 4 from leStep _)) h)
  have eq:eval s C=eval (back body) C:=by
    change eval (freeStep number) (environment3 x n (tableM s x n))=_
    cases number <;> simp only [freeStep,Bool.false_eq_true,ite_false,ite_true,numFreeStepPR,setFreeStepPR,lePRModel,tagValue,constE,t,ne,isTagValue,tagNe 4 3 (by decide)] <;> rfl
  rw [eq]
  change eval (back body) C=courseM s x (eval body C) at r
  rw [r,b,←freeCourse]

theorem freeAll (number : Bool) (tag : Nat) (ht:tag=5∨tag=6) (x X p : M) :
    freeM number x (codeTwoM tag X p)=
      if (number=true ∧ tag=5 ∨ number=false ∧ tag=6) ∧ x=X then Z else freeM number x p := by
  let s:=freeStep number
  let n:=codeTwoM tag X p
  let C:=environment3 x n (tableM s x n)
  rw [freeUnfold number x n]
  change eval s C=_
  have t:F n=lit tag:=fstPair _ _
  have b:G n=pairN X p:=sndPair _ _
  have xl:eval childL C=X:=by change eval childL (environment3 x n (tableM s x n))=X;rw [leftValue,b,fstPair]
  have pr:eval childR C=p:=by change eval childR (environment3 x n (tableM s x n))=p;rw [rightValue,b,sndPair]
  have r:=backValue s x n childR (by change eval childR C<ₚn;rw [pr];exact codeTwoRightSmall tag (by omega) _ _)
  have lt:(lit 2:M)<ₚlit tag:=by rcases ht with rfl|rfl;exact leTrans (leStep _) (leStep _);exact leTrans (leStep _) (leTrans (leStep _) (leStep _))
  have ne:¬(lit tag:M)≤ₚlit 2:=fun h=>notLT _ (leTrans lt h)
  have eq:eval s C=if (number=true ∧ tag=5 ∨ number=false ∧ tag=6) ∧ x=X then Z else eval (back childR) C:=by
    change eval (freeStep number) (environment3 x n (tableM s x n))=_
    cases number <;> rcases ht with rfl|rfl
    all_goals
      simp only [freeStep,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,numFreeStepPR,setFreeStepPR,lePRModel,tagValue,constE,t,ne,isTagValue]
      simp [tagNe 5 3 (by decide),tagNe 5 4 (by decide),tagNe 6 3 (by decide),tagNe 6 4 (by decide),tagNe 6 5 (by decide),eqIfE',Equations.proj,leftValue,b,fstPair,Equations.zero]
      rfl
  rw [eq]
  change eval (back childR) C=courseM s x (eval childR C) at r
  rw [r,pr,←freeCourse]

theorem freeAtomic (number : Bool) (tag : Nat) (ht:tag=0∨tag=1) (x y z : M) :
    freeM number x (codeTwoM tag y z)=
      if number=true then (if occursM x y=Z then occursM x z else O) else Z := by
  let s:=freeStep number
  let n:=codeTwoM tag y z
  let C:=environment3 x n (tableM s x n)
  rw [freeUnfold number x n]
  change eval s C=_
  have t:F n=lit tag:=fstPair _ _
  have b:G n=pairN y z:=sndPair _ _
  have yl:eval childL C=y:=by change eval childL (environment3 x n (tableM s x n))=y;rw [leftValue,b,fstPair]
  have zr:eval childR C=z:=by change eval childR (environment3 x n (tableM s x n))=z;rw [rightValue,b,sndPair]
  have le:(lit tag:M)≤ₚlit 2:=by rcases ht with rfl|rfl;exact leZ _;exact leStep _
  have tn:(lit tag:M)≠lit 2:=by rcases ht with rfl|rfl;exact tagNe 0 2 (by decide);exact tagNe 1 2 (by decide)
  cases number
  · change eval setFreeStepPR (environment3 x n (tableM s x n))=_
    simp only [setFreeStepPR,lePRModel,tagValue,constE,t,le,ite_true,isTagValue,tn,ite_false,Equations.zero,Bool.false_eq_true]
  · have eq:eval s C=eval (orPR (two termOccursLiteral (.proj 0) childL) (two termOccursLiteral (.proj 0) childR)) C:=by
      change eval numFreeStepPR (environment3 x n (tableM s x n))=_
      simp only [numFreeStepPR,lePRModel,tagValue,constE,t,le,ite_true,orPRModel,isTagValue,tn,ite_false]
      rfl
    rw [eq,orPRModel,twoE,twoE,Equations.proj,yl,zr]
    rfl

theorem freeMem (number : Bool) (x y X : M) :
    freeM number x (codeTwoM 2 y X)=
      if number=true then (if occursM x y=Z then Z else O) else if x=X then O else Z := by
  let s:=freeStep number
  let n:=codeTwoM 2 y X
  let C:=environment3 x n (tableM s x n)
  rw [freeUnfold number x n]
  change eval s C=_
  have t:F n=lit 2:=fstPair _ _
  have b:G n=pairN y X:=sndPair _ _
  have yl:eval childL C=y:=by change eval childL (environment3 x n (tableM s x n))=y;rw [leftValue,b,fstPair]
  have xr:eval childR C=X:=by change eval childR (environment3 x n (tableM s x n))=X;rw [rightValue,b,sndPair]
  cases number
  · change eval setFreeStepPR (environment3 x n (tableM s x n))=_
    simp only [setFreeStepPR,lePRModel,tagValue,constE,t,show (lit 2:M)≤ₚlit 2 from leR _,ite_true,isTagValue,eqIfE',Equations.proj,rightValue,b,sndPair,Equations.zero,Bool.false_eq_true,ite_false]
    rfl
  · have eq:eval s C=eval (orPR (two termOccursLiteral (.proj 0) childL) .zero) C:=by
      change eval numFreeStepPR (environment3 x n (tableM s x n))=_
      simp only [numFreeStepPR,lePRModel,tagValue,constE,t,show (lit 2:M)≤ₚlit 2 from leR _,ite_true,orPRModel,isTagValue]
      rfl
    rw [eq,orPRModel,twoE,Equations.proj,Equations.zero,yl]
    rfl

#print axioms freeAtomic
#print axioms freeImp
#print axioms freeNeg
#print axioms freeAll
end L2Logic.CodedOmega.Literal.ModelArithmetic
