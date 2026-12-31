import PRAL2BridgeMathlib436.LiteralSyntaxModel

/-! Exact arbitrary-model validity constructor clauses for the actual
literal raw term and formula height programs. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

private theorem litNe' (i j : Nat) (h : i≠j) : (lit i:M)≠lit j:=fun e=>h (litInjective i j e)

theorem liftHeightValid {k : Nat} (p : PR k) (xs : Fin k→M) :
    eval (liftHeightPR p) xs≠Z ↔ eval p xs≠Z := by
  rw [liftHeightPR,chooseE,Equations.zero,incE]
  by_cases h : eval p xs=Z
  · rw [h,condZ]
  · rw [condNZ h]; exact ⟨fun _=>h,fun _=>Equations.nz _⟩

theorem joinHeightValid {k : Nat} (p q : PR k) (xs : Fin k→M) :
    eval (joinHeightPR p q) xs≠Z ↔ eval p xs≠Z ∧ eval q xs≠Z := by
  rw [joinHeightPR,chooseE,chooseE,Equations.zero,incE]
  by_cases h : eval p xs=Z
  · rw [h,condZ]; simp
  · rw [condNZ h]
    by_cases j : eval q xs=Z
    · rw [j,condZ]; simp
    · rw [condNZ j]; exact ⟨fun _=>⟨h,j⟩,fun _=>Equations.nz _⟩

def termHeightM (n : M) := at1 termHeightLiteral n
def formHeightM (n : M) := at1 formHeightLiteral n

theorem termHeightCourse (n : M) :
    termHeightM n=courseM termHeightStepPR Z n := by
  unfold termHeightM termHeightLiteral at1
  rw [twoE,Equations.proj,Equations.zero]
  rfl

theorem formHeightCourse (n : M) :
    formHeightM n=courseM formHeightStepPR Z n := by
  unfold formHeightM formHeightLiteral at1
  rw [twoE,Equations.proj,Equations.zero]
  rfl

theorem termHeightUnfold (n : M) :
    termHeightM n=eval termHeightStepPR (environment3 Z n (tableM termHeightStepPR Z n)) := by
  rw [termHeightCourse,courseEq]; rfl

theorem formHeightUnfold (n : M) :
    formHeightM n=eval formHeightStepPR (environment3 Z n (tableM formHeightStepPR Z n)) := by
  rw [formHeightCourse,courseEq]; rfl

theorem termVarValid (x : M) : termHeightM (codeOneM 0 x)≠Z := by
  let n:=codeOneM 0 x
  have tagEq : F n=lit 0:=fstPair _ _
  rw [termHeightUnfold]
  change eval termHeightStepPR (environment3 Z n (tableM termHeightStepPR Z n))≠Z
  simp only [termHeightStepPR,isTagValue,tagEq,ite_true,constE]
  exact Equations.nz _

theorem termZeroValid : termHeightM (codeOneM 1 (Z:M))≠Z := by
  let n:=codeOneM 1 (Z:M)
  have tagEq : F n=lit 1:=fstPair _ _
  have bEq : G n=Z:=sndPair _ _
  rw [termHeightUnfold]
  change eval termHeightStepPR (environment3 Z n (tableM termHeightStepPR Z n))≠Z
  simp only [termHeightStepPR,isTagValue,tagEq,litNe' 1 0 (by decide),ite_false,ite_true,chooseE,bodyValue,bEq,constE,Equations.zero,condZ]
  exact Equations.nz _

theorem termSuccValid (x : M) : termHeightM (codeOneM 2 x)≠Z ↔ termHeightM x≠Z := by
  let n:=codeOneM 2 x
  let C:=environment3 Z n (tableM termHeightStepPR Z n)
  have te : F n=lit 2:=fstPair _ _
  have be : G n=x:=sndPair _ _
  rw [termHeightUnfold]
  change eval termHeightStepPR C≠Z ↔ _
  simp only [termHeightStepPR,isTagValue,te,litNe' 2 0 (by decide),litNe' 2 1 (by decide),ite_false,ite_true,liftHeightValid,C]
  change eval (back body) C≠Z ↔ _
  have e:=backValue termHeightStepPR Z n body (by rw [bodyValue,be]; exact codeOneSmall 2 (by decide) x)
  change eval (back body) C=courseM termHeightStepPR Z (eval body C) at e
  rw [e]
  have b : eval body C=x:=by change eval body (environment3 Z n (tableM termHeightStepPR Z n))=x; rw [bodyValue,be]
  rw [b,← termHeightCourse]

theorem termBinaryValid (tag : Nat) (h : tag=3∨tag=4) (x y : M) :
    termHeightM (codeTwoM tag x y)≠Z ↔ termHeightM x≠Z ∧ termHeightM y≠Z := by
  let n:=codeTwoM tag x y
  let C:=environment3 Z n (tableM termHeightStepPR Z n)
  have te : F n=lit tag:=fstPair _ _
  have be : G n=pairN x y:=sndPair _ _
  have xl : eval childL C=x:=by change eval childL (environment3 Z n (tableM termHeightStepPR Z n))=x; rw [leftValue,be,fstPair]
  have yr : eval childR C=y:=by change eval childR (environment3 Z n (tableM termHeightStepPR Z n))=y; rw [rightValue,be,sndPair]
  have ne : tag≠0:=by omega
  have bl:=backValue termHeightStepPR Z n childL (by change eval childL C<ₚn; rw [xl]; exact codeTwoLeftSmall tag ne x y)
  have br:=backValue termHeightStepPR Z n childR (by change eval childR C<ₚn; rw [yr]; exact codeTwoRightSmall tag ne x y)
  rw [termHeightUnfold]
  change eval termHeightStepPR C≠Z ↔ _
  have eq : eval termHeightStepPR C=eval (joinHeightPR (back childL) (back childR)) C := by
    change eval termHeightStepPR (environment3 Z n (tableM termHeightStepPR Z n))=_
    simp only [termHeightStepPR,isTagValue,te]
    rcases h with rfl|rfl
    · simp [litNe' 3 0 (by decide),litNe' 3 1 (by decide),litNe' 3 2 (by decide)]; rfl
    · simp [litNe' 4 0 (by decide),litNe' 4 1 (by decide),litNe' 4 2 (by decide),litNe' 4 3 (by decide)]; rfl
  rw [eq,joinHeightValid]
  change eval (back childL) C=courseM termHeightStepPR Z (eval childL C) at bl
  change eval (back childR) C=courseM termHeightStepPR Z (eval childR C) at br
  rw [bl,br,xl,yr,← termHeightCourse,← termHeightCourse]

theorem formAtomicValid (tag : Nat) (h : tag=0∨tag=1) (x y : M) :
    formHeightM (codeTwoM tag x y)≠Z ↔ termHeightM x≠Z ∧ termHeightM y≠Z := by
  let n:=codeTwoM tag x y
  let C:=environment3 Z n (tableM formHeightStepPR Z n)
  have te : F n=lit tag:=fstPair _ _
  have be : G n=pairN x y:=sndPair _ _
  have xl : eval childL C=x:=by change eval childL (environment3 Z n (tableM formHeightStepPR Z n))=x; rw [leftValue,be,fstPair]
  have yr : eval childR C=y:=by change eval childR (environment3 Z n (tableM formHeightStepPR Z n))=y; rw [rightValue,be,sndPair]
  rw [formHeightUnfold]
  change eval formHeightStepPR C≠Z ↔ _
  have eq : eval formHeightStepPR C=eval (joinHeightPR (one termHeightLiteral childL) (one termHeightLiteral childR)) C := by
    change eval formHeightStepPR (environment3 Z n (tableM formHeightStepPR Z n))=_
    simp only [formHeightStepPR,isTagValue,te]
    rcases h with rfl|rfl
    · simp; rfl
    · simp [litNe' 1 0 (by decide)]; rfl
  rw [eq,joinHeightValid,oneE,oneE,xl,yr]
  rfl

theorem formImpValid (x y : M) :
    formHeightM (codeTwoM 3 x y)≠Z ↔ formHeightM x≠Z ∧ formHeightM y≠Z := by
  let n:=codeTwoM 3 x y
  let C:=environment3 Z n (tableM formHeightStepPR Z n)
  have te : F n=lit 3:=fstPair _ _
  have be : G n=pairN x y:=sndPair _ _
  have xl : eval childL C=x:=by change eval childL (environment3 Z n (tableM formHeightStepPR Z n))=x; rw [leftValue,be,fstPair]
  have yr : eval childR C=y:=by change eval childR (environment3 Z n (tableM formHeightStepPR Z n))=y; rw [rightValue,be,sndPair]
  have bl:=backValue formHeightStepPR Z n childL (by change eval childL C<ₚn; rw [xl]; exact codeTwoLeftSmall 3 (by decide) x y)
  have br:=backValue formHeightStepPR Z n childR (by change eval childR C<ₚn; rw [yr]; exact codeTwoRightSmall 3 (by decide) x y)
  rw [formHeightUnfold]
  change eval formHeightStepPR C≠Z ↔ _
  simp only [formHeightStepPR,isTagValue,te,litNe' 3 0 (by decide),litNe' 3 1 (by decide),litNe' 3 2 (by decide),ite_false,ite_true,joinHeightValid,C]
  change (eval (back childL) C≠Z ∧ eval (back childR) C≠Z) ↔ _
  change eval (back childL) C=courseM formHeightStepPR Z (eval childL C) at bl
  change eval (back childR) C=courseM formHeightStepPR Z (eval childR C) at br
  rw [bl,br,xl,yr,← formHeightCourse,← formHeightCourse]

theorem formMemValid (x X : M) : formHeightM (codeTwoM 2 x X)≠Z ↔ termHeightM x≠Z := by
  let n:=codeTwoM 2 x X
  let C:=environment3 Z n (tableM formHeightStepPR Z n)
  have te : F n=lit 2:=fstPair _ _
  have be : G n=pairN x X:=sndPair _ _
  have xl : eval childL C=x:=by change eval childL (environment3 Z n (tableM formHeightStepPR Z n))=x; rw [leftValue,be,fstPair]
  rw [formHeightUnfold]
  change eval formHeightStepPR C≠Z ↔ _
  simp only [formHeightStepPR,isTagValue,te,litNe' 2 0 (by decide),litNe' 2 1 (by decide),ite_false,ite_true,liftHeightValid,oneE,C]
  change at1 termHeightLiteral (eval childL C)≠Z ↔ _
  rw [xl]
  rfl

theorem formNegValid (p : M) : formHeightM (codeOneM 4 p)≠Z ↔ formHeightM p≠Z := by
  let n:=codeOneM 4 p
  let C:=environment3 Z n (tableM formHeightStepPR Z n)
  have te : F n=lit 4:=fstPair _ _
  have be : G n=p:=sndPair _ _
  have bl:=backValue formHeightStepPR Z n body (by rw [bodyValue,be]; exact codeOneSmall 4 (by decide) p)
  rw [formHeightUnfold]
  change eval formHeightStepPR C≠Z ↔ _
  simp only [formHeightStepPR,isTagValue,te,litNe' 4 0 (by decide),litNe' 4 1 (by decide),litNe' 4 2 (by decide),
    litNe' 4 3 (by decide),ite_false,ite_true,liftHeightValid,C]
  change eval (back body) C≠Z ↔ _
  change eval (back body) C=courseM formHeightStepPR Z (eval body C) at bl
  have b : eval body C=p:=by change eval body (environment3 Z n (tableM formHeightStepPR Z n))=p; rw [bodyValue,be]
  rw [bl,b,← formHeightCourse]

theorem formAllValid (tag : Nat) (h : tag=5∨tag=6) (X p : M) :
    formHeightM (codeTwoM tag X p)≠Z ↔ formHeightM p≠Z := by
  let n:=codeTwoM tag X p
  let C:=environment3 Z n (tableM formHeightStepPR Z n)
  have te : F n=lit tag:=fstPair _ _
  have be : G n=pairN X p:=sndPair _ _
  have yr : eval childR C=p:=by change eval childR (environment3 Z n (tableM formHeightStepPR Z n))=p; rw [rightValue,be,sndPair]
  have ne : tag≠0:=by omega
  have br:=backValue formHeightStepPR Z n childR (by change eval childR C<ₚn; rw [yr]; exact codeTwoRightSmall tag ne X p)
  rw [formHeightUnfold]
  change eval formHeightStepPR C≠Z ↔ _
  have eq : eval formHeightStepPR C=eval (liftHeightPR (back childR)) C := by
    change eval formHeightStepPR (environment3 Z n (tableM formHeightStepPR Z n))=_
    simp only [formHeightStepPR,isTagValue,te]
    rcases h with rfl|rfl
    · simp [litNe' 5 0 (by decide),litNe' 5 1 (by decide),litNe' 5 2 (by decide),litNe' 5 3 (by decide),litNe' 5 4 (by decide)]; rfl
    · simp [litNe' 6 0 (by decide),litNe' 6 1 (by decide),litNe' 6 2 (by decide),litNe' 6 3 (by decide),litNe' 6 4 (by decide),litNe' 6 5 (by decide)]; rfl
  rw [eq,liftHeightValid]
  change eval (back childR) C=courseM formHeightStepPR Z (eval childR C) at br
  rw [br,yr,← formHeightCourse]

#print axioms formMemValid
#print axioms formNegValid
#print axioms formAllValid
#print axioms termBinaryValid
#print axioms formAtomicValid
#print axioms formImpValid
end L2Logic.CodedOmega.Literal.ModelArithmetic
