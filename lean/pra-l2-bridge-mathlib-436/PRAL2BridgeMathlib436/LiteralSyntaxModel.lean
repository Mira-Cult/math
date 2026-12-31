import L2LogicMathlib436.LiteralAssignment
import PRALogic.ModelAutomation.ActualParamCourse

/-! Arbitrary-model arithmetic equations for the *actual* literal
coded-model syntax programs. The course table is the public
parameterized course implementation, not a standard-Nat oracle. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem pairRightStrict (x y : M) (hx : x≠Z) : y<ₚ pairN x y := by
  have nx : x ⊕ₚ y≠Z := by
    intro e
    have h:=leParts x y
    rw [e,LEq,subZ] at h
    exact hx h
  have nt : tri (x⊕ₚy)≠Z := by
    intro e
    have h:=triSelf (x⊕ₚy)
    rw [e,LEq,subZ] at h
    exact nx h
  unfold pairN
  rw [← pos nt,addSucc]
  exact leSucc (leParts' _ _)

def codeOneM (tag : Nat) (x : M) : M:=pairN (lit tag) x
def codeTwoM (tag : Nat) (x y : M) : M:=pairN (lit tag) (pairN x y)

theorem codeOneSmall (tag : Nat) (ht : tag≠0) (x : M) : x<ₚ codeOneM tag x := by
  apply pairRightStrict
  intro h
  exact ht (litInjective _ _ h)

theorem codeTwoLeftSmall (tag : Nat) (ht : tag≠0) (x y : M) : x<ₚ codeTwoM tag x y :=
  leTrans (leSucc (fstSmall x y)) (codeOneSmall tag ht (pairN x y))

theorem codeTwoRightSmall (tag : Nat) (ht : tag≠0) (x y : M) : y<ₚ codeTwoM tag x y :=
  leTrans (leSucc (sndSmall x y)) (codeOneSmall tag ht (pairN x y))

def environment3 (a n c : M) : Fin 3→M:=push a (push n (push c Fin.elim0))

theorem tagValue (a n c : M) : eval tag (environment3 a n c)=F n := by
  unfold tag; rw [oneE,Equations.proj]; rfl

theorem bodyValue (a n c : M) : eval body (environment3 a n c)=G n := by
  unfold body; rw [oneE,Equations.proj]; rfl

theorem leftValue (a n c : M) : eval childL (environment3 a n c)=F (G n) := by
  unfold childL; rw [oneE,bodyValue]; rfl

theorem rightValue (a n c : M) : eval childR (environment3 a n c)=G (G n) := by
  unfold childR; rw [oneE,bodyValue]; rfl

theorem backValue (s : PR 3) (a n : M) (p : PR 3)
    (h : eval p (environment3 a n (tableM s a n))<ₚn) :
    eval (back p) (environment3 a n (tableM s a n))=
      courseM s a (eval p (environment3 a n (tableM s a n))) := by
  unfold back
  rw [lookupPrevM,Equations.proj,Equations.proj]
  exact previousCorrect s a n _ h

theorem isTagValue (a n c : M) (i : Nat) (u v : PR 3) :
    eval (isTag i u v) (environment3 a n c)=
      if F n=lit i then eval u (environment3 a n c) else eval v (environment3 a n c) := by
  rw [isTag,eqIfE',tagValue,constE]

def termEvalM (a n : M):=at2 evalTermLiteral a n

theorem termEvalUnfold (a n : M) :
    termEvalM a n=eval termEvalStepPR (environment3 a n (tableM termEvalStepPR a n)) := by
  unfold termEvalM evalTermLiteral at2
  rw [twoE,Equations.proj,Equations.proj]
  exact courseEq termEvalStepPR a n

theorem termEvalSucc (a t : M) :
    termEvalM a (codeOneM 2 t)=S (termEvalM a t) := by
  let n:=codeOneM 2 t
  let C:=environment3 a n (tableM termEvalStepPR a n)
  have tagEq : F n=lit 2:=fstPair _ _
  have bodyEq : G n=t:=sndPair _ _
  have h01 : lit (2:Nat)≠(lit 0:M):=fun h=>by have :=litInjective _ _ h; omega
  have h11 : lit (2:Nat)≠(lit 1:M):=fun h=>by have :=litInjective _ _ h; omega
  rw [termEvalUnfold]
  change eval termEvalStepPR C=_
  simp only [termEvalStepPR,isTagValue,tagEq,h01,h11,ite_false,ite_true,incE,C]
  have backCorrect:=backValue termEvalStepPR a n body (by rw [bodyValue,bodyEq]; exact codeOneSmall 2 (by decide) t)
  change S (eval (back body) (environment3 a n (tableM termEvalStepPR a n)))=_
  rw [backCorrect,bodyValue,bodyEq]
  congr 1
  rw [termEvalM,evalTermLiteral,at2,twoE,Equations.proj,Equations.proj]
  rfl

private theorem litNe (i j : Nat) (h : i≠j) : (lit i:M)≠lit j:=fun e=>h (litInjective i j e)

theorem termEvalCourse (a n : M) : termEvalM a n=courseM termEvalStepPR a n := by
  unfold termEvalM evalTermLiteral at2
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem termEvalZero (a : M) : termEvalM a (codeOneM 1 Z)=Z := by
  let n:=codeOneM 1 (Z:M)
  have tagEq : F n=lit 1:=fstPair _ _
  rw [termEvalUnfold]
  change eval termEvalStepPR (environment3 a n (tableM termEvalStepPR a n))=_
  simp only [termEvalStepPR,isTagValue,tagEq,litNe 1 0 (by decide),ite_false,ite_true,Equations.zero]

theorem termEvalVar (a x : M) : termEvalM a (codeOneM 0 x)=at2 lookupLiteral a x := by
  let n:=codeOneM 0 x
  have tagEq : F n=lit 0:=fstPair _ _
  have bodyEq : G n=x:=sndPair _ _
  rw [termEvalUnfold]
  change eval termEvalStepPR (environment3 a n (tableM termEvalStepPR a n))=_
  simp only [termEvalStepPR,isTagValue,tagEq,ite_true,twoE,Equations.proj,bodyValue,bodyEq]
  rfl

theorem termEvalAdd (a x y : M) :
    termEvalM a (codeTwoM 3 x y)=termEvalM a x⊕ₚtermEvalM a y := by
  let n:=codeTwoM 3 x y
  let C:=environment3 a n (tableM termEvalStepPR a n)
  have tagEq : F n=lit 3:=fstPair _ _
  have bodyEq : G n=pairN x y:=sndPair _ _
  have xl : eval childL C=x:=by change eval childL (environment3 a n (tableM termEvalStepPR a n))=x; rw [leftValue,bodyEq,fstPair]
  have yr : eval childR C=y:=by change eval childR (environment3 a n (tableM termEvalStepPR a n))=y; rw [rightValue,bodyEq,sndPair]
  have bl := backValue termEvalStepPR a n childL (by change eval childL C<ₚn; rw [xl]; exact codeTwoLeftSmall 3 (by decide) x y)
  have br := backValue termEvalStepPR a n childR (by change eval childR C<ₚn; rw [yr]; exact codeTwoRightSmall 3 (by decide) x y)
  rw [termEvalUnfold]
  change eval termEvalStepPR C=_
  simp only [termEvalStepPR,isTagValue,tagEq,litNe 3 0 (by decide),litNe 3 1 (by decide),litNe 3 2 (by decide),ite_false,ite_true,addE,C]
  change eval (back childL) C⊕ₚeval (back childR) C=_
  change eval (back childL) C=courseM termEvalStepPR a (eval childL C) at bl
  change eval (back childR) C=courseM termEvalStepPR a (eval childR C) at br
  rw [bl,br,xl,yr,← termEvalCourse,← termEvalCourse]

theorem termEvalMul (a x y : M) :
    termEvalM a (codeTwoM 4 x y)=at2 timesPR (termEvalM a x) (termEvalM a y) := by
  let n:=codeTwoM 4 x y
  let C:=environment3 a n (tableM termEvalStepPR a n)
  have tagEq : F n=lit 4:=fstPair _ _
  have bodyEq : G n=pairN x y:=sndPair _ _
  have xl : eval childL C=x:=by change eval childL (environment3 a n (tableM termEvalStepPR a n))=x; rw [leftValue,bodyEq,fstPair]
  have yr : eval childR C=y:=by change eval childR (environment3 a n (tableM termEvalStepPR a n))=y; rw [rightValue,bodyEq,sndPair]
  have bl := backValue termEvalStepPR a n childL (by change eval childL C<ₚn; rw [xl]; exact codeTwoLeftSmall 4 (by decide) x y)
  have br := backValue termEvalStepPR a n childR (by change eval childR C<ₚn; rw [yr]; exact codeTwoRightSmall 4 (by decide) x y)
  rw [termEvalUnfold]
  change eval termEvalStepPR C=_
  simp only [termEvalStepPR,isTagValue,tagEq,litNe 4 0 (by decide),litNe 4 1 (by decide),litNe 4 2 (by decide),
    litNe 4 3 (by decide),ite_false,ite_true,twoE,C]
  change at2 timesPR (eval (back childL) C) (eval (back childR) C)=_
  change eval (back childL) C=courseM termEvalStepPR a (eval childL C) at bl
  change eval (back childR) C=courseM termEvalStepPR a (eval childR C) at br
  rw [bl,br,xl,yr,← termEvalCourse,← termEvalCourse]

def lookupM (a x : M):=at2 lookupLiteral a x

theorem lookupCourse (a x : M) : lookupM a x=courseM lookupStepPR x a := by
  unfold lookupM lookupLiteral at2
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem lookupZero (x : M) : lookupM (Z:M) x=Z := by
  rw [lookupCourse,courseEq]
  unfold at3 lookupStepPR
  rw [chooseE,Equations.proj,Equations.zero]
  change cond Z Z _=Z
  exact condZ _ _

theorem lookupPush (a x v y : M) : lookupM (consN (pairN x v) a) y=
    if x=y then v else lookupM a y := by
  let n:=consN (pairN x v) a
  let C:=environment3 y n (tableM lookupStepPR y n)
  have nz : n≠Z:=Equations.nz _
  have headEq : head n=pairN x v:=headCons _ _
  have tailEq : tail n=a:=tailCons _ _
  have hhead : eval (one first (hd (.proj 1))) C=x:=by
    rw [oneE,headE,Equations.proj]; change F (head n)=x; rw [headEq,fstPair]
  have hval : eval (one second (hd (.proj 1))) C=v:=by
    rw [oneE,headE,Equations.proj]; change G (head n)=v; rw [headEq,sndPair]
  have htail : eval (tl (.proj 1)) C=a:=by
    rw [tailE,Equations.proj]; exact tailEq
  have bk:=backValue lookupStepPR y n (tl (.proj 1)) (by change eval (tl (.proj 1)) C<ₚn; rw [htail]; exact consGrows _ _)
  rw [lookupCourse,courseEq]
  change eval lookupStepPR C=_
  rw [lookupStepPR,chooseE,Equations.proj]
  change cond n (eval .zero C) (eval (eqIf _ _ _ _) C)=_
  rw [condNZ nz,eqIfE',hhead,hval,Equations.proj]
  change (if x=y then v else eval (back (tl (.proj 1))) C)=_
  change eval (back (tl (.proj 1))) C=courseM lookupStepPR y (eval (tl (.proj 1)) C) at bk
  rw [bk,htail,← lookupCourse]

#print axioms termEvalZero
#print axioms termEvalVar
#print axioms termEvalAdd
#print axioms termEvalMul
#print axioms lookupPush
#print axioms termEvalSucc
end L2Logic.CodedOmega.Literal.ModelArithmetic
