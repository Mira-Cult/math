import PRAL2BridgeMathlib436.LiteralFormulaOccurrenceModel

/-! The actual two raw substitution and capture-safety programs have
constructor equations inside every PRA model. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def safeStep (num : Bool) : PR 3:=if num then safeNumStepPR else safeSetStepPR
def subStep (num : Bool) : PR 3:=if num then sub0StepPR else sub1StepPR
def safePR (num : Bool) : PR 2:=if num then safeNumLiteral else safeSetLiteral
def subPR (num : Bool) : PR 2:=if num then sub0Literal else sub1Literal
def safeM (num : Bool) (x t n : M) := at2 (safePR num) (pairN x t) n
def subFormM (num : Bool) (x t n : M) := at2 (subPR num) (pairN x t) n

theorem safeCourse (num : Bool) (x t n : M) :
    safeM num x t n=courseM (safeStep num) (pairN x t) n := by
  unfold safeM at2 safePR safeStep
  cases num <;> simp only [Bool.false_eq_true,ite_false,ite_true,safeNumLiteral,safeSetLiteral,twoE,Equations.proj] <;> rfl
theorem subFormCourse (num : Bool) (x t n : M) :
    subFormM num x t n=courseM (subStep num) (pairN x t) n := by
  unfold subFormM at2 subPR subStep
  cases num <;> simp only [Bool.false_eq_true,ite_false,ite_true,sub0Literal,sub1Literal,twoE,Equations.proj] <;> rfl
theorem safeUnfold (num : Bool) (x t n : M) :
    safeM num x t n=eval (safeStep num) (environment3 (pairN x t) n (tableM (safeStep num) (pairN x t) n)) := by
  rw [safeCourse,courseEq];rfl
theorem subFormUnfold (num : Bool) (x t n : M) :
    subFormM num x t n=eval (subStep num) (environment3 (pairN x t) n (tableM (subStep num) (pairN x t) n)) := by
  rw [subFormCourse,courseEq];rfl

private theorem tagNe (i j : Nat) (h:i≠j) : (lit i:M)≠lit j:=fun e=>h (litInjective i j e)

-- General structural readback at each binary/unary code, reusable
-- across primitive-recursive syntax folds.
theorem backOne (s : PR 3) (a : M) (tag : Nat) (ht:tag≠0) (p : M) :
    eval (back body) (environment3 a (codeOneM tag p) (tableM s a (codeOneM tag p)))=courseM s a p := by
  let n:=codeOneM tag p
  have b:G n=p:=sndPair _ _
  have r:=backValue s a n body (by rw [bodyValue,b];exact codeOneSmall tag ht _)
  rwa [bodyValue,b] at r

theorem backTwoLeft (s : PR 3) (a : M) (tag : Nat) (ht:tag≠0) (p q : M) :
    eval (back childL) (environment3 a (codeTwoM tag p q) (tableM s a (codeTwoM tag p q)))=courseM s a p := by
  let n:=codeTwoM tag p q
  have b:G n=pairN p q:=sndPair _ _
  have r:=backValue s a n childL (by rw [leftValue,b,fstPair];exact codeTwoLeftSmall tag ht _ _)
  rwa [leftValue,b,fstPair] at r

theorem backTwoRight (s : PR 3) (a : M) (tag : Nat) (ht:tag≠0) (p q : M) :
    eval (back childR) (environment3 a (codeTwoM tag p q) (tableM s a (codeTwoM tag p q)))=courseM s a q := by
  let n:=codeTwoM tag p q
  have b:G n=pairN p q:=sndPair _ _
  have r:=backValue s a n childR (by rw [rightValue,b,sndPair];exact codeTwoRightSmall tag ht _ _)
  rwa [rightValue,b,sndPair] at r

theorem safeAtomic (num : Bool) (tag : Nat) (ht:tag≤2) (x t p q : M) :
    safeM num x t (codeTwoM tag p q)=O := by
  let n:=codeTwoM tag p q
  let a:=pairN x t
  rw [safeUnfold]
  have te:F n=lit tag:=fstPair _ _
  have le:(lit tag:M)≤ₚlit 2:=by
    have e:tag=0∨tag=1∨tag=2:=by omega
    rcases e with rfl|rfl|rfl
    · exact leZ _
    · exact leStep _
    · exact leR _
  change eval (safeStep num) (environment3 a n (tableM (safeStep num) a n))=O
  cases num <;> simp only [safeStep,Bool.false_eq_true,ite_false,ite_true,safeNumStepPR,safeSetStepPR,lePRModel,tagValue,constE,te,le] <;> rfl

theorem safeImp (num : Bool) (x t p q : M) :
    safeM num x t (codeTwoM 3 p q)=if safeM num x t p=Z then Z else safeM num x t q := by
  let n:=codeTwoM 3 p q
  let a:=pairN x t
  let s:=safeStep num
  rw [safeUnfold]
  have te:F n=lit 3:=fstPair _ _
  have ne:¬(lit 3:M)≤ₚlit 2:=fun h=>notLT _ h
  have eq:eval s (environment3 a n (tableM s a n))=eval (andPR (back childL) (back childR)) (environment3 a n (tableM s a n)):=by
    change eval (safeStep num) _=_
    cases num <;> simp only [safeStep,Bool.false_eq_true,ite_false,ite_true,safeNumStepPR,safeSetStepPR,lePRModel,tagValue,constE,te,ne,isTagValue]
  rw [eq,andPRModel,backTwoLeft s a 3 (by decide) p q,backTwoRight s a 3 (by decide) p q]
  rw [←safeCourse,←safeCourse]

theorem safeNeg (num : Bool) (x t p : M) :
    safeM num x t (codeOneM 4 p)=safeM num x t p := by
  let n:=codeOneM 4 p
  let a:=pairN x t
  let s:=safeStep num
  rw [safeUnfold]
  have te:F n=lit 4:=fstPair _ _
  have ne:¬(lit 4:M)≤ₚlit 2:=fun h=>notLT _ (leTrans (show (lit 2:M)<ₚlit 4 from leStep _) h)
  have eq:eval s (environment3 a n (tableM s a n))=eval (back body) (environment3 a n (tableM s a n)):=by
    change eval (safeStep num) _=_
    cases num <;> simp only [safeStep,Bool.false_eq_true,ite_false,ite_true,safeNumStepPR,safeSetStepPR,lePRModel,tagValue,constE,te,ne,isTagValue,tagNe 4 3 (by decide)]
  rw [eq,backOne s a 4 (by decide) p,←safeCourse]

theorem subFormImp (num : Bool) (x t p q : M) :
    subFormM num x t (codeTwoM 3 p q)=codeTwoM 3 (subFormM num x t p) (subFormM num x t q) := by
  let n:=codeTwoM 3 p q
  let a:=pairN x t
  let s:=subStep num
  rw [subFormUnfold]
  have te:F n=lit 3:=fstPair _ _
  have ne:¬(lit 3:M)≤ₚlit 2:=fun h=>notLT _ h
  have eq:eval s (environment3 a n (tableM s a n))=
    eval (Aperture.Code.pair (constant 3) (Aperture.Code.pair (back childL) (back childR))) (environment3 a n (tableM s a n)):=by
    change eval (subStep num) _=_
    cases num <;> simp only [subStep,Bool.false_eq_true,ite_false,ite_true,sub0StepPR,sub1StepPR,lePRModel,tagValue,constE,te,ne,isTagValue]
  rw [eq,pairE,pairE,constE,backTwoLeft s a 3 (by decide) p q,backTwoRight s a 3 (by decide) p q,←subFormCourse,←subFormCourse]
  rfl

theorem subFormNeg (num : Bool) (x t p : M) :
    subFormM num x t (codeOneM 4 p)=codeOneM 4 (subFormM num x t p) := by
  let n:=codeOneM 4 p
  let a:=pairN x t
  let s:=subStep num
  rw [subFormUnfold]
  have te:F n=lit 4:=fstPair _ _
  have ne:¬(lit 4:M)≤ₚlit 2:=fun h=>notLT _ (leTrans (show (lit 2:M)<ₚlit 4 from leStep _) h)
  have eq:eval s (environment3 a n (tableM s a n))=
    eval (Aperture.Code.pair (constant 4) (back body)) (environment3 a n (tableM s a n)):=by
    change eval (subStep num) _=_
    cases num <;> simp only [subStep,Bool.false_eq_true,ite_false,ite_true,sub0StepPR,sub1StepPR,lePRModel,tagValue,constE,te,ne,isTagValue,tagNe 4 3 (by decide)]
  rw [eq,pairE,constE,backOne s a 4 (by decide) p,←subFormCourse]
  rfl

theorem safeAll (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (x t X p : M) :
    safeM num x t (codeTwoM tag X p)=
      if (num=true∧tag=5∨num=false∧tag=6) then
        if X=x then O else if num=true then
          (if occursM X t=Z then safeM num x t p else Z)
        else if X=t then Z else safeM num x t p
      else safeM num x t p := by
  let n:=codeTwoM tag X p
  let a:=pairN x t
  let s:=safeStep num
  let C:=environment3 a n (tableM s a n)
  have te:F n=lit tag:=fstPair _ _
  have be:G n=pairN X p:=sndPair _ _
  have lt:(lit 2:M)<ₚlit tag:=by rcases ht with rfl|rfl;exact leTrans (leStep _) (leStep _);exact leTrans (leStep _) (leTrans (leStep _) (leStep _))
  have ne:¬(lit tag:M)≤ₚlit 2:=fun h=>notLT _ (leTrans lt h)
  have prL:eval parameterL C=x:=by
    rw [parameterL,oneE,Equations.proj];change F a=x;exact fstPair _ _
  have prR:eval parameterR C=t:=by
    rw [parameterR,oneE,Equations.proj];change G a=t;exact sndPair _ _
  have xl:eval childL C=X:=by change eval childL (environment3 a n (tableM s a n))=X;rw [leftValue,be,fstPair]
  have bk:eval (back childR) C=safeM num x t p:=by rw [safeCourse];exact backTwoRight s a tag (by omega) X p
  rw [safeUnfold]
  change eval s C=_
  cases num <;> rcases ht with rfl|rfl
  · change eval safeSetStepPR (environment3 a n (tableM s a n))=_
    simp only [safeSetStepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 5 3 (by decide),tagNe 5 4 (by decide),ite_true]
    exact bk
  · change eval safeSetStepPR (environment3 a n (tableM s a n))=_
    simp only [safeSetStepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 6 3 (by decide),tagNe 6 4 (by decide),tagNe 6 5 (by decide),ite_true]
    change eval (eqIf childL parameterL (constant 1) (eqIf childL parameterR .zero (back childR))) C=_
    rw [eqIfE',eqIfE',xl,prL,prR,constE,Equations.zero,bk]
    rfl
  · change eval safeNumStepPR (environment3 a n (tableM s a n))=_
    simp only [safeNumStepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 5 3 (by decide),tagNe 5 4 (by decide),ite_true]
    change eval (eqIf childL parameterL (constant 1) (andPR (boolNot (two termOccursLiteral childL parameterR)) (back childR))) C=_
    rw [eqIfE',xl,prL,constE,andPRModel,boolNot,chooseE,twoE,xl,prR,constE,Equations.zero,condModel,bk]
    change (if X=x then O else if (if occursM X t=Z then O else Z)=Z then Z else safeM true x t p)=_
    by_cases e:X=x <;> by_cases ho:occursM X t=Z <;> simp [e,ho,O,Equations.nz]
  · change eval safeNumStepPR (environment3 a n (tableM s a n))=_
    simp only [safeNumStepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 6 3 (by decide),tagNe 6 4 (by decide),tagNe 6 5 (by decide),ite_true]
    exact bk

theorem subFormAll (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (x t X p : M) :
    subFormM num x t (codeTwoM tag X p)=
      codeTwoM tag X (if (num=true∧tag=5∨num=false∧tag=6)∧X=x then p else subFormM num x t p) := by
  let n:=codeTwoM tag X p
  let a:=pairN x t
  let s:=subStep num
  let C:=environment3 a n (tableM s a n)
  have te:F n=lit tag:=fstPair _ _
  have be:G n=pairN X p:=sndPair _ _
  have lt:(lit 2:M)<ₚlit tag:=by rcases ht with rfl|rfl;exact leTrans (leStep _) (leStep _);exact leTrans (leStep _) (leTrans (leStep _) (leStep _))
  have ne:¬(lit tag:M)≤ₚlit 2:=fun h=>notLT _ (leTrans lt h)
  have prL:eval parameterL C=x:=by
    rw [parameterL,oneE,Equations.proj];change F a=x;exact fstPair _ _
  have xl:eval childL C=X:=by change eval childL (environment3 a n (tableM s a n))=X;rw [leftValue,be,fstPair]
  have xr:eval childR C=p:=by change eval childR (environment3 a n (tableM s a n))=p;rw [rightValue,be,sndPair]
  have bk:eval (back childR) C=subFormM num x t p:=by rw [subFormCourse];exact backTwoRight s a tag (by omega) X p
  rw [subFormUnfold]
  change eval s C=_
  cases num <;> rcases ht with rfl|rfl
  · change eval sub1StepPR (environment3 a n (tableM s a n))=_
    simp only [sub1StepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 5 3 (by decide),tagNe 5 4 (by decide),ite_true]
    change eval (Aperture.Code.pair Literal.tag (Aperture.Code.pair childL (back childR))) C=_
    rw [pairE,pairE,tagValue,te,xl,bk];simp [codeTwoM]
  · change eval sub1StepPR (environment3 a n (tableM s a n))=_
    simp only [sub1StepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 6 3 (by decide),tagNe 6 4 (by decide),tagNe 6 5 (by decide),ite_true]
    change eval (Aperture.Code.pair Literal.tag (Aperture.Code.pair childL (eqIf childL parameterL childR (back childR)))) C=_
    rw [pairE,pairE,tagValue,te,eqIfE',xl,prL,xr,bk];simp [codeTwoM]
  · change eval sub0StepPR (environment3 a n (tableM s a n))=_
    simp only [sub0StepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 5 3 (by decide),tagNe 5 4 (by decide),ite_true]
    change eval (Aperture.Code.pair Literal.tag (Aperture.Code.pair childL (eqIf childL parameterL childR (back childR)))) C=_
    rw [pairE,pairE,tagValue,te,eqIfE',xl,prL,xr,bk];simp [codeTwoM]
  · change eval sub0StepPR (environment3 a n (tableM s a n))=_
    simp only [sub0StepPR,lePRModel,tagValue,constE,te,ne,ite_false,isTagValue,tagNe 6 3 (by decide),tagNe 6 4 (by decide),tagNe 6 5 (by decide),ite_true]
    change eval (Aperture.Code.pair Literal.tag (Aperture.Code.pair childL (back childR))) C=_
    rw [pairE,pairE,tagValue,te,xl,bk];simp [codeTwoM]

theorem subFormAtomic (num : Bool) (tag : Nat) (ht:tag=0∨tag=1) (x t p q : M) :
    subFormM num x t (codeTwoM tag p q)=
      if num=true then codeTwoM tag (subTermM x t p) (subTermM x t q) else codeTwoM tag p q := by
  let n:=codeTwoM tag p q
  let a:=pairN x t
  let s:=subStep num
  let C:=environment3 a n (tableM s a n)
  have te:F n=lit tag:=fstPair _ _
  have be:G n=pairN p q:=sndPair _ _
  have le:(lit tag:M)≤ₚlit 2:=by rcases ht with rfl|rfl;exact leZ _;exact leStep _
  have ne:(lit tag:M)≠lit 2:=by rcases ht with rfl|rfl;exact tagNe 0 2 (by decide);exact tagNe 1 2 (by decide)
  have pl:eval childL C=p:=by change eval childL (environment3 a n (tableM s a n))=p;rw [leftValue,be,fstPair]
  have qr:eval childR C=q:=by change eval childR (environment3 a n (tableM s a n))=q;rw [rightValue,be,sndPair]
  rw [subFormUnfold]
  change eval s C=_
  cases num
  · change eval sub1StepPR (environment3 a n (tableM s a n))=_
    simp only [sub1StepPR,lePRModel,tagValue,constE,te,le,ite_true,pairE,isTagValue,ne,ite_false]
    change pairN (lit tag) (pairN (eval childL C) (eval childR C))=_
    rw [pl,qr];rfl
  · change eval sub0StepPR (environment3 a n (tableM s a n))=_
    simp only [sub0StepPR,lePRModel,tagValue,constE,te,le,ite_true,pairE,isTagValue,ne,ite_false,twoE,Equations.proj]
    change pairN (lit tag) (pairN (at2 termSubLiteral a (eval childL C)) (at2 termSubLiteral a (eval childR C)))=_
    rw [pl,qr];rfl

theorem subFormMem (num : Bool) (x t p X : M) :
    subFormM num x t (codeTwoM 2 p X)=
      if num=true then codeTwoM 2 (subTermM x t p) X else codeTwoM 2 p (if X=x then t else X) := by
  let n:=codeTwoM 2 p X
  let a:=pairN x t
  let s:=subStep num
  let C:=environment3 a n (tableM s a n)
  have te:F n=lit 2:=fstPair _ _
  have be:G n=pairN p X:=sndPair _ _
  have pl:eval childL C=p:=by change eval childL (environment3 a n (tableM s a n))=p;rw [leftValue,be,fstPair]
  have xr:eval childR C=X:=by change eval childR (environment3 a n (tableM s a n))=X;rw [rightValue,be,sndPair]
  have prL:eval parameterL C=x:=by rw [parameterL,oneE,Equations.proj];change F a=x;exact fstPair _ _
  have prR:eval parameterR C=t:=by rw [parameterR,oneE,Equations.proj];change G a=t;exact sndPair _ _
  rw [subFormUnfold]
  change eval s C=_
  cases num
  · change eval sub1StepPR (environment3 a n (tableM s a n))=_
    simp only [sub1StepPR,lePRModel,tagValue,constE,te,show (lit 2:M)≤ₚlit 2 from leR _,ite_true,pairE,isTagValue,eqIfE']
    change pairN (lit 2) (pairN (eval childL C) (if eval childR C=eval parameterL C then eval parameterR C else eval childR C))=_
    rw [pl,xr,prL,prR];rfl
  · change eval sub0StepPR (environment3 a n (tableM s a n))=_
    simp only [sub0StepPR,lePRModel,tagValue,constE,te,show (lit 2:M)≤ₚlit 2 from leR _,ite_true,pairE,isTagValue,twoE,Equations.proj]
    change pairN (lit 2) (pairN (at2 termSubLiteral a (eval childL C)) (eval childR C))=_
    rw [pl,xr];rfl

#print axioms subFormAtomic
#print axioms subFormMem
#print axioms safeAll
#print axioms subFormAll
#print axioms safeImp
#print axioms safeNeg
#print axioms subFormImp
#print axioms subFormNeg
end L2Logic.CodedOmega.Literal.ModelArithmetic
