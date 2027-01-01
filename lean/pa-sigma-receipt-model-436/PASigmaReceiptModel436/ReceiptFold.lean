import PASigmaReceiptModel436.ReceiptShape
import PRALogic.ModelAutomation.ParametricRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- Four local compiler operations, acting on the original receipt code
and a caller-supplied numerical parameter. Recursive outputs are actual
course-of-values entries at the original prior receipt addresses. -/
structure ReceiptFold where
  atom : PR 2
  binary : PR 4
  existential : PR 3
  universal : PR 3

def ReceiptFold.step (A:ReceiptFold):PR 3 :=
  let r:=pI
  let p:=pParam
  let k:=one (tag I) r
  let w:=one (payload I) r
  let a:=one first w
  let b:=one second w
  let exChild:=one second b
  let allChild:=one first exChild
  let args4 (a b c d:PR 3):Fin 4→PR 3:=Fin.cases a (Fin.cases b (Fin.cases c (fun _=>d)))
  let bin := PR.comp A.binary (args4 r p (pLook a) (pLook b))
  let ex := PR.comp A.existential (Fin.cases r (Fin.cases p (fun _=>pLook exChild)))
  let all := PR.comp A.universal (Fin.cases r (Fin.cases p (fun _=>pLook allChild)))
  eqIf k (constant 6) ex (eqIf k (constant 7) all (eqIf k (constant 4) bin (eqIf k (constant 5) bin (two A.atom r p))))
def ReceiptFold.run (A:ReceiptFold):PR 2 := paramCoursePR A.step
abbrev foldV (A:ReceiptFold)(r p:M) := at2 A.run r p

/-- Exact left and right child numerical readback of an accepted binary
constructor. No alternative syntax tree is consulted. -/
theorem foldBinExact (A:ReceiptFold)(r p a b:M)(d:Bool)
    (tagEq:at1 (tag I) r=lit (if d then 5 else 4)) (payloadEq:at1 (payload I) r=pairN a b)
    (ha:a<ₚ r)(hb:b<ₚ r) :
    foldV A r p=eval A.binary (push r (push p (push (foldV A a p) (push (foldV A b p) Fin.elim0)))) := by
  rw [foldV,ReceiptFold.run,paramCourseExact]
  change eval A.step (pRow A.step r p)=_
  let v:=pRow A.step r p
  have ke : eval (one (tag I) pI) v=lit (if d then 5 else 4) := by rw [oneE,rowI];exact tagEq
  have we : eval (one (payload I) pI) v=pairN a b := by rw [oneE,rowI];exact payloadEq
  have ae : eval (one first (one (payload I) pI)) v=a := by rw [oneE,we,fE,fstPair]
  have be : eval (one second (one (payload I) pI)) v=b := by rw [oneE,we,gE,sndPair]
  have av : eval (pLook (one first (one (payload I) pI))) v=foldV A a p := by
    change eval (pLook (one first (one (payload I) pI))) (pRow A.step r p)=_;rw [paramPrior A.step r p _ (by change eval (one first (one (payload I) pI)) v<ₚ r;rw [ae];exact ha),show eval (one first (one (payload I) pI)) (pRow A.step r p)=a from ae];rfl
  have bv : eval (pLook (one second (one (payload I) pI))) v=foldV A b p := by
    change eval (pLook (one second (one (payload I) pI))) (pRow A.step r p)=_;rw [paramPrior A.step r p _ (by change eval (one second (one (payload I) pI)) v<ₚ r;rw [be];exact hb),show eval (one second (one (payload I) pI)) (pRow A.step r p)=b from be];rfl
  change eval (ReceiptFold.step A) v=_
  unfold ReceiptFold.step
  cases d <;> simp only [eqIfE',ke,constE,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,
    show ¬(lit 4:M)=lit 6 from fun h=>by have := litInjective 4 6 h;contradiction,
    show ¬(lit 4:M)=lit 7 from fun h=>by have := litInjective 4 7 h;contradiction,
    show ¬(lit 5:M)=lit 6 from fun h=>by have := litInjective 5 6 h;contradiction,
    show ¬(lit 5:M)=lit 7 from fun h=>by have := litInjective 5 7 h;contradiction,
    show ¬(lit 5:M)=lit 4 from fun h=>by have := litInjective 5 4 h;contradiction,Equations.comp]
  all_goals
    congr 1
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.cases ?_ (fun e=>e.elim0) z) l) k) j <;>
      simp only [Fin.cases_zero,Fin.cases_succ,av,bv,v,rowI,rowParam] <;> rfl

/-- Exact atom operation, determined solely by the literal receipt tag. -/
theorem foldAtomExact (A:ReceiptFold)(r p:M)(l n:Bool)
    (tagEq:at1 (tag I) r=lit (atomTag l n)) : foldV A r p=at2 A.atom r p := by
  rw [foldV,ReceiptFold.run,paramCourseExact]
  change eval A.step (pRow A.step r p)=_
  let v:=pRow A.step r p
  have ke : eval (one (tag I) pI) v=lit (atomTag l n) := by rw [oneE,rowI];exact tagEq
  change eval A.step v=_
  unfold ReceiptFold.step
  have nz (j:Nat)(h:atomTag l n≠j): (lit (atomTag l n):M)≠lit j := fun e=>h (litInjective _ _ e)
  rw [eqIfE',ke,constE,ite_eq_right (nz 6 (by cases l <;> cases n <;> decide))]
  rw [eqIfE',ke,constE,ite_eq_right (nz 7 (by cases l <;> cases n <;> decide))]
  rw [eqIfE',ke,constE,ite_eq_right (nz 4 (by cases l <;> cases n <;> decide))]
  rw [eqIfE',ke,constE,ite_eq_right (nz 5 (by cases l <;> cases n <;> decide))]
  rw [twoE,rowI,rowParam]

/-- Model-exact binder recursion over the original payload's syntax child. -/
theorem foldExExact (A:ReceiptFold)(r p x z a:M)
    (tagEq:at1 (tag I) r=lit 6) (payloadEq:at1 (payload I) r=pairN x (pairN z a))
    (ha:a<ₚ r) : foldV A r p=eval A.existential (push r (push p (push (foldV A a p) Fin.elim0))) := by
  rw [foldV,ReceiptFold.run,paramCourseExact]
  change eval A.step (pRow A.step r p)=_
  let v:=pRow A.step r p
  have ke : eval (one (tag I) pI) v=lit 6 := by rw [oneE,rowI];exact tagEq
  have we : eval (one (payload I) pI) v=pairN x (pairN z a) := by rw [oneE,rowI];exact payloadEq
  let child:=one second (one second (one (payload I) pI))
  have ce : eval child v=a := by unfold child;rw [oneE,oneE,we];simp only [gE,sndPair]
  have cv : eval (pLook child) v=foldV A a p := by
    change eval (pLook child) (pRow A.step r p)=_
    rw [paramPrior A.step r p _ (by change eval child v<ₚ r;rw [ce];exact ha),show eval child (pRow A.step r p)=a from ce]
    rfl
  dsimp only [child] at cv
  change eval A.step v=_
  unfold ReceiptFold.step
  simp only [eqIfE',ke,constE,ite_true,Equations.comp]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun e=>e.elim0) l) k) j <;>
    simp only [Fin.cases_zero,Fin.cases_succ,v,rowI,rowParam,child,cv] <;> rfl

theorem foldAllExact (A:ReceiptFold)(r p x z a rows:M)
    (tagEq:at1 (tag I) r=lit 7) (payloadEq:at1 (payload I) r=pairN x (pairN z (pairN a rows)))
    (ha:a<ₚ r) : foldV A r p=eval A.universal (push r (push p (push (foldV A a p) Fin.elim0))) := by
  rw [foldV,ReceiptFold.run,paramCourseExact]
  change eval A.step (pRow A.step r p)=_
  let v:=pRow A.step r p
  have ke : eval (one (tag I) pI) v=lit 7 := by rw [oneE,rowI];exact tagEq
  have we : eval (one (payload I) pI) v=pairN x (pairN z (pairN a rows)) := by rw [oneE,rowI];exact payloadEq
  let child:=one first (one second (one second (one (payload I) pI)))
  have ce : eval child v=a := by unfold child;rw [oneE,oneE,oneE,we];simp only [gE,sndPair,fE,fstPair]
  have cv : eval (pLook child) v=foldV A a p := by
    change eval (pLook child) (pRow A.step r p)=_
    rw [paramPrior A.step r p _ (by change eval child v<ₚ r;rw [ce];exact ha),show eval child (pRow A.step r p)=a from ce]
    rfl
  dsimp only [child] at cv
  change eval A.step v=_
  unfold ReceiptFold.step
  simp only [eqIfE',ke,constE,ite_true,ite_false,
    show ¬(lit 7:M)=lit 6 from fun h=>by have :=litInjective 7 6 h;contradiction,Equations.comp]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun e=>e.elim0) l) k) j <;>
    simp only [Fin.cases_zero,Fin.cases_succ,v,rowI,rowParam,child,cv] <;> rfl

#print axioms foldExExact
#print axioms foldAllExact
#print axioms foldBinExact
#print axioms foldAtomExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
