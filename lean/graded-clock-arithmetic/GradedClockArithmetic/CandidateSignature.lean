import GradedClockArithmetic.CandidateFormula

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.Graded.ArrowFloor.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Candidate
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def prF {n:Nat}(p:PR n):PR n:=Aperture.Code.one first p
def prG {n:Nat}(p:PR n):PR n:=Aperture.Code.one second p
def prCons {n:Nat}(a b:PR n):PR n:=inc (pair a b)
def prPut {n:Nat}(t:Nat)(u k:PR n):PR n:=prCons (pair (constant t) u) k
def prEntry {n:Nat}(w i:PR n):PR n:=Aperture.Code.hd (two (iterate tails) i w)
def eqF {n:Nat}(x y:PR n):Relation n:=.check (eqIf x y (constant 1) (constant 0))
def ltF {n:Nat}(x y:PR n):Relation n:=.check (ltIf x y (constant 1) (constant 0))

def literalSignature (r : Relation 2):Candidate.Signature where
  atom:=eqF (prG (.proj 0)) (prCons (constant 0) (pair (constant 0) (.proj 1)))
  pool:=.ex (.and (ltF (.proj 0) (prF (.proj 1)))
    (eqF (prEntry (prG (.proj 1)) (.proj 0)) (.proj 2)))
  run:=r
  endM:=eqF (prF (prF (.proj 0))) (constant 1)
  gateM:=.and (eqF (prF (prF (.proj 0))) (constant 2)) (eqF (prG (prF (.proj 0))) (.proj 1))
  call:=prPut 3 (.proj 0) (.proj 1)
  ask:=prPut 10 (.proj 0) (.proj 1)
  build:=prPut 1 (pair (.proj 0) (.proj 1)) (.proj 2)
  loop:=prPut 8 (pair (.proj 0) (.proj 1)) (.proj 2)

theorem prFE {n:Nat}(p:PR n)(xs:Fin n→M):eval (prF p) xs=F (eval p xs):=by rw [prF,oneE];rfl
theorem prGE {n:Nat}(p:PR n)(xs:Fin n→M):eval (prG p) xs=G (eval p xs):=by rw [prG,oneE];rfl
theorem prConsE {n:Nat}(p q:PR n)(xs:Fin n→M):eval (prCons p q) xs=consN (eval p xs) (eval q xs):=by
  rw [prCons,incE,pairE];rfl
theorem prPutE {n:Nat}(t:Nat)(p q:PR n)(xs:Fin n→M):eval (prPut t p q) xs=put t (eval p xs) (eval q xs):=by
  rw [prPut,prConsE,pairE,constE];rfl
theorem prEntryE {n:Nat}(p q:PR n)(xs:Fin n→M):eval (prEntry p q) xs=getAt (eval p xs) (eval q xs):=by
  rw [prEntry,headE,twoE];rfl

theorem eqModel (B:Nat→M→Prop){n:Nat}(x y:PR n)(xs:Fin n→M):
    modelHolds B (eqF x y) xs↔eval x xs=eval y xs:=by
  change eval (eqIf x y (constant 1) (constant 0)) xs=O↔_
  rw [eqvE,constE,constE]
  by_cases h:eval x xs=eval y xs
  · rw [eqvHit _ _ h]; exact ⟨fun _=>h,fun _=>rfl⟩
  · rw [eqvMiss _ _ h]; exact ⟨fun e=>(Equations.nz _ e.symm).elim,fun e=>(h e).elim⟩

theorem ltModel (B:Nat→M→Prop){n:Nat}(x y:PR n)(xs:Fin n→M):
    modelHolds B (ltF x y) xs↔eval x xs<ₚ eval y xs:=by
  change eval (ltIf x y (constant 1) (constant 0)) xs=O↔_
  rw [lessE,constE,constE]
  rcases leOrLt (eval y xs) (eval x xs) with h|h
  · rw [large h]
    exact ⟨fun e=>(Equations.nz _ e.symm).elim,fun q=> (notLT _ (leTrans q h)).elim⟩
  · rw [small h]
    exact ⟨fun _=>h,fun _=>rfl⟩

def runFormula (B:Nat→M→Prop)(r:Relation 2)(x k:M):Prop:=modelHolds B r (args2 x k)

set_option linter.unusedSimpArgs false in
theorem matchesLiteral (B:Nat→M→Prop)(r:Relation 2):
    Matches (literalSignature r) (modelOps (runFormula B r)) B:=by
  constructor
  · intro f u
    simp only [literalSignature,eqModel,prGE,prConsE,pairE,constE,Equations.proj,modelOps,modelAtom]
    rfl
  · intro l y
    simp only [literalSignature,modelEx,modelAnd,ltModel,eqModel,prFE,prGE,prEntryE,Equations.proj,modelOps,modelPool]
    rfl
  · intro x k; rfl
  · intro u
    simp only [literalSignature,eqModel,prFE,constE,Equations.proj,modelOps,tag]
  · intro u f
    simp only [literalSignature,modelAnd,eqModel,prFE,prGE,constE,Equations.proj,modelOps,tag,args]
    rfl
  · intro f k
    simp only [literalSignature,prPutE,Equations.proj,modelOps,modelPush]
    rfl
  · intro f k
    simp only [literalSignature,prPutE,Equations.proj,modelOps,modelPush]
    rfl
  · intro n l k
    simp only [literalSignature,prPutE,pairE,Equations.proj,modelOps,modelPush]
    rfl
  · intro n f k
    simp only [literalSignature,prPutE,pairE,Equations.proj,modelOps,modelPush]
    rfl

/-- Numerical closure at launch in every arithmetic model with the
ordinary first-order induction schema for the chosen predicate assignment.
The state test itself is an actual finite arithmetic relation. -/
theorem arithmeticLaunch (B:Nat→M→Prop)(r:Relation 2)(d:Nat)
    (I:ArithmeticInduction B)(C:Closed (runFormula B r) d):
    runFormula B r Arithmetic.dot (put 0 Z Z):=by
  have laws:=localModel C
  have inds:=fromArithmeticInduction (matchesLiteral B r) rfl (fun _=>rfl) I d
  exact Candidate.launch laws inds Z

#print axioms matchesLiteral
#print axioms arithmeticLaunch
end Aperture.Graded.ArrowFloor.Model
