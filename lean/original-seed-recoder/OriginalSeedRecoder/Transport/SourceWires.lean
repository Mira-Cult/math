import OriginalSeedRecoder.Transport.SourceAlgebra

/-! Literal wire algebra, including the two simultaneous membership roots. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

def dblWN (x : M) := noWire (noWire x)
def andWN (x y : M) := noWire (arrN x (noWire y))
def orWN (x y : M) := arrN (noWire x) (arrN (noWire y) blankN)
def bothWN (x y : M) := andWN (arrN x y) (arrN y x)
def quantWN (s x : M) := cond s (arrN blankN x) (boxN x)
def expandN (s x y z : M) := boxN (arrN (quantWN s (bothWN x y)) (dblWN z))
def basisN (s x : M) :=
  PRA.run Walk.grow s (pairN Z (pairN x (pairN (dblWN x) (dblWN blankN))))
def rootMN (s x : M) := F (G (G (basisN s x)))
def rootBN (s x : M) := G (G (G (basisN s x)))
def memberWN (s x y : M) :=
  cond s (dblWN y) (expandN (P s) (rootMN (P s) x) (rootBN (P s) x) y)
def equalWN (s x y : M) :=
  cond s blankN (quantWN (P s) (bothWN (rootMN (P s) x) (rootMN (P s) y)))
def specWireN (v s x : M) :=
  quantWN s (bothWN (memberWN s blankN (hitWN v (S s))) (markN v Z Z x))
def unboxWireN (v s x : M) :=
  arrN (equalWN s blankN (hitWN v s)) (dblWN (markN v s Z x))

variable (v s x y z : E) (r : Fin 1 → M)
@[pra_eval] theorem evdoubleW :
    eval (Walk.doubleW x) r = dblWN (eval x r) := by
  simp only [Walk.doubleW,dblWN,pra_eval] <;> rfl
@[pra_eval] theorem evandW :
    eval (Walk.andW x y) r = andWN (eval x r) (eval y r) := by
  simp only [Walk.andW,andWN,pra_eval] <;> rfl
@[pra_eval] theorem evorW :
    eval (Walk.orW x y) r = orWN (eval x r) (eval y r) := by
  simp only [Walk.orW,orWN,pra_eval] <;> rfl
@[pra_eval] theorem evbothW :
    eval (Walk.bothW x y) r = bothWN (eval x r) (eval y r) := by
  simp only [Walk.bothW,bothWN,pra_eval] <;> rfl
@[pra_eval] theorem evquantW :
    eval (Walk.quantW s x) r = quantWN (eval s r) (eval x r) := by
  simp only [Walk.quantW,quantWN,pra_eval] <;> rfl
@[pra_eval] theorem evexpand :
    eval (Walk.expand s x y z) r = expandN (eval s r) (eval x r) (eval y r) (eval z r) := by
  simp only [Walk.expand,expandN,pra_eval] <;> rfl
@[pra_eval] theorem evbasis :
    eval (Walk.basis s x) r = basisN (eval s r) (eval x r) := by
  simp only [Walk.basis,basisN,pra_eval] <;> rfl
@[pra_eval] theorem evrootM :
    eval (Walk.rootM s x) r = rootMN (eval s r) (eval x r) := by
  simp only [Walk.rootM,rootMN,pra_eval] <;> rfl
@[pra_eval] theorem evrootB :
    eval (Walk.rootB s x) r = rootBN (eval s r) (eval x r) := by
  simp only [Walk.rootB,rootBN,pra_eval] <;> rfl
@[pra_eval] theorem evmemberW :
    eval (Walk.memberW s x y) r = memberWN (eval s r) (eval x r) (eval y r) := by
  simp only [Walk.memberW,memberWN,pra_eval] <;> rfl
@[pra_eval] theorem evequalW :
    eval (Walk.equalW s x y) r = equalWN (eval s r) (eval x r) (eval y r) := by
  simp only [Walk.equalW,equalWN,pra_eval] <;> rfl
@[pra_eval] theorem evspecWire :
    eval (Walk.specWire v s x) r = specWireN (eval v r) (eval s r) (eval x r) := by
  simp only [Walk.specWire,specWireN,pra_eval] <;> rfl
@[pra_eval] theorem evunboxWire :
    eval (Walk.unboxWire v s x) r = unboxWireN (eval v r) (eval s r) (eval x r) := by
  simp only [Walk.unboxWire,unboxWireN,pra_eval] <;> rfl

#print axioms evspecWire
#print axioms evunboxWire
end Aperture.PRA.Finite.Expr.Plain
