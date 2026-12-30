import OriginalSeedRecoder.Transport.PrinterSize

/-! Auxiliary structural fold computing (number of calls and returns,
    result). This fold is a proof device; the compiler remains the
    original bounded stack machine, including at nonstandard inputs. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqvE lessE)
def leftArg (K : Kit) := pair (left (right (right (left arg)))) (via (transfer K.first) arg)
def rightArg (K : Kit) := pair (right (right (right (left arg)))) (via (transfer K.second) arg)
def closeP (K : Kit) (i x y : E) := via (finish K) (pair i (pair x y))
def emptyP (K : Kit) (i : E) := pair .zero (closeP K i .zero .zero)

def total (K : Kit) : Fold where
  rank := rankP
  base := emptyP K arg
  left := leftArg K
  right := rightArg K
  combine :=
    let i := left arg
    let tag := left (left i)
    let a := left (right arg)
    let b := right (right arg)
    let t := inc (inc (left a))
    let s := inc (inc (left b))
    let oneResult := pair t (closeP K i (right a) .zero)
    let twoResult := pair (add t s) (closeP K i (right a) (right b))
    let rest := emptyP K i
    ltIf tag (constant 3) rest (ltIf tag (constant 24) (Walk.binary tag twoResult oneResult) rest)

variable (K : Kit)
def totalN (i : M) := at1 (total K).term i
def timeN (i : M) := F (totalN K i)
def answer (i : M) := G (totalN K i)

theorem leftAt (i : M) : at1 (total K).left i = childA K i := by
  unfold at1 total leftArg
  simp only [pra_eval];rfl
theorem rightAt (i : M) : at1 (total K).right i = childB K i := by
  unfold at1 total rightArg
  simp only [pra_eval];rfl

theorem ready : (total K).Good M := by
  intro i h
  have t : tagN i ≠ Z := by
    change at1 rankP i ≠ Z at h
    rw [rankAt,rankN] at h
    intro e;rw [e,condZ] at h
    exact h rfl
  rw [leftAt,rightAt]
  simp only [Fold.weight,show (total K).rank = rankP from rfl,rankAt]
  exact drops K i t

def joinedN (i x y : M) :=
  let a := S (S (F x))
  let b := S (S (F y))
  branch (tagN i) (pairN Z (combine K i Z Z)) (twice (tagN i)
    (pairN (a ⊕ₚ b) (combine K i (G x) (G y)))
    (pairN a (combine K i (G x) Z)))

theorem mergeEq (i x y : M) :
    (total K).toBinary.merge i x y = joinedN K i x y := by
  unfold Binary.merge at1 total emptyP closeP Walk.binary
  simp only [pra_eval,eqvE,lessE,joinedN]
  rfl

theorem totalStep (i : M) :
    totalN K i = joinedN K i (totalN K (childA K i)) (totalN K (childB K i)) := by
  by_cases h : tagN i = Z
  · have u : (total K).weight i = Z := by
      change at1 rankP i = Z
      rw [rankAt,rankN,h,condZ]
    rw [totalN,Fold.leaf _ u,joinedN,h,zeroTag]
    change at1 (emptyP K arg) i = _
    unfold at1 emptyP closeP
    simp only [pra_eval];rfl
  · have u : (total K).weight i ≠ Z := by
      change at1 rankP i ≠ Z
      rw [rankAt,rankN,condNZ h]
      intro e;exact h (by rw [tagN,e,fstZ])
    rw [totalN,Fold.node _ (ready K) u,leftAt,rightAt,mergeEq];rfl

theorem skipEq {i : M} (h : Rule0 (tagN i)) : totalN K i = pairN Z (combine K i Z Z) := by
  rw [totalStep,joinedN,h]

theorem singleEq {i : M} (t : More (tagN i)) (u : One (tagN i)) :
    totalN K i = pairN (S (S (timeN K (childA K i)))) (combine K i (answer K (childA K i)) Z) := by
  rw [totalStep,joinedN,t,u];rfl

theorem doubleEq {i : M} (t : More (tagN i)) (u : Two (tagN i)) :
    totalN K i = pairN (S (S (timeN K (childA K i))) ⊕ₚ S (S (timeN K (childB K i))))
      (combine K i (answer K (childA K i)) (answer K (childB K i))) := by
  rw [totalStep,joinedN,t,u];rfl

#print axioms totalStep
end Aperture.PRA.Finite.Printer