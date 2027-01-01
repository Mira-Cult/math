import LeanToPRA.Representation
import PRALogic.ModelAutomation.PackedArithmetic

/-! A represented source operation has both its exact standard graph
and model-uniform target readback. The source type and representation
key are generic; Nat is just the first concrete dictionary. -/
set_option autoImplicit false
namespace LeanToPRA
open Aperture.PRA Aperture.Bridge Aperture.Code

structure ModelOperation {Key Source : Type} (r : PRARepresentation Key Source)
    (n : Nat) (host : (Fin n → Source) → Source) where
  program : PR n
  read : ∀ (M : Type) [Ops M], (Fin n → M) → M
  exactProgram : ∀ (M : Type) [Ops M] [Model M] (v : Fin n → M), read M v=eval program v
  exactStandard : ∀ v : Fin n → Source,
    read Nat (fun i=>r.toRepresentation.encode (v i))=r.toRepresentation.encode (host v)

namespace NatOperations

def addition : ModelOperation naturalRepresentation 2 (fun v=>v 0+v 1) where
  program := add (.proj 0) (.proj 1)
  read := fun M _ v=>plusM (v 0) (v 1)
  exactProgram := by intro M _ _ v; rw [addE,Equations.proj,Equations.proj]
  exactStandard := by
    intro v
    change test plus (v 1) (v 0)=_
    exact runPlus _ _

def subtraction : ModelOperation naturalRepresentation 2 (fun v=>v 0-v 1) where
  program := sub (.proj 0) (.proj 1)
  read := fun M _ v=>subM (v 0) (v 1)
  exactProgram := by intro M _ _ v; rw [subE,Equations.proj,Equations.proj]
  exactStandard := by
    intro v
    change test minus (v 1) (v 0)=_
    exact runMinus _ _

def successor : ModelOperation naturalRepresentation 1 (fun v=>(v 0).succ) where
  program := .succ
  read := fun M _ v=>S (v 0)
  exactProgram := by
    intro M _ _ v
    unfold S at1
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i
  exactStandard := by intro _;rfl

def addRead {M : Type} [Ops M] (x y : M) : M :=
  addition.read M (push x (push y Fin.elim0))
def subRead {M : Type} [Ops M] (x y : M) : M :=
  subtraction.read M (push x (push y Fin.elim0))
def succRead {M : Type} [Ops M] (x : M) : M :=
  successor.read M (push x Fin.elim0)

theorem addReadE {M : Type} [Ops M] (x y : M) : addRead x y=x ⊕ₚ y := rfl
theorem subReadE {M : Type} [Ops M] (x y : M) : subRead x y=x ⊖ₚ y := rfl
theorem succReadE {M : Type} [Ops M] (x : M) : succRead x=S x := rfl

#print axioms addition
#print axioms subtraction
#print axioms successor
end NatOperations
end LeanToPRA
