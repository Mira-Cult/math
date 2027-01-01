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

def productProgram : PR 2 := .recN .zero (add (.proj 0) (.proj 2))

theorem productProgramExact (a b : Nat) : test productProgram a b=a*b := by
  induction a with
  | zero=>exact (Nat.zero_mul b).symm
  | succ a ih =>
    change (add (.proj (0:Fin 3)) (.proj 2)).eval (cons (test productProgram a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd]
    change test productProgram a b+b=_
    rw [ih,Nat.succ_mul]

/-- The original recursive multiplication program is shared with graph
encodings; the represented operation is not a host arithmetic oracle. -/
def multiplication : ModelOperation naturalRepresentation 2 (fun v=>v 0*v 1) where
  program := productProgram
  read := fun _ _ v=>eval productProgram v
  exactProgram := by intro M _ _ v; rfl
  exactStandard := by
    intro v
    have h : (push (v 0) (push (v 1) Fin.elim0))=v := by
      funext i
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>k.elim0) j) i
    change productProgram.eval v=_
    rw [←h]
    exact productProgramExact _ _

def mulRead {M : Type} [Ops M] (x y : M) : M := at2 productProgram x y

theorem mulReadZ {M : Type} [Ops M] [Model M] (y : M) :
    mulRead Z y=Z := by
  unfold mulRead at2 productProgram
  rw [Equations.recZ,Equations.zero]

theorem mulReadS {M : Type} [Ops M] [Model M] (x y : M) :
    mulRead (S x) y=mulRead x y ⊕ₚ y := by
  unfold mulRead at2 productProgram
  rw [Equations.recS,addE,Equations.proj,Equations.proj]
  rfl

section
variable {M : Type} [Ops M] [Model M]
theorem mulReadRightZ (x : M) : mulRead x Z=Z := by
  refine Model.induction (fun i => mulRead i Z=Z) (by unfold mulRead; pra_matrix) (mulReadZ _) ?_ x
  intro i ih; rw [mulReadS,ih,addZ]
theorem mulReadRightS (x y : M) : mulRead x (S y)=mulRead x y ⊕ₚ x := by
  refine Model.induction (fun i=>mulRead i (S y)=mulRead i y ⊕ₚ i)
    (by unfold mulRead; pra_matrix) ?_ ?_ x
  · rw [mulReadZ,mulReadZ,addZ]
  · intro i ih
    rw [mulReadS,mulReadS,ih,addS,addS,addAssoc,addAssoc,addComm i y]
theorem mulReadComm (x y : M) : mulRead x y=mulRead y x := by
  refine Model.induction (fun i=>mulRead i y=mulRead y i) (by unfold mulRead; pra_matrix) ?_ ?_ x
  · rw [mulReadZ,mulReadRightZ]
  · intro i ih; rw [mulReadS,mulReadRightS,ih]
theorem mulReadAdd (x y z : M) : mulRead (x ⊕ₚ y) z=mulRead x z ⊕ₚ mulRead y z := by
  refine Model.induction (fun i=>mulRead (x ⊕ₚ i) z=mulRead x z ⊕ₚ mulRead i z)
    (by unfold mulRead; pra_matrix) ?_ ?_ y
  · rw [addZ,mulReadZ,addZ]
  · intro i ih; rw [addS,mulReadS,mulReadS,ih,addAssoc]
theorem mulReadAddRight (x y z : M) : mulRead x (y ⊕ₚ z)=mulRead x y ⊕ₚ mulRead x z := by
  rw [mulReadComm x (y ⊕ₚ z),mulReadAdd,mulReadComm y x,mulReadComm z x]
theorem mulReadAssoc (x y z : M) : mulRead (mulRead x y) z=mulRead x (mulRead y z) := by
  refine Model.induction (fun i=>mulRead (mulRead i y) z=mulRead i (mulRead y z))
    (by unfold mulRead; pra_matrix) ?_ ?_ x
  · rw [mulReadZ,mulReadZ,mulReadZ]
  · intro i ih; rw [mulReadS,mulReadAdd,ih,mulReadS]
end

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
#print axioms multiplication
#print axioms mulReadZ
#print axioms mulReadS
#print axioms mulReadComm
#print axioms mulReadAssoc
#print axioms successor
end NatOperations
end LeanToPRA
