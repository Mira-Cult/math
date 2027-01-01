import LeanToPRA.Representation
import ArithmeticCoding.NumericOperations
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

abbrev productProgram := Aperture.Code.productProgram

theorem productProgramExact (a b : Nat) : test productProgram a b=a*b :=
  Aperture.Code.productProgramExact a b

/-- Turn an actual binary PR implementation and its proved standard
semantics into the coherent numeric operation dictionary. -/
def binaryDictionary (p : PR 2) (f : Nat→Nat→Nat)
    (correct : ∀ x y, test p x y=f x y) :
    ModelOperation naturalRepresentation 2 (fun v=>f (v 0) (v 1)) where
  program := p
  read := fun _ _ v=>eval p v
  exactProgram := by intro M _ _ v; rfl
  exactStandard := by
    intro v
    have h : (push (v 0) (push (v 1) Fin.elim0))=v := by
      funext i
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>k.elim0) j) i
    change p.eval v=_
    rw [←h]
    exact correct _ _

def multiplication : ModelOperation naturalRepresentation 2 (fun v=>v 0*v 1) :=
  binaryDictionary productProgram Nat.mul productProgramExact

def remainderOperation : ModelOperation naturalRepresentation 2 (fun v=>v 0%v 1) :=
  binaryDictionary remainder Nat.mod runRem

def quotientOperation : ModelOperation naturalRepresentation 2 (fun v=>v 0/v 1) :=
  binaryDictionary quotientProgram Nat.div quotientProgramExact

def exponentiation : ModelOperation naturalRepresentation 2 (fun v=>v 0^v 1) :=
  binaryDictionary (two powerProgram (.proj 1) (.proj 0)) Nat.pow (by
    intro x n
    unfold test
    rw [runTwo]
    exact powerProgramExact n x)

def predecessor : ModelOperation naturalRepresentation 1 (fun v=>(v 0).pred) where
  program := pred
  read := fun _ _ v=>P (v 0)
  exactProgram := by
    intro M _ _ v
    unfold P at1
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i
  exactStandard := by
    intro v
    change unary pred (v 0)=(v 0).pred
    rw [runPred]
    cases v 0 <;> rfl

def predRead {M : Type} [Ops M] (x : M) : M := P x
theorem predReadZero {M : Type} [Ops M] [Model M] : predRead (Z:M)=Z := predZ
theorem predReadSucc {M : Type} [Ops M] [Model M] (x:M) : predRead (S x)=x := predS x
def modRead {M : Type} [Ops M] (x y : M) : M := at2 remainder x y
def divRead {M : Type} [Ops M] (x y : M) : M := at2 quotientProgram x y
def powRead {M : Type} [Ops M] (x y : M) : M := at2 (two powerProgram (.proj 1) (.proj 0)) x y

def mulRead {M : Type} [Ops M] (x y : M) : M := at2 productProgram x y

theorem mulReadZ {M : Type} [Ops M] [Model M] (y : M) :
    mulRead Z y=Z := by
  unfold mulRead at2 productProgram Aperture.Code.productProgram
  rw [Equations.recZ,Equations.zero]

theorem mulReadS {M : Type} [Ops M] [Model M] (x y : M) :
    mulRead (S x) y=mulRead x y ⊕ₚ y := by
  unfold mulRead at2 productProgram Aperture.Code.productProgram
  rw [Equations.recS,addE,Equations.proj,Equations.proj]
  rfl

theorem powReadBase {M : Type} [Ops M] [Model M] (x y:M) :
    powRead x y=at2 powerProgram y x := by
  unfold powRead at2
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem powReadZero {M : Type} [Ops M] [Model M] (x:M) :
    powRead x Z=lit 1 := by
  rw [powReadBase]
  unfold at2 powerProgram
  rw [Equations.recZ,constE]

theorem powReadSucc {M : Type} [Ops M] [Model M] (x y:M) :
    powRead x (S y)=mulRead (powRead x y) x := by
  rw [powReadBase,powReadBase]
  unfold at2 powerProgram mulRead
  rw [Equations.recS,twoE,Equations.proj,Equations.proj]
  rfl

theorem modReadZeroLeft {M : Type} [Ops M] [Model M] (x:M) :
    modRead Z x=Z := by
  unfold modRead at2 remainder
  rw [Equations.recZ,Equations.zero]

theorem divReadZeroLeft {M : Type} [Ops M] [Model M] (x:M) :
    divRead Z x=Z := by
  unfold divRead at2 quotientProgram
  rw [Equations.recZ,Equations.zero]

section
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem modReadSucc (x y:M) :
    modRead (S x) y=if S (modRead x y)=y then Z else S (modRead x y) := by
  unfold modRead at2 remainder
  simp only [Equations.recS,Packed.eqIfE',incE,Equations.proj,Equations.zero]
  rfl

theorem modReadZeroRight (x:M) : modRead x Z=x := by
  refine Model.induction (fun i=>modRead i Z=i) (by unfold modRead; pra_matrix) (modReadZeroLeft _) ?_ x
  intro i ih;rw [modReadSucc,ih,ite_eq_right (Equations.nz _)]

theorem divReadSucc (x y:M) :
    divRead (S x) y=if modRead (S x) y=Z then S (divRead x y) else divRead x y := by
  unfold divRead at2 quotientProgram modRead
  simp only [Equations.recS,Packed.eqIfE',twoE,incE,Equations.proj,Equations.zero]
  rfl

theorem divReadZeroRight (x:M) : divRead x Z=Z := by
  refine Model.induction (fun i=>divRead i Z=Z) (by unfold divRead; pra_matrix) (divReadZeroLeft _) ?_ x
  intro i ih;rw [divReadSucc,modReadZeroRight,ite_eq_right (Equations.nz _),ih]
end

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
#print axioms binaryDictionary
#print axioms multiplication
#print axioms exponentiation
#print axioms quotientOperation
#print axioms remainderOperation
#print axioms predecessor
#print axioms powReadSucc
#print axioms modReadZeroLeft
#print axioms divReadZeroLeft
#print axioms modReadZeroRight
#print axioms divReadZeroRight
#print axioms mulReadZ
#print axioms mulReadS
#print axioms mulReadComm
#print axioms mulReadAssoc
#print axioms successor
end NatOperations
end LeanToPRA
