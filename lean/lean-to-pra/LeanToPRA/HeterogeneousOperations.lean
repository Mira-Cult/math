import LeanToPRA.OperationDictionary
import LeanToPRA.CompositeRepresentation

/-! Operations on mixed represented inputs and outputs. This complements
the homogeneous Nat proof-term frontend: registration certifies the
standard code correspondence and arbitrary-model implementation; it does
not grant arbitrary host-language theorems object derivability. -/
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA
open Aperture.Bridge Aperture.Code Aperture.PRA

/-- An ordinary function on a finite vector of potentially different
source types, with an independently fixed representation of each slot
and of its result. -/
structure RepresentedOperation {n : Nat} {Keys Inputs : Fin n → Type}
    {K B : Type} (input : ∀ i, PRARepresentation (Keys i) (Inputs i))
    (output : PRARepresentation K B) (host : ((i : Fin n) → Inputs i) → B) where
  program : PR n
  read : ∀ (M : Type) [Ops M], (Fin n → M) → M
  exactProgram : ∀ (M : Type) [Ops M] [Model M] (v : Fin n → M), read M v = eval program v
  exactStandard : ∀ v : (i : Fin n) → Inputs i,
    read Nat (fun i => (input i).encode (v i)) = output.encode (host v)

namespace RepresentedOperation
variable {n : Nat} {Keys Inputs : Fin n → Type} {K B : Type}

def ofProgram (input : ∀ i, PRARepresentation (Keys i) (Inputs i))
    (output : PRARepresentation K B) (host : ((i : Fin n) → Inputs i) → B)
    (p : PR n)
    (exact : ∀ v : (i : Fin n) → Inputs i,
      p.eval (fun i => (input i).encode (v i)) = output.encode (host v)) :
    RepresentedOperation input output host where
  program := p
  read := fun _ _ v=>eval p v
  exactProgram := by intros; rfl
  exactStandard := exact

/-- Output codes of an applied operation are admitted by the *actual*
result representation, not by a freely assigned external predicate. -/
theorem resultGuard {input : ∀ i, PRARepresentation (Keys i) (Inputs i)}
    {output : PRARepresentation K B} {host : ((i : Fin n) → Inputs i) → B}
    (op : RepresentedOperation input output host) (v : (i : Fin n) → Inputs i) :
    unary output.guardPR (op.program.eval (fun i => (input i).encode (v i))) = 1 := by
  have e := op.exactProgram Nat (fun i => (input i).encode (v i))
  change unary output.guardPR (eval op.program (fun i => (input i).encode (v i))) = 1
  rw [← e,op.exactStandard]
  exact (output.guardExact _).mpr (output.encodeValid _)

theorem resultDecode {input : ∀ i, PRARepresentation (Keys i) (Inputs i)}
    {output : PRARepresentation K B} {host : ((i : Fin n) → Inputs i) → B}
    (op : RepresentedOperation input output host) (v : (i : Fin n) → Inputs i) :
    output.decode (op.program.eval (fun i => (input i).encode (v i))) = some (host v) := by
  change output.decode (eval op.program (fun i => (input i).encode (v i))) = some (host v)
  rw [←op.exactProgram Nat,op.exactStandard]
  exact output.roundtrip _

/-- The prior homogeneous operation dictionary is an exact special case,
with no new representation or target program. -/
def ofHomogeneous {Key A : Type} (r : PRARepresentation Key A)
    (host : (Fin n → A) → A) (op : ModelOperation r n host) :
    RepresentedOperation (fun _ : Fin n => r) r host where
  program := op.program
  read := op.read
  exactProgram := op.exactProgram
  exactStandard := op.exactStandard

end RepresentedOperation

namespace Composite
open Aperture.Batch

variable {K L A B : Type}
variable [a : PRARepresentation K A] [b : PRARepresentation L B]

/-- A heterogeneous product constructor; the input and output types
are independently chosen using their compositional dictionaries. -/
def pairKey (i : Fin 2) : Type := Fin.cases K (fun _=>L) i
def pairInput (i : Fin 2) : Type := Fin.cases A (fun _=>B) i

@[instance_reducible] def pairArguments (i : Fin 2) : PRARepresentation (pairKey (K:=K) (L:=L) i) (pairInput (A:=A) (B:=B) i) :=
  Fin.cases a (fun _=>b) i

def pairOperation :
    RepresentedOperation (pairArguments (a:=a) (b:=b))
      (inferInstance : PRARepresentation (ProductKey K L) (A × B))
      (fun v=>(v 0,v 1)) :=
  RepresentedOperation.ofProgram _ _ _ (pair (.proj 0) (.proj 1)) (by
    intro v
    rw [runPair]
    rfl)

end Composite

#print axioms RepresentedOperation.resultGuard
#print axioms RepresentedOperation.resultDecode
#print axioms Composite.pairOperation
end LeanToPRA
