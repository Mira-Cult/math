import LeanToPRA.CompositeRepresentation
import LeanToPRA.HeterogeneousOperations
import LeanToPRA.GraphGuard

/-! Nested data and malformed-code regression tests for compositional encodings. -/
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA.Composite.Tests
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

abbrev ExampleKey := ProductKey (OptionKey BooleanKey) (ListKey NaturalKey)
abbrev ExampleType := Option Bool × List Nat

abbrev nestedRepresentation : PRARepresentation ExampleKey ExampleType := inferInstance

example (x : ExampleType) : fromPRA (Key:=ExampleKey) (toPRA (Key:=ExampleKey) x) = some x :=
  nestedRepresentation.roundtrip x

example (x : ExampleType) : unary nestedRepresentation.guardPR (toPRA (Key:=ExampleKey) x)=1 :=
  (nestedRepresentation.guardExact _).mpr (nestedRepresentation.encodeValid x)

abbrev bitList : PRARepresentation (ListKey BooleanKey) (List Bool) := inferInstance
abbrev boolOption : PRARepresentation (OptionKey BooleanKey) (Option Bool) := inferInstance
abbrev bitPair : PRARepresentation (ProductKey BooleanKey BooleanKey) (Bool × Bool) := inferInstance

-- These codes are not admitted by the underlying Boolean guard.
example : boolOption.decode 3 = none := rfl
example : bitList.decode (pack [0,2]) = none := by
  change Composite.listDecode booleanRepresentation (pack [0,2]) = none
  unfold Composite.listDecode; rw [unpack_pack]; rfl
example : ¬ bitPair.valid (encode 0 2) := by
  change ¬ Composite.productValid booleanRepresentation booleanRepresentation (encode 0 2)
  unfold Composite.productValid
  rw [decoded]
  change ¬ ((0=0 ∨ 0=1) ∧ (2=0 ∨ 2=1))
  decide

-- The actual guard rejects the same malformed codes, not just the decoder.
example : unary boolOption.guardPR 3 ≠ 1 := by
  intro h
  have bad := (boolOption.guardExact _).mp h
  change 2=0 ∨ 2=1 at bad
  omega
example : unary bitList.guardPR (pack [0,2]) ≠ 1 := by
  intro h
  have bad := (bitList.guardExact _).mp h
  change Composite.listValid booleanRepresentation (pack [0,2]) at bad
  unfold Composite.listValid at bad
  rw [unpack_pack] at bad
  have x := bad 2 (by simp)
  change 2=0 ∨ 2=1 at x
  omega

-- No graph-specific representation instance is necessary for a graph
-- paired with an optional finite list of vertex indices.
abbrev AnnotatedGraphKey :=
  ProductKey FiniteGraph.PackedAdjacencyKey (OptionKey (ListKey NaturalKey))

example (g : FiniteGraph.Graph) (xs : Option (List Nat)) :
    fromPRA (Key:=AnnotatedGraphKey) (toPRA (Key:=AnnotatedGraphKey) (g,xs)) = some (g,xs) := by
  let r : PRARepresentation AnnotatedGraphKey (FiniteGraph.Graph × Option (List Nat)) := inferInstance
  exact r.roundtrip _

end LeanToPRA.Composite.Tests

namespace LeanToPRA.Composite.Tests
open Aperture.Bridge Aperture.Code

open Composite in
def pairVector (b : Bool) (n : Nat) (i : Fin 2) : pairInput (A:=Bool) (B:=Nat) i :=
  Fin.cases b (fun _=>n) i

def boolNatPairOperation := Composite.pairOperation
  (a:=booleanRepresentation) (b:=naturalRepresentation)

example (b : Bool) (n : Nat) :
    (inferInstance : PRARepresentation (ProductKey BooleanKey NaturalKey) (Bool × Nat)).decode
      (boolNatPairOperation.program.eval (fun i =>
        (pairArguments (a:=booleanRepresentation) (b:=naturalRepresentation) i).encode (pairVector b n i))) = some (b,n) :=
  boolNatPairOperation.resultDecode (pairVector b n)

example (b : Bool) (n : Nat) :
    unary (inferInstance : PRARepresentation (ProductKey BooleanKey NaturalKey) (Bool × Nat)).guardPR
      (boolNatPairOperation.program.eval (fun i =>
        (pairArguments (a:=booleanRepresentation) (b:=naturalRepresentation) i).encode (pairVector b n i))) = 1 :=
  boolNatPairOperation.resultGuard (pairVector b n)
end LeanToPRA.Composite.Tests
