# Write a Lean theorem, get a PRA proof

The ordinary Lean frontend is deliberately restricted to the part it can
translate and check. Its output is an actual object-PRA derivation, not
a theorem that a host-language numerical statement happens to be true.

## 1. Compile an ordinary proof

```lean
import LeanToPRA

theorem commute (x y : Nat) : x + y = y + x :=
  Nat.add_comm x y

pra_compile_nat_certificate commute

#check commute_nat_pra.derivation
#check commute_nat_certificate.derives

pra_compile_nat_sentence commute
#check commute_nat_sentence.derives
```

The first command emits a finite compact proof table and its portable
token stream. The kernel checks the tokens against the separately quoted
matrix. The second binds the matrix's numerical free slots in the
quantified PRA calculus, retaining the compact matrix leaf.

Use `pra_inspect_nat commute` for the actual formula and dependency
information. Repeated compilation reuses the exact cached artefact.

## 2. Lower an ordinary recursive definition

```lean
import LeanToPRA
open Aperture.PRA Aperture.Bridge

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

pra_compile_nat_operation triangular

#eval triangular_pra_program.eval (push 4 Fin.elim0) -- 10

theorem triangularStep (n : Nat) :
    triangular (n+1) = triangular n + (n+1) := rfl

pra_compile_nat_computation triangularStep
#check triangularStep_nat_certificate.derives
```

The generated operation dictionary proves the standard meaning of its
actual primitive-recursive program. The model readback uses that same
program in every PRA model. Computation proofs use the original PR
defining equations. They do not assert that an arbitrary Lean function
is primitive recursive.

## 3. Represent finite data

```lean
import LeanToPRA
import LeanToPRA.GraphGuard

open LeanToPRA

abbrev AnnotatedGraphKey :=
  ProductKey FiniteGraph.PackedAdjacencyKey (OptionKey (ListKey NaturalKey))

example (g : FiniteGraph.Graph) (xs : Option (List Nat)) :
    fromPRA (Key:=AnnotatedGraphKey)
      (toPRA (Key:=AnnotatedGraphKey) (g,xs)) = some (g,xs) :=
  (inferInstance : PRARepresentation AnnotatedGraphKey
    (FiniteGraph.Graph × Option (List Nat))).roundtrip _
```

The representation dictionaries compose automatically and contain exact
primitive-recursive validity guards. Use a heterogeneous
`RepresentedOperation` dictionary to attach an actual PR program to an
ordinary function on such data. Compiling arbitrary Lean theorems about a
new structure still requires the corresponding model-uniform operation
and proof laws.

## 4. Reuse a proof in Stock

```lean
import LeanToPRA
import LeanToStock

theorem commute (x y : Nat) : x + y = y + x :=
  Nat.add_comm x y

pra_compile_nat commute
stock_from_pra commute

#check commute_stock
```

This is the checked PRA-to-Stock proof transport, rather than a second
attempt to prove the theorem in Stock. Its current realization is object
derivability/proof existence, not a portable serialized Stock certificate.

## 5. When direct inspection rejects a theorem

There is no translation of arbitrary Lean mathematics into PRA. The
compiler rejects an unsupported source proof or operation rather than
treating its truth in the standard natural numbers as an axiom. A theorem
written uniformly over `(M : Type) [Aperture.PRA.Ops M]
[Aperture.PRA.Model M]` is another supported entry point: `pra_compile`
quotes the formula and constructs its literal PRA derivability by the
verified all-model completeness theorem. That route gives derivability;
it does not magically materialize a possibly enormous proof tree.

See the [reference and regression inventory](README.md) for precise
feature coverage, ordinary computation certificates, the generic
representation classes, and the strict build commands.
