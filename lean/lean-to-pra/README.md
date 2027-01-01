# Lean to PRA

A first practical backend for the theory-neutral `lean-to-calculus` engine.
It imports the existing literal PRA object and quantified calculi; it does
not redefine their proof rules or add a proof axiom.

## Normal Lean front end

```lean
import LeanToPRA
open Aperture.PRA Aperture.PRA.Object

@[calculus_source] theorem zeroLeft (M : Type) [Ops M] [Model M]
    (x : M) : Z ⊕ₚ x = x := addZero x

theorem flipSum (M : Type) [Ops M] [Model M] (x y : M) :
    Z ⊕ₚ (x ⊕ₚ y) = y ⊕ₚ x := by
  rw [zeroLeft M, addComm]

pra_compile flipSum

#check zeroLeft_pra.formula
#check flipSum_pra.derivation
```

The command discovers the selected source dependency from the kernel proof
body, compiles it before the root, and stores both checked artifacts.
Repeated commands reuse the persistent cache. The unselected dependency
frontier is reported, not credited as syntactically compiled.

The artifact is a `LeanToPRA.Compiled` whose fields are the original
`Object.Fm` syntax and a proof of
`Object.Derives Object.plain [] formula`. The elaborator quotes the actual
model-parametric Lean statement, reads back the original formula in
an arbitrary PRA model, applies the supplied theorem, and invokes the
existing all-model completeness theorem. The kernel checks that final
proof. The backend refuses nonstandard axiom dependencies and failed
elaboration; the tag is not a trust annotation.

The expression `pra_quote @theoremName` provides the same artifact locally
without naming or caching it. In particular it accepts a supplied model
theorem with fixed PR programs as parameters. The exact source formula
for the original recode-descent example from
`PRALogic/Tests/ProofAutomation.lean` is recovered in
`LeanToPRA.Examples.recodeExact`: with the actual model-invariant argument
`step`, the expression `pra_quote step` replaces the hand-written formula
constructors, implication introduction and model-readback proof. The
original proof had two explicit formula definitions and a multi-step
recipe/readback argument; the new construction is one expression.
This does not remove the meaningful local descent invariant itself.

For explicit formula construction (e.g. an existential conclusion) there
is optional named surface syntax:
```lean
pra_matrix[x,y]{x + y = y + x}
pra_formula[]{forall n, exists t, call[r](n,t) = 0}
```
These elaborate directly to the original object syntax. Names resolve
lexically, with the listed free names in slot order. Quantifier binders
introduce slot zero and shift older slots. Substitution uses the original
capture-safe `Quantified.Formula.sub`. `Compiled.universal` introduces
universal quantifiers in that actual quantified proof shell; no arbitrary
quantified model-truth-to-derivation rule is added.

`pra_qf` extends the small-arity PRA model induction recognizer to arbitrary
finite push vectors and opaque parameter tails, and `pra_induction` exposes
only the base/step obligations. `pra_surface_model` and
`pra_surface_read` are convenience tactics for an explicitly given object
formula, independent of the original `PRALogic.ProofAutomation` tactics.

## Finite data

The keyed `PRARepresentation` extends the core coherent representation by
an actual unary PR syntax guard and its acceptance equivalence.
`toPRA` and `fromPRA` project this same dictionary.
A graph example in `LeanToPRA.GraphGuard` uses the original Cantor pairing
and packed word: a vertex count and a row-major adjacency bit list.
The decoder rejects incorrect lengths or non-bits. Its exact roundtrip,
actual PR validity guard, and flattened-edge reader are proved.
`BinaryPRAOperation` registers the actual edge program and its host
commuting law; separately, the arbitrary-model edge readback theorem and
a dependent theorem compile to literal PRA derivations. Arbitrary infinite
Lean graphs are not represented by a single numerical code.

The host representation dictionary alone does not prove an arbitrary
Lean theorem about graphs in PRA. The verified model-level operation
laws are the current theorem-quotation entry point.

## Evidence and scope

| Feature | Current regression |
|---|---|
| Model-uniform ordinary Lean theorems | add commutativity, dependent sum, exact recode schema |
| Equality, successor, numeric literals, addition, truncated subtraction | original object syntax and checked derivations |
| Strict and weak model order, implication, conjunction, disjunction, negation | `logicOrder`, `strictOrder` |
| Actual primitive-recursive conditionals, multiplication and bounded iteration | `conditionalLaw`, `mulStep`, `loopZero` |
| Arbitrary finite PR application | fixed arity syntax; symbolic parameter tails in QF recognition |
| Named quantified syntax and capture-safe substitution | exact literal clock pattern and binder-shift regression |
| Finite graph representation | canonical host roundtrip; exact PR validity and edge operations; checked model theorem |
| Dependency discovery and cache reuse | first/second model theorem and concrete graph dependencies, plus integration assertions |
| Constructive certificate data | `pra_certificate` uses existing Type-valued checked constructor builder; actual raw checker acceptance test |
| Unsupported input | Nat-only and higher-type source theorems rejected; invalid graph codes rejected |

The automatic semantic backend requires a theorem uniform in
`(M : Type) [Ops M] [Model M]`. A theorem specialized to standard
`Nat` does not meet this obligation, even if true. Ordinary Nat-only
proof-term reification, arbitrary external functions or higher-type/set
operations, arbitrary host conditionals/recursion, and automatic
representation-driven lifting of arbitrary host statements are not
implemented. A user can expose a verified PR program and prove its
model-uniform operation law, then quote that theorem normally. There is
no unverified fallback or claim of full Lean-to-PRA proof compilation.

A semantic `Compiled` artifact supplies literal derivability. Its
`certificateExists` theorem gives existence of an accepted certificate
using the original completeness result. This does **not** compute the
certificate. For constructive data use the existing `Certificates.Checked`
builder; the small deterministic `pra_certificate` tactic handles its
logical/reflexive cases and leaves other obligations visible. The
actual numerical proof-code assembler and the pointwise quantified
witness-extraction/Herbrand compiler are separate extensions, not inferred
from quantifier-free model completeness.

Build and test: `lake --wfail build LeanToPRA +LeanToPRA.Tests`.
The tests import the public library entrypoint and use only the original
object proof rules and standard Lean axioms.

Run `pra_inspect flipSum` to display the checked artifact name, literal
formula, selected declarations, unselected direct dependency frontier and
actual axiom audit. It does not invent proof-rule counts for an opaque
completeness proof.

## Ordinary Nat proof inspection

An additive backend inspects actual ordinary Lean proof bodies for
equational Nat theorems, reconstructing each supported inference in an
arbitrary PRA model. Its initial operation dictionary is generic in the
represented source type and carries actual PR programs, exact
arbitrary-model readback, and standard representation meaning.
Nat addition, truncated subtraction and successor are the first
concrete instances.

```lean
import LeanToPRA

@[calculus_source] theorem first (x y : Nat) : x+y=y+x :=
  Nat.add_comm x y

theorem second (x y z : Nat) : x+(y+z)=z+(x+y) := by
  exact Eq.trans (Nat.add_assoc x y z).symm (first (x+y) z)

pra_compile_nat second
pra_inspect_nat second
#check second_nat_pra.derivation
```

The Nat backend reconstructs reflexivity, symmetry, transitivity,
congruence, equality transports used by ordinary `rw`, registered
arithmetic lemma calls, and Nat.rec/Nat.recAux induction with a
reified equational QF motive. Both generated model theorem and actual
literal object derivation are kernel checked. The tests include ordinary
`rw` and `induction` source proofs, not just direct proof constants.
`pra_register_nat source using modelLemma` registers an additional
library theorem at its exact reified model statement; the supplied
counterpart must pass the kernel check before caching.

Unsupported source functions, noncanonical overloaded arithmetic,
strong induction and other proof forms outside this initial fragment
are rejected. The earlier limitation on Nat-only proofs refers to the
semantic `pra_quote` backend: this new proof inspector does not infer
model truth from a standard-Nat proof. General dependent proof-term
compilation, all source arithmetic operations, and executable proof
data for arbitrary interpreted Nat proofs remain separate work.
