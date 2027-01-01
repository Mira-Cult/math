# Lean to PRA

[Quickstart: compile a theorem, a recursive function, and a finite-data encoding](QUICKSTART.md).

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
| Constructive certificate data | `pra_certificate` uses Type-valued checked constructor builder; `pra_compile_nat_certificate` emits and independently checks portable compact proof tables |
| Unsupported input | Semantic quotation rejects Nat-only theorems; Nat proof inspection rejects unsupported proof terms, noncanonical arithmetic and higher-type inputs; invalid graph codes rejected |

The automatic semantic backend requires a theorem uniform in
`(M : Type) [Ops M] [Model M]`. A theorem specialized to standard
`Nat` does not meet this obligation, even if true. Ordinary Nat-only proof-term reification uses the separate front end
described below. Arbitrary external functions or higher-type/set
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
logical/reflexive cases and leaves other obligations visible. The executable compact proof-code assembler described below is a separate
backend; pointwise quantified witness extraction/Herbrand compilation is not
inferred from quantifier-free model completeness.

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
Nat addition, multiplication, exponentiation, division, remainder, truncated
subtraction, successor, predecessor and pairing are concrete instances.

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
model truth from a standard-Nat proof. General dependent proof-term compilation and all source arithmetic operations
remain separate work. Constructive data is available for the additional subset
below.


## User-defined primitive-recursive operations

Register a fixed finite-arity ordinary Nat operation with a coherent
`ModelOperation naturalRepresentation n host` dictionary. The dictionary
contains an actual PR program, arbitrary-model interpretation and its PR
readback law, and exact standard semantics at the source operation. The
registration elaborator checks the supplied dictionary against the *named
source constant* and stores a persistent operation record.

```lean
import LeanToPRA
open Aperture.PRA Aperture.Bridge Aperture.Code

def twice (x : Nat) : Nat := x+x

def twiceDictionary : LeanToPRA.ModelOperation
    LeanToPRA.naturalRepresentation 1 (fun v=>twice (v 0)) where
  program := add (.proj 0) (.proj 0)
  read := fun _ _ v=>plusM (v 0) (v 0)
  exactProgram := by intro M _ _ v; simp only [addE,Equations.proj]
  exactStandard := by intro v;exact runPlus _ _

pra_register_nat_operation twice using twiceDictionary

theorem twiceUnfold (x : Nat) : twice x=x+x := rfl
pra_compile_nat_certificate twiceUnfold
#check twiceUnfold_nat_certificate.derives
```

The ordinary Nat frontend also recognizes the original `Aperture.Bridge.test`
and `Aperture.Code.unary` evaluations of a named closed PR program. Dynamic
program-valued arguments are not yet supported by this frontend. The original
`Aperture.Batch.encode` Cantor pairing is built in, and `Aperture.KB.pack
[x,y,...]` accepts explicit finite lists of represented Nat expressions
using the actual canonical packed-list construction. Arbitrary list-valued
variables are not silently encoded.

## Constructive compact proof certificates

```lean
import LeanToPRA

@[calculus_source] theorem addZero (x : Nat) : x+0=x := Nat.add_zero x

theorem addZeroAgain (x : Nat) : (x+1)+0=x+1 := addZero (x+1)
pra_compile_nat_certificate addZeroAgain

#check addZeroAgain_nat_tokens
#check addZeroAgain_nat_accepted
#check addZeroAgain_nat_certificate
#check addZeroAgain_nat_certificate.derives
```

The compiler inspects the translated proof's actual equational constructor
dependencies, emits local original PRA rules into a shared reference table,
materializes the versioned numerical token stream, and checks it against the
exact previously quoted `_nat_pra.formula` by ordinary kernel `decide`.
The artifact is actual `CheckedPacked` data and not a proof-existence
statement. A tagged dependency is compiled once; subsequent theorem calls
instantiate its original checked table by substituting arguments and remapping
backward references. The independent root checker rejects malformed or
incorrect instances, including failed induction freshness. The generic
substitution utility does not claim every substitution succeeds.

Current constructive rules: reflexivity, symmetry, transitivity, contextual
PR congruence, fixed computation equations (zero, projection, composition,
recursion at zero/successor), local hypotheses, and equational induction.
Induction now first recursively compiles the original supplied base and step
proof bodies. Equation transports such as `Eq.mpr` are rebuilt by recursively
compiling their premise and certifying both changed endpoints with actual
bounded PR computation and hypothesis rewriting. A previously compiled
theorem is instantiated and weakened into the actual local context, including
an induction-step context. If the base/step syntax is unsupported, an explicit
diagnostic records a fallback to deterministic local equational induction;
all returned rows must still pass the independent exact checker.

`set_option pra.compactFuel 48` adjusts the local computation/hypothesis
rewriting budget (default 24). A larger token stream may also require a
larger ordinary Lean `maxRecDepth` or `maxHeartbeats` setting. The checker
rejects a goal if local equalities cannot be certified. Arbitrary dependent
equality transports, general logical proof terms, strong induction and
arithmetic lemma calls without a supported computation rule or an already
checked compact certificate remain outside this constructive fragment.

For example, the existing `Aperture.Code.runPlus` theorem
`test plus i j = j+i` in ArithmeticCoding/PrimitiveOps.lean is compiled
directly, without copying its source proof, by
`pra_compile_nat_certificate Aperture.Code.runPlus`. Its 32-row/368-token
certificate (786 portable UTF-8 bytes) proves the exact literal quoted equality.
After the recursive-premise upgrade, the measured standalone strict Lean
process for compilation, literal kernel acceptance and axiom audit took
11.537 seconds including imports; peak RSS was 1,644,072 KiB. In arbitrary PRA models,
the two sides of this particular theorem are the same named PR operation with
the same argument order; its original Lean induction is still compiled to
actual local PRA rules. In contrast, the independently tested ordinary
`0+x=x` induction requires an actual nontrivial induction hypothesis and
produces 40 rows/428 tokens with recursive premise compilation. Arithmetic
source theorem reuse yields 12 rows and 143 tokens for `addZeroAgain` above.
An additional actual induction-step dependency test imports a previously
compiled induction proof at a new numerical argument, weakens it into the
local hypothesis context and checks a 99-row/1,032-token proof.

Export a checked table with the original portable formatter
`Aperture.PRA.Object.Certificates.Compact.text`. From the PRA package the
standalone checker is:

```sh
lake env lean --run Tools/CheckCompact.lean proof-table.txt
```

That validates the file's declared root. If the consumer has a preselected
theorem, use `tokenCheckFor` with the independent expected judgment. The
metaprogram's evaluation of token data is untrusted: only its independently
kernel-checked result receives a constructive certificate.

Full regression:
```sh
lake --wfail build LeanToPRA +LeanToPRA.Tests \
  +LeanToPRA.OperationRegistrationTests +LeanToPRA.NatCertificateTests \
  +LeanToPRA.RunPlusAcceptance
```


## Automatic PR definition compilation

The operation compiler can lower ordinary transparent Nat definitions without
a manually supplied PR dictionary:

```lean
import LeanToPRA

@[calculus_source] def triple (x : Nat) : Nat := x+x+x
@[calculus_source] def repeated (x n : Nat) : Nat :=
  Nat.rec 0 (fun _ acc=>acc+x) n

def composed (x n : Nat) : Nat := triple (repeated x n)
pra_compile_nat_operation composed
#check composed_pra_program
#check composed_pra_operation

theorem repeatedZero (x : Nat) : repeated x 0=0 := rfl
theorem repeatedStep (x n : Nat) :
    repeated x (n+1)=repeated x n+x := rfl
pra_compile_nat_computation repeatedZero
pra_compile_nat_computation repeatedStep

theorem reuse (x n : Nat) :
    repeated x (n+1)=repeated x n+x := repeatedStep x n
pra_compile_nat_certificate reuse
```

The definition compiler follows tagged operation dependencies through the
generic engine's backend-specific `runWith` selection. It constructs a
`StandardProgram` from original PR constructors and a checked correctness
law at each projection, numeral, registered operation application and
constant-result Nat.rec. Only the free parameters genuinely captured by
the recursive body enter the recursion state. The resulting
`_pra_program` is the actual original PR AST; the coherent operation
dictionary derives its exact standard source semantics from the structural
proof and its arbitrary-model interpretation from the actual program. No
standard-model truth is used as a proof of arbitrary-model equality.

This frontend recognizes explicit nondependent `Nat.rec` and `Nat.recAux`
and registered operations, local `let` bindings and nondependent `if` expressions
whose condition is ordinary Nat equality or order. General well-founded recursion, arbitrary
higher-type arguments, and arbitrary access to earlier recursive results are not accepted automatically.
The equation compiler's `Nat.brecOn` encoding is supported when its step depends
only on the immediately preceding result; the kernel checks this restriction. Such a source
operation can instead use an independently checked PR dictionary when one
exists, as with the canonical pairing program. A negative regression
checks unsupported strong recursion does not acquire a cache entry.

For a source reflexivity proof whose equal terms evaluate differently in
an arbitrary model until PR computation rules are applied,
`pra_compile_nat_computation` inspects that reflexivity constructor and
reifies its exact source statement. It then independently certifies the
result using actual local PR computation rules and derives its model
theorem by soundness. The zero and successor equations above need actual
computation and are not merely quoted syntactic reflexivity: their accepted
tables have 24 and 84 rows (293 and 986 tokens). The downstream proof-body
compiler reuses the successor table as a checked dependency.

The separate explicit `pra_certify_nat_computation` command requests a
direct checked computational proof of a named source equation. It does
not claim to reconstruct an arbitrary supplied source proof body. In the
original PA reflection adapter, `tests/LeanToPRAComputationAcceptance.lean`
uses this operation on the existing theorem
`OrdinalAnalysis.PAReflection.packedTwoExact (x y) :
  test packedTwo x y = pack [x,y]`. The output is 181 actual original rule
rows, 2,073 tokens, 4,990 portable UTF-8 bytes. The additional arithmetic
instance at `x+1,y+2` is compiled by actual theorem-call inspection and
its compact dependency is substituted directly, producing the same 181
rows and 2,091 tokens (5,017 bytes). Both exact accepted object judgments
and their arbitrary-model readback are checked. The optional integration
fixture is compiled with the Lean-to-PRA and PA reflection package objects
on the Lean import path; the core Lean-to-PRA library does not depend on
the ordinal-analysis adapter.

All core operation and proof tests are included in
`lake --wfail build LeanToPRA +LeanToPRA.Tests`.

## Producer-side proof sharing

The compact producer now retains source proof-valued local let bindings
during ordinary proof inspection. The subsequent checked recipe compiler
uses a hash map keyed by the actual Lean proof expression, its active
model-variable mapping and local hypothesis context. A memo hit references
a previously emitted row handle rather than rerunning that recipe.
Distinct substitutions or induction contexts cannot be silently aliased.
Fallback from unsupported recursive premise compilation restores the
previous recipe state. The final independent kernel checker remains the
authority on every emitted rule and the expected root.

The producer reports source/model construction, recipe and token
materialization, and materialized kernel acceptance times separately.
Ordinary `calc` equality chains also reconstruct the actual two
`Trans.trans` premises via equality transitivity. The backend still
rejects unsupported proof forms and does not claim arbitrary source
expression trees can always be represented compactly.

Measured strict Lean regression (actual source proof input, not an
already-built table):

| Fixture | Stored Expr nodes | Visits / hits / distinct recipes | Rows | Bytes |
|---|---:|---:|---:|---:|
| 30-level ordinary Lean let-bound proof diamond | 646 | 92 / 30 / 31 | 31 | 559 |
| 30-level repeated instantiated arithmetic theorem | 4386 | 95 / 31 / 33 | 44 | 842 |

Input sizes count stored expression syntax without expanding proof-valued
lets. The first source/model compilation took 49.33 ms, producer and token
materialization 142.12 ms, and kernel acceptance 928.28 ms. The second
source/model compilation took 182.73 ms; dependency producer/check
37.86/544.08 ms, root producer/check 426.60/2070.68 ms. Independent direct
text replay 1000 times took 0.934 s and 3.529 s respectively. Whole test
process wall time was 17.970 s including imports, all additional scope
regressions and text replay, with 1,706,556 KiB peak RSS. These are measured
observations of actual generated proofs, not asymptotic claims.

The distinct-argument arithmetic `calc` test has five expression visits,
zero memo hits and 27 checked rows. A separate proof using two independently
bound ordinary inductions has 15 expression visits, one memo hit and 46
checked rows. Both exact target judgments and all other producer tests
pass ordinary kernel acceptance with only standard axioms.

All tests run through the normal `LeanToPRA.Tests` entrypoint.


## Arithmetic conditionals and closed equations

A definition can use ordinary multiplication, a local let-bound value and an
ordinary decidable comparison; it need not mention the object calculus:

```lean
import LeanToPRA

def cappedProduct (x y b : Nat) : Nat :=
  let p := x*y
  if p ≤ b then p else b

pra_compile_nat_operation cappedProduct
#check cappedProduct_pra_program
#check cappedProduct_pra_operation
```

The multiplication program is the original primitive recursion already used
by the finite-graph encoding. Its numerical implementation now lives in
`ArithmeticCoding.NumericOperations`, with exact all-model zero, successor, commutativity,
associativity and distributivity laws; the old graph name is an alias.
The definition compiler lowers ordinary equality, strict inequality and
weak inequality tests to the original `eqIf` and `ltIf` PR programs.
A compound or unsupported predicate is rejected, not implicitly supplied
as a Boolean oracle.

The tests compile actual user-written definitions for distance and bounded
distance (the three selected inputs evaluate to 2, 6 and 0). A closed
equation `zeroChoice 0 = 1` for
`zeroChoice x := if x = 0 then 1 else 2` produces a checked 675-token
PRA proof table. In the multiplication tests, arithmetic computation
produces 147 tokens for `0*x=0`, 550 for the zero input to a let-bound
scale-and-offset operation and 558 for the successor equation. A downstream
Lean proof reuses that 558-token checked certificate. Ordinary commutativity
and distributivity theorems also compile to literal object derivability via
their checked model laws. These semantic artifacts are not claimed to
provide executable compact proofs of every arithmetic law.

A semantic proof may be compiled first with `pra_compile_nat` and then
certified with `pra_certify_nat_computation`. The computation frontend
checks the exact newly reified formula against the existing proof artifact
before reusing it; it creates the independent compact certificate only once.
The regression calls the computation command twice and checks cache reuse.

## Ordinary recursive definitions and full basic arithmetic

One-step structural recursion written with Lean's ordinary equation syntax
is accepted, not just an explicit recursor:

```lean
import LeanToPRA

def sumTo : Nat → Nat
| 0 => 0
| n+1 => sumTo n+n

pra_compile_nat_operation sumTo

theorem sumToStep (n : Nat) : sumTo (n+1)=sumTo n+n := rfl
pra_compile_nat_computation sumToStep
#check sumToStep_nat_certificate.derives
```

The compiler inspects the actual equation compiler's `Nat.brecOn` body.
For an immediate-predecessor step it constructs an ordinary original PR
recursion, and Lean checks the axiom-free `immediateBrec` lemma, including
the equality of the step for every older-results tail. The compiler tries this representation first.
If reflection requires a second consecutive value, it attempts the explicit
two-value packed-history construction described below, and then the
generic finite-window construction for any larger statically inferred
width. Unsupported dynamic lookback is rejected and acquires no cache entry. The source sum equation
at zero has 190 proof tokens, its successor equation 727, and a separate
ordinary proof reuses the latter 727-token checked certificate.

The general product, power and quotient PR programs and their exact host
evaluation laws are in the independent arithmetic-coding module
`ArithmeticCoding.NumericOperations`. Division and remainder include
the Lean natural-number convention at divisor zero. The reusable model
operation dictionary also provides all-model arithmetic laws, including
division and remainder by zero and exponentiation at zero/successor.
A real ordinary definition mixing power, predecessor, remainder and division
is compiled and evaluates to 3 and 7 at the two test inputs (one with divisor
zero). The exact compact power-zero, zero-dividend and predecessor-successor
certificates contain respectively 364, 233 and 402 tokens. These are original
object proof rows, not a host computation oracle.

When a source proof uses definitional equality between `n+1` and
`n.succ`, the compiler retains the original quoted PR expression and
transports the model equality using checked arithmetic laws. This avoids
requiring those two terms to be definitionally equal in every PRA model.

## Quantifier-free logical proof bodies and portable certificates

Ordinary Lean conjunctions, disjunctions, implications, negations, disequalities
and equivalences are compiled through the original PRA implication-and-bottom
formula constructors. No new logical rule is trusted. For example:

```lean
import LeanToPRA

theorem chooseEquality (x y : Nat) (h : x = y ∨ y = x) :
    x+1 = y+1 := by
  rcases h with a | b
  · exact congrArg (fun n => n+1) a
  · exact congrArg (fun n => n+1) b.symm

pra_compile_nat_certificate chooseEquality
#check chooseEquality_nat_certificate.derives
#check chooseEquality_nat_tokens
#check chooseEquality_nat_accepted
```

Both term-style elimination and ordinary tactic-generated conjunction/disjunction
case proofs are tested, as are truth, contradiction elimination, and a projection
of an equivalence through a registered theorem dependency. The independent
compact checker accepts the exact quoted judgment using its existing local
rule checks; the derived builders in `PRALogic.CompactLogic` expand to those
rules rather than extending the trusted calculus. In the direct regression
run the two tactic-case certificates have 216 and 152 tokens. The registered
conjunction has 143 tokens, its downstream projection 200, and the downstream
equivalence projection 183. These are actual accepted token streams, not
estimates from source proof size.

The separate semantic proof frontend accepts additional verified basic order
laws, including transitivity and irreflexivity; those particular laws are
not claimed to have portable compact certificates from this release.
Formula inspection is quantifier-free after the outer model variables and
proof premises: the explicit existential negative test is rejected and
creates no checked artifact. This does not claim arbitrary propositional
tactics, unbounded quantified proof reification, or all Lean arithmetic
proofs are supported.

## Statically bounded two-value recursion

The same ordinary definition API now also lowers a two-predecessor
course-of-values body without rewriting the source recurrence. For example,
the old negative `BrecTests.earlier` regression is now positive:

```lean
import LeanToPRA

def earlier : Nat → Nat
| 0 => 0
| 1 => 1
| n+2 => earlier n + earlier (n+1)

pra_compile_nat_operation earlier
#check earlier_pra_operation
#check earlier_pra_program
```

The generator emits a single original PR recursion over a paired state.
At index zero the state is the pair of the first two values, and
a transition replaces `(a,b)` by `(b,step(i,b,a))`. The output is the
first projection. The new intrinsic `PRALogic.TwoHistory` proves its zero,
one and two-step equations in **every** PRA model using the original
pair/projection laws. The ordinary source interpretation is independently
proved by `twoBrec` and `twoBrecProgram`, including tail-independence
for all older results, rather than assuming it from the syntactic match.
The one-value optimization is retained as the first attempt.

The original test checks exact source agreement for every natural-number
input and ordinary literal PRA derivability of the zero, one and successor
equations via `pra_register_nat` and the checked model equations. A
downstream ordinary proof reuses the registered equation and compiles
automatically. As a small smoke test, the original PR evaluator and source
both return `[0,1,1,2,3]`. The paired recurrence tests use the semantic
proof-artifact backend; they do not claim a portable token certificate
for the general pairing projection laws.

The optimized two-value fallback requires two initial expressions
independent of the earlier-results tail and a nondependent Nat step
inspecting at most the two most recent recursive values. Larger fixed
windows use the following common construction.

### Fixed finite windows

The old negative `BrecTests.tooFar` regression is now also positive,
with the source definition unchanged:

```lean
def tooFar : Nat → Nat
| 0 => 0
| 1 => 1
| 2 => 2
| n+3 => tooFar n + tooFar (n+1) + tooFar (n+2)

pra_compile_nat_operation tooFar
#check tooFar_pra_operation
#check tooFar_pra_program
```

The new intrinsic `PRALogic.FiniteWindow` represents a nonempty fixed
window by a newest-first vector of original nested PR pairs. Its
`valuesZero`, `valuesSucc`, `outputRead`, `outputInitial` and
`outputWindowStep` theorems are uniform in every external finite width
and in every PRA model. The compiler tries the optimized one- and
two-value cases before the common finite-window representation.
It reads the actual equation compiler's body at finite candidate
widths, using a budget derived from its syntax (extendible via
`pra.windowExtraFuel`); there is no built-in maximum window width.
The kernel then verifies the exact finite initial values and that
the later step is independent of the older-results tail. The
`windowBrecProgram` theorem derives the original standard-source
equality for every input, without trusting the syntax recognizer.

The test suite accepts the unchanged three-value definition and a
distinct four-value definition with a captured Nat parameter. The
original three-value step has exact literal PRA derivability through
its checked all-model source equation. The dynamically indexed
well-founded recursive definition remains an actual negative test,
with no cache entry. This is a statically finite window compiler,
not general course-of-values or arbitrary well-founded recursion
reification. The recurrence artifact is a checked semantic
derivability proof; no portable compact token certificate is claimed
for general packed-window projection laws.

## Compositional finite data

`LeanToPRA.CompositeRepresentation` supplies literal primitive-recursive
guards for Booleans, products, options and finite lists, using the existing
canonical pairing and packed-word encoding. Typeclass inference composes
these dictionaries automatically. For example, no new encoding is needed
for a graph annotated with an optional list of vertex indices:

```lean
import LeanToPRA.CompositeRepresentation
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

Every nested decoder rejects invalid numerical codes. The PR guard agrees
with the full validity predicate, including malformed element encodings.
The generic word guard scans precisely the actual finite packed word; it
does not assume that its input is well-formed.

`LeanToPRA.HeterogeneousOperations` gives a finite-arity operation dictionary
with a potentially different represented input type in each argument and
an independently chosen output representation. Its literal PR program
has a model-uniform readback and exact standard encoding law. The
`resultGuard` and `resultDecode` theorems supply the reusable result
contracts; the prior homogeneous operation dictionary embeds unchanged.
The ordinary Nat proof-term frontend remains the first automatic
frontend; these representation/operation dictionaries do not claim
automatic proof compilation for arbitrary Lean structures or functions.

The regression suite checks nested graph and list round trips, invalid
Boolean elements in lists/options/products, and a heterogeneous Boolean/Nat
pair constructor. It also runs the independent quantified PRA checker
tests, including variable-binding and arithmetic rejection. The combined
PRA/Stock build passed 434 jobs under strict settings.

## Actual quantified proof data

```lean
import LeanToPRA.Quantified
import LeanToPRA.RunPlusAcceptance

pra_compile_nat_sentence Aperture.Code.runPlus
#check Aperture.Code.runPlus_nat_sentence.derives
```

This composes the automatically generated compact proof with the
quantified first-order proof rules and binds its free numerical slots.
The exact result is a `Quantified.Certificates.Checked` object. The
matrix leaf retains the original portable tokens and checks the exact
requested judgment using the compact checker; it never expands a shared
matrix proof into a full tree. The outer formula comparison uses
structural equality, not enormous recursively paired formula codes.

The checked `allI`, `allE` and `exI` constructors also let a caller
compose quantified derivations explicitly, including existential witnesses
given as actual PRA terms. The test suite contains an automatic universal
closure of the original `runPlus` proof and a literal quantified proof of
`∀ n, ∃ m, m = n` with a compact matrix leaf. This is not an automatic
compiler for arbitrary nested quantified Lean proof terms.

The integrated suite now passes 438 jobs. The separately published PA
reflection capability remains checked against this extended certificate
system.

## Reusable compact arithmetic proof schemas

The ordinary proof compiler now reuses literal checked tables for
addition's left-zero, left-successor, commutativity and associativity
laws, including instantiation at compound terms. The tables use the
original PR computation equations and the actual quantifier-free
induction rule. The compiler independently checks each instantiated
portable token stream against the requested matrix.

The portable token checker also has a proven equivalent single-decode
implementation, `tokenCheckForFast`. The public acceptance theorem still
states the original `tokenCheckFor` judgment; the kernel evaluates the
equivalent faster computation. This is a change to the implementation,
not to which proof codes the original checker accepts.

More complex arithmetic lemmas may still be supported by model-uniform
derivability without a practical materialized token certificate. For
example, multiplication commutativity is supported as a model-uniform
derivation; a portable compact certificate for that law is not claimed.

The combined strict PRA/Stock build passed 444 jobs, including the
arbitrary fixed-window tests and the portable addition certificates.
