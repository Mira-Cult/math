# Mathlib primitive-recursive functions and literal numerical code

An optional bridge to the intrinsic arithmetic-coding package. The
[PrimrecBridge](ArithmeticCodingMathlib/PrimrecBridge.lean) provides
`Aperture.ComputabilityBridge.literalPR` and `literalPR₂`, deriving
actual arity-indexed code witnesses from Mathlib's primitive-recursiveness
predicates. The syntax and interpreter are the shared arithmetic-coding ones.

Lean 4.36.0, Mathlib v4.36.0. Use the targeted mathlib cache for
`Mathlib.Computability.Primrec.List`; then `lake build`.

[`CertifiedDiagonal.lean`](ArithmeticCodingMathlib/CertifiedDiagonal.lean)
provides the generic finite proof/program square diagonal. Given a
primitive-recursive verifier whose accepted program indices are total,
it uses Mathlib's actual universal evaluator to produce a computable
maximum-plus-one function which eventually strictly exceeds every
certified program. It does not presume a soundness proof for a particular
object theory.
## Explicit independent universal partial-recursive code

[ExplicitUniversalMachine.lean](ArithmeticCodingMathlib/ExplicitUniversalMachine.lean)
defines an executable Mathlib Code AST using a literal primitive-recursive
finite evaluation-receipt checker and ordinary unbounded minimization.
The theorem `explicitUniversalMachineExact` proves equality with the
independent Mathlib partial evaluator for every numerical code and input,
including nontermination. Soundness is induction on receipt size;
completeness is induction on actual bounded evaluation fuel and code.
The new `ExplicitCodeProgram` library supplies direct composition,
binding, indexed application and numerical closure/curry constructors.
The universal implementation is deliberately simple, not a complexity
claim; its raw numerical receipt enumeration can be expensive.

## Conservative fast bounded interpreter

[`FastUniversalFuel`](ArithmeticCodingMathlib/FastUniversalFuel.lean) executes
the exact ordinary Mathlib Code syntax by nesting-depth fuel rather than by a
bound on every encountered natural number. It stops at the first failure
or exhausted fuel, including inside minimization. `fastFuelSound`,
`fastFuelMono`, and `fastFuelComplete` establish exact partial semantics;
`universalFastExact` identifies its eventual successful output with the
independently constructed universal receipt machine. It does not alter the
machine's mathematical definition or imply a general runtime bound.

`CertifiedCeiling` interprets the shared arithmetic `adjoinTop` comparator as the ordinary lexicographic sum with one greatest point and proves strict nonattainment of the supremum for any sound certificate predicate closed under that concrete code. The original ACA0 proof closure is instantiated separately in the PRA-L2 bridge.
