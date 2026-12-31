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
