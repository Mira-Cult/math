# Finite Veblen normal forms

This is an intrinsic, calculus-independent notation system for the
ordinary ordinal interval below Γ₀. A raw expression is zero or
`add a b t`, denoting φ_a(b)+t. Normal forms have nonincreasing
principal summands and require b < φ_a(b), excluding redundant
fixed-point names.

[Syntax.lean](VeblenOrdinals/Syntax.lean) proves actual executable
three-way comparison and normal-form checking, exact ordinal
interpretation, uniqueness of codes, and representation of **every**
ordinal below Γ₀. The executable smart addition and Veblen operations
preserve normal form and have the stated ordinal values. The proof
uses Mathlib's independent Veblen functions, inverse Veblen functions
and ordinal logarithm, not programs, games or proofs of a source theory.

[RawCoding.lean](VeblenOrdinals/RawCoding.lean) supplies a bijective natural code and literal PR legality and comparison with exact parity to the executable symbolic syntax.

Lean 4.36.0, Mathlib v4.36.0. Build with `lake build`; the
[ATR₀ notation benchmark adapter](../ordinal-analysis-adapters/veblen-436/)
uses the exact legal carrier and comparator. Calibration against the
object theory is a separate result.

## Intrinsic successor, limit and cofinality operations

`Fundamental` proves the exact nonzero-limit test against Mathlib
`IsSuccLimit`, the actual syntactic successor and its ordinal value, and
the canonical Γ₀ tower obtained by iterating φₐ(0).
`OperationCoding` gives literal PR code realizations of successor,
the limit predicate, addition, Veblen application, the tower, and an
increasing cofinal sequence at each legal limit. The last uses bounded
code scanning with syntactic succession (not a specified traditional
fundamental-sequence convention).
