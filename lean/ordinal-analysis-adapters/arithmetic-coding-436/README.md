# Shared literal primitive-recursive ABI

A thin adapter between the intrinsic arithmetic-coding library and the
ordinal-analysis numerical realization interface. The index is an
actual serialized PR syntax tree; the shared executable decoder checks
arity, rejects malformed trees and evaluates the selected program.
Theorems establish exact parity with the original serial encoding.
This package depends on neither a source theory nor an ordinal notation.

Build with Lean 4.36.0: `lake build`.
