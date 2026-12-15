# Buchholz beeper Lean package

This package contains just the machine-specific verification. The reusable
[Lean libraries](../../../lean/README.md) are separate local Lake dependencies.

- [`Main.lean`](BuchholzBeeper/Main.lean): literal parser bindings, the
  infinite-beeping and two-sided independence theorems, and their semantics.
- [`Machine59`](BuchholzBeeper/Machine59): the exact tables, tape encodings,
  phase proofs, and simulations for the 59-state machine and its 60-state reference.
- [`build.sh`](build.sh): warning-failing build, byte and SHA-256 comparisons
  with both published tables, and a programmatic endpoint axiom audit.

From this directory, with [Lean 4.33.1](lean-toolchain), Lake, Python 3, and
`sha256sum` available, run:

```sh
sh build.sh
```

There is no Mathlib dependency. See the [main writeup](../README.md#what-lean-proves)
for the precise theorem statements and the distinction between Lean and the
object theory.
