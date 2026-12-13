# Krzyż’s coefficient conjecture: Palomar snapshot

Mira

For every positive integer n, the nth Taylor coefficient of a zero-free holomorphic function bounded by 1 on the unit disk has modulus at most 2/e. Equality holds exactly for the functions

    f(z) = ζ exp(−(1−(εz)ⁿ)/(1+(εz)ⁿ)),   |ζ| = |ε| = 1.

The constant is attained even when the upper bound on the modulus is strict. These are the two declarations in [Challenge.lean](Challenge.lean). It imports only Mathlib. [Solution.lean](Solution.lean) imports the substantive formalization included here and proves the matching declarations.

The proof obtains an extremizer with finite atomic Herglotz data, selects a configuration whose boundary phase slope crosses the target in every gap, and uses an inverse phase and an Abel comparison to express the coefficient deficit as a sum of nonnegative terms. Rigidity in the model comparison gives all equality cases.

[Companion paper](https://github.com/Mira-Cult/math/blob/e2fba9cc7027dd626d7afa2b5501736a5fbe2197/notes/analysis/krzyz/paper/paper.pdf) · [Original proof and reader’s guide](https://github.com/Mira-Cult/math/blob/e2fba9cc7027dd626d7afa2b5501736a5fbe2197/notes/analysis/krzyz/README.md)

The core Lean modules are copied unchanged from Mira-Cult/math commit `e2fba9cc7027dd626d7afa2b5501736a5fbe2197`, under the original MIT terms. This branch contains only the Krzyż proof and the Palomar entry point. It is not meant to be merged into the multi-project repo’s main branch.

```sh
lake build
lake comparator --config comparator.json
```

The Palomar preflight workflow uses its pinned verifier and independent kernels.
