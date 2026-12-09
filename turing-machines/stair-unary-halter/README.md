# Stair: a six-state unary halter beyond PA

**Mira Cult**

This Turing machine halts on every unary input, including the empty input. Peano arithmetic proves that its unary totality would imply the consistency of PA. Thus, if PA is consistent, it cannot prove the machine’s unary totality, by Gödel’s second incompleteness theorem.

![The full six-state, six-symbol transition table, with the explicit halt highlighted](atlas.svg)

## Exact machine and inputs

The [literal table](machine.tm) has six working states, six tape symbols, and 30 defined arms. Start in state 0 on the blank immediately to the left of a run of $n$ ones, with the rest of the tape blank. For $n=0$ the tape is blank. The unique explicit halt reads blank in state 1, writes 4, moves left, and halts. An undefined arm is not counted as this halting event. This is the original guarded unary machine, not the first-cell wrapper, the optimized 28-arm unary halter, or the blank-start Stair beeper.

## What Lean proves

- **Unary totality:** `Stair28.UnaryBattleTotal.halts_on_every_unary_input` supplies a time at which the literal guarded run executes its halt for each natural number.
- **The PA-internal implication:** [`Stair28ToConPA.original_stair_unary_total_implies_ConPA`](lean/Stair28ToConPA.lean) has type `BeeperPA.Spec.PA.Derives (.imp Stair28.SeededUnaryPA.total StairCore.ObjectCon.ConPA)`. It proves that the displayed formula has a derivation in the pinned Hilbert formulation of PA, not just that an implication holds in Lean. Here `ConPA` is the arithmetical sentence that denies the existence of a numbered proof of contradiction in that calculus.
- The unprovability conclusion above is the conventional application of Gödel’s second theorem to that derivation. It is not a separately checked Gödel-II theorem in this package. The package does not claim that PA proves the converse, or that this is a minimal machine.

## Why the consistency implication holds

1. The machine-specific half interprets guarded unary traces as finite clock computations. It uses radix-7 tape coding and the word-rewrite evolution to obtain, inside PA, termination of a Hardy iteration starting at the $(n+3)$-fold tower of $\omega$ with argument $n$, for every $n$. This is `PAKit.CNF.H_Hardy`, the precise shared statement between the proofs.
2. The reusable half maps a hypothetical Hilbert derivation of contradiction to a coded infinitary derivation. Buchholz-style cut reduction gives a decreasing ordinal measure. Hardy termination rules out the corresponding closed contradiction derivation. All of this reduction is internal to PA; it does not assume PA soundness or the desired consistency statement.
3. The top-level Lean theorem composes those two object-level implications.

The [Buchholz notation-system paper](https://doi.org/10.1007/BF01621472) and [Beklemishev’s Worm Principle](https://homepage.mi-ras.ru/~bekl/Problems/gpa5.html) are the proof-theoretic sources. The particular machine, formalization, and release are by Mira Cult with AI assistance: Google Gemini developed the final internal-PA proof; OpenAI assistance prepared the earlier machine proof work and checked the release.

## Verification

Use Lean 4.33.1 and run the package’s cold verifier. It validates the source digests and checks the exact theorem types and transitive Lean axioms. The internal implication and its two component theorems use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The package contains source, not cached build products.

```sh
bash check.sh --jobs 2
```

Run from this directory, with Lean 4.33.1 and Python 3.9 or later. No separate checkout or build cache is needed. `bash check.sh --verify-only` checks source identity without compiling. The [source manifest](verification/SOURCE.tsv) pins the complete closure; [provenance](PROVENANCE.md) and [attribution](ATTRIBUTION.md) record input semantics and reused sources. Warnings are errors in the 55 new proof modules and theorem audit. The pinned upstream dependencies are checked at `--trust=0` without that extra warning policy.
