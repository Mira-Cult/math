# An optional BM4 proof of closed Z₂ normalization

The main clock calibration does not use this package. Here the published
well-ordering of the generated Bashicu matrices supplies the descent
argument for a different machine: a compiler and evaluator for closed
proofs in two-sorted arithmetic. Both statements concern the same
evaluator, started with an empty store.

## Reader’s guide to the Lean formalization

**[PublishedBook.source](Published.lean#L7)** starts with any finite proof
accepted by [the checker](model/01-source.lean.in#L256) with empty context,
empty antecedent and exactly one conclusion `a`. Its
[compiled input](model/09-ingress.lean.in#L1021) produces a certified
*Book*, a table of code and checked links. Execution reaches the observer.
For some natural number `n` and result `res`, the actual
[fuel evaluator](model/04-runtime.lean.in#L1753) started with fuel `n+1`
returns `.ok (n,res)`. No successful compilation or termination premise
is required. See [the exact proposition](model/10-claims.lean.in#L19).

**[PublishedBook.book](Published.lean#L8)** applies to every certified
Book for the same checked proof. It gives
[observer arrival](model/04-runtime.lean.in#L2116) and the same conclusion
guarantee. In both theorems [`SoundAt a`](model/10-claims.lean.in#L6)
excludes absurdity; if `a` asserts a numerical equality, the two closed
terms have equal values. This is not a truth predicate for all formulas.

### Where the order enters

1. [Goucher’s exported theorem](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Equality.lean#L13)
   is `Z2BM4.bm4WellOrdered : StrictWellOrder GeneratedArray GeneratedStrictDescent`.
   The proofs in [Published.lean](Published.lean) import that declaration.
   [PublishedMatrix.lean](PublishedMatrix.lean) uses the smaller public
   import and `Z2BM4.RowReflection.matrixWellOrder`, which the exported
   theorem reuses.
2. [`LegacySeed.Raw.expandEq`](BookBridge.lean#L204) identifies the two
   list computations of expansion on every raw matrix. For a Book with
   budget `V`, [its initial matrix](BookBridge.lean#L62) is the expansion
   of the seed of height `V+3` with parameter `V+2`. Starting at that
   seed, [the registration lemma](BookBridge.lean#L246) lifts another
   expansion with the same parameter into the generated subtype. A
   changed array gives a nontrivial descent.
3. [`LegacySeed.fromUpstream`](BookBridge.lean#L260) pulls back accessibility
   and covers nonempty finite paths. This supplies exactly the premise of
   [the Book normalizer](model/19-normalize.lean.in#L1201).
   [BookExport.lean](BookExport.lean#L28) combines this with
   [compiler totality](model/13-compile.lean.in#L1659) and
   [fuel readback](model/19-normalize.lean.in#L1157).

The normalization result uses neither the equality of ordinal suprema
`Z2BM4.z2_eq_bm4` nor `fixedHeightCovers`. It does not equate Goucher’s
recursive presentations with Hilbert proofs of a minimum principle to
the strict primitive-recursive presentations with proofs of no descent
used for the clock. There is no simulation of the native clock by BM4.

## Reproducing the proof

This directory is a standalone Lake package on Lean 4.33.0-rc1. It has
no default targets. Ordinary `lake build` does **not** check the proof or
install Goucher’s project. Use Git, Elan and Python 3.10 or later. From
this directory first verify the local source alone:

```sh
lake script run verify --assemble-only
```

For the full proof, prepare a fresh checkout of
[apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c)
and its pinned library dependencies, then invoke the verifier:

```sh
up=$(mktemp -d)/z2_eq_bm4
git init -q "$up"
git -C "$up" fetch --depth 1 https://github.com/apgoucher/z2_eq_bm4.git \
  9bd7bb00bf9f6f191be45704c38b9f019278765c
git -C "$up" checkout --detach FETCH_HEAD
(
  cd "$up"
  lake exe cache get Mathlib.SetTheory.Ordinal.Family \
    Mathlib.Computability.Primrec.Basic Mathlib.Computability.Primrec.List \
    Mathlib.Computability.RE Mathlib.Logic.Equiv.List Mathlib.Logic.ExistsUnique \
    Mathlib.Logic.Godel.GodelBetaFunction
)
lake script run verify --upstream "$up"
```

The [verifier](check.py) checks the compiler revision, upstream checkout,
tracked imports and package revisions from the
[upstream lockfile](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/lake-manifest.json).
With fresh temporary objects it checks 216 upstream and seven local
modules in dependency order using
`lean -j1 -DElab.async=false -s262144 --trust=0`. The Mathlib dependencies
come from the cache. Use disk-backed `TMPDIR` if space is tight; the
large Book module can run for several minutes without printing progress.
Both exported results report exactly `propext`, `Classical.choice` and
`Quot.sound` via `#print axioms`. The [dependency audit](PublishedAudit.lean)
checks the local proof paths to the named import, stopping at upstream
modules; the [origin audit](PublishedOrigin.lean) checks the modules
that supplied the declarations.

* `--matrix-only` checks the smaller public import (23 upstream and
  four local modules). It skips the alias and the final two audits.
* `--checked-inputs DIR` trusts existing `DIR/BookModel.olean` and
  `DIR/Z2BM4/...` objects and rebuilds the clients only. This is **not**
  a clean check. No such objects are distributed.

## Source layout and attribution

The [model directory](model/) contains the complete local Lean source
of one module, not 19 separate imports. The files are split at line
boundaries. Concatenate their bytes in [manifest order](model.sha256)
without inserting separators. The result is `BookModel.lean`, 1,793,889
bytes, SHA-256:

```text
0438483f2c550186d7196f0ff218d14a882787617825697f9a3ef572780e1175
```

For example, on a system with `sha256sum`:

```sh
sha256sum -c model.sha256
LC_ALL=C; export LC_ALL
cat model/*.lean.in | sha256sum
```

The [interface digests](interface.txt) separately fix the 372,148-byte
runtime section and seven declarations, including the two claims and
the evaluator. The source is the portable projection of the closed
Book development, not a rebuild of every original project file. It
retains private helper scope in a single module. The local comparison
of matrix parents explicitly splits two optional entries so the proof
works across module boundaries.

This package does not redistribute the external project or its proofs.
See [the project’s attribution](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/README.md#L38)
to Rachel Hunter and to EgoFakeFantasy and the contributors to
BMS-Well-Ordering-Lean. The imported Foundation sources retain their
[Apache 2.0 license](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/Foundation/LICENSE)
and [upstream notices](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/Foundation/NOTICE),
including the YesMetaZFC attribution. Those notices have their stated
scope; they are not a license for unrelated sources.
