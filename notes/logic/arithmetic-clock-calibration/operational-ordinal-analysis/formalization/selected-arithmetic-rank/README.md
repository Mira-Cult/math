# Selected arithmetic-reader ordinal upper

This is the checked upper inequality of Article 2, Theorem 6.1
for the actual selected arithmetic policy, including the original
first-order graph-equation compiler and arithmetic-comprehension compiler.
It is not an upper bound for unrestricted grade-zero controller plays.

The proof erases numerical values to one ground value in an independent,
simply typed infinitary CPS term. Each numerical recursion becomes a
countable choice between finite iteration counts; an oracle request
is overapproximated by a countable choice of finite cache-fill lengths.
These are upper branches: the exact actual cache tree with unchanged
reply digits and actual first-failure semantics simulates in the
constructed tree, proved by induction on original Eval and typing
derivations. The upper construction is not an exact tree re-encoding.

The overapproximating term has a finite type-degree ceiling and
ordinal syntax rank below epsilon-zero. Every unrolled numerical
iteration has finite syntax rank at the same ceiling, so its
countable choice costs at most omega before surrounding constructors.
The independently verified
[InfinitaryTyped normalization theorem](https://github.com/Mira-Cult/math/tree/main/lean/laver-ordinal-mathlib/InfinitaryTyped)
gives the strict ordinal bound of the evaluated ground term. It
eliminates finite type degrees by beta passes, each raising syntax
rank at most to omega to that rank. It is reused unchanged.

The original selected controller policy gives the actual full tree
between the chronological tree Q and a finite waiting extension of
its dilation. That dilation has ordinary rank at most omega times
rank Q. Thus the full selected rank also lies below epsilon-zero,
without a uniform bound on private chain lengths.

## Exact endpoints

- ArithmeticCPS: typed infinitary CPS upper term, indexed by the
  actual addressed source typing derivation with no openings.
- ArithmeticReplay: exact chronological cache composition and finite-fill simulation.
- ArithmeticRelationBase: exact typed value/continuation relation and bind/iteration evaluations.
- ArithmeticSimulation: compileSound for every actual source Eval derivation;
  actualCacheBound for exactly Cache.reader e w.tree [].
- ArithmeticBounds: compileGood, closedGood, closedRank; finite type ceiling
  and strict ordinal upper via existing typed normalization.
- SelectedPhysicalRank: selectedRankBound from original wait/dilate simulation.
- SelectedSourceRank: cacheStrict, sourceSelectedRank, printedSelectedRank,
  printedOrderRank.
- SelectedReaderRank: readerCacheRank, readerInstallRank for the exact
  canonical installation, readerPrintedRank, readerPrintedOrderRank for
  the actual Reader type common to both compilers.
- SelectedCompilerRank: paCompilerRank and acaCompilerRank for actual
  successful checked compiler outputs; both exact OrderRank and CacheRank
  corollaries. Every admitted width is quantified.

The exact visible rank of an accepted reader for a supplied strict linear
well-order comparator is that comparator's ordinary order type
(printedOrderRank, readerPrintedOrderRank). The full selected rank is at
least this type. This uses the original checked first-failure theorem for
the actual cache, not a new rank name or modified comparator.

The cofinal lower in Theorem 6.1 additionally requires actual admitted
source proofs whose PR comparison orders are cofinal in epsilon-zero.
The paper constructs them using the finite PA transfinite-induction
template, literal tagged graph equations for PR programs and corresponding
ACA0 graph representation. That whole original source proof family is
not yet kernel checked here. These rank theorems do not discharge it.

## Reproducible strict replay

Use Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The
archived exact compiler is published as
[aca-compiler](https://github.com/Mira-Cult/math/tree/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/aca-compiler)
and the PA adapter under the sibling [pa-stock-reader](../pa-stock-reader).
Build the generic OrdinalAnalysis package with the same Lean release
and compatible Mathlib dependencies.

Run replay_rank.py with archive path, PA adapter directory,
public lean/laver-ordinal-mathlib source directory, new empty isolated
build path, Lean binary, and a colon-separated list of built Mathlib
dependency and generic OrdinalAnalysis module paths. Add --plan
to check all source hashes and exact dependency closure without compiling.

The legacy flat archive and modern GradedClocks library have overlapping
module namespaces. The script creates one compatibility import and
takes the exact public TreeOrdinalInterpretation.lean while removing
only the unrelated modern positionRank theorem (the old archive does
not define position). Rank, simulation monotonicity, segment bounds
and descentRank remain byte-identical to the public proof. All four
InfinitaryTyped modules are verified by hash and reused unchanged.
The script does not download or alter any repository.

## Verification receipt

Fresh strict 607-module archival and PA compiler closure passed. The
shared rank normalization modules were checked against the exact legacy
ABI (one compatibility import); the nine new modules passed strict
replay. All axiom reports use only standard Lean axioms. The verified
source planner selects precisely 622 combined modules. No added axioms,
sorries or unsupported source theorem assumptions are used in these
upper-rank and exact order-rank transfer results. The lower cofinal
source-proof family remains separate.
