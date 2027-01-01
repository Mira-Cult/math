# Literal Pi¹₁-CA₀ proofs of finite Buchholz cutoff well-foundedness

This optional adapter combines the actual finite-ID proof trace with
the actual Pi¹₁-CA₀ object calculus, rather than transferring only a
semantic validity result.

The source trace is `finiteCutProofTrace m k hm (rowAtom m (.var 0))`.
Every one of its arithmetic leaves belongs to the independently
verified `ArithmeticReady` inventory, discharged by exact
quantifier-free PRA derivations. WitnessClosing evaluates the selected
PR Skolem terms by literal object-level arithmetic graph totality.
MatrixClosing and ReadyClosing prove the quantified matrix and trace
transfer. TemplateGraphDerives, TagGraphDerives, NatTagGraphDerives and
AtomGraphDerives verify actual numerical atom translation, including
the special equality and natural-order tags and the source's reversed
generator argument convention. All earlier accessibility rows are
introduced by their literal Pi¹₁ comprehensions and discharged.

The public endpoints in `ParameterFreeReaders.ObjectID.Named` are:

- `finiteCutPi11Derives m k hm`: the original Pi¹₁-CA₀ derives
  `cutFormula m k`, the progressive-subset induction sentence for the
  genuine legal numerical cut below D₀(B(m,k)). There are no residual
  arithmetic derivation premises.
- `cutFormulaFullMeaning` and `cutActualMeaning`: the sentence's
  independently verified full standard semantics is exactly
  well-foundedness of the original legal numerical comparison; it
  uses the existing verified `cutNotation m k` without substituting
  an alternative order.
- `finiteCutPi11Certificate`: existence of an accepted original
  Hilbert certificate for each positive m and natural k.
- `finiteCutPi11ObjectWF`: the standard OrdinalAnalysis ObjectWF
  capability, selecting that certificate noncomputably. It does not
  claim executable proof-data extraction.

The proof concerns each fixed finite cut, uniformly at the meta-level.
It does not assert Pi¹₁-CA₀ proves a single internal all-cut
well-foundedness sentence, nor does it establish the whole-system
ordinal comparison by itself. The finite-ID realization, ordinary
semantic Buchholz benchmark, and exact lower and upper comparisons
are separate results in their corresponding libraries.

## Original parameter-free chronological history

For every original closed typing derivation `h : Typed [] t A` and
primitive-recursive operation `p : PR 3`, the original chronological
padded history comparison has a literal Pi¹₁-CA₀ well-foundedness
derivation. In namespace `ParameterFreeReaders.Buchholz.ID.Candidates`:

- `originalTypedHistoryWO p h` and
  `originalLevelTypedHistoryWO p h` are actual original-calculus
  derivations of `originalHistoryWOFormula p t`. No arithmetic leaf,
  source proof, semantic truth, or alias-candidate premise is supplied
  externally.
- `originalHistoryCompareFullMeaning` independently verifies that this
  exact formula means well-foundedness of the original padded history
  comparator, not merely of the augmented order or a conventional bound.
- `originalTypedHistoryCertificate p h` gives existence of an accepted
  original Hilbert certificate. This is not a claim of efficient or
  primitive-recursive proof-code synthesis.
- `originalTypedHistoryObjectWF p h` packages that accepted proof with
  the exact original order and full formula meaning in the standard
  OrdinalAnalysis ObjectWF interface.
- `originalTypedHistoryProofFamily` is the literal proof-existence family
  on `OriginalReaderInput` (a PR operation and an actual closed original
  typing derivation).

The proof uses the finite typed derivation, ordinary positive
accessibility rows, literal finite proof-producing alias witnesses
(including mixed variance), compressed history accessibility, and
arbitrary-PRA-model correctness of the concrete arithmetic leaves.
The fixed-expression result is meta-level uniform and does not assert a
single internal Pi¹₁-CA₀ proof of all original history well-orders.
The existing conventional rank bounds and exact spectra remain separate
theorems in the reader libraries.

The explicit named language has the same literal fixed-history result:
`originalNamedHistoryWO p bank h` accepts any acyclic declaration
list and actual closed `PositiveTyped` derivation, not just declarations
produced by the original naming compiler. Its companion endpoints
are `originalNamedHistoryCertificate`, `originalNamedHistoryObjectWF`,
and `originalNamedHistoryProofFamily` (indexed by `NamedReaderInput`).
