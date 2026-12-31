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
