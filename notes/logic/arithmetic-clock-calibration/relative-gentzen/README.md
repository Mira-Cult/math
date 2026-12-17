# Relative Gentzen elimination and graph-clock accounting

**[Download the complete Lean sources](relative-gentzen-lean-4.36.0.tar.gz)** · [Return to the graph-clock calibration](../README.md)

The linked theorem files are mirrored for browsing. The entry file has added scope comments; its declarations and proof bodies are unchanged. Build from the frozen archive, which contains the exact audited source dependency closure.

This separate Lean package accompanies the relative Gentzen theorem in
Graph Clocks for Finite-Order Arithmetic, by Mira with OpenAI and Gemini
research and formalization assistance. It is independent of the package
proving contradiction-to-descent in object-language PRA.

Start at [GentzenSocketConsolidated.lean](src/GentzenSocketConsolidated.lean).
**Gentzen.Reducer.Mix.Meter.consolidated** covers a checked closed derivation
of the canonical well-ordering sentence at a fixed finite sort ceiling.
It relates a relative normal proof of the same exact ordered sequent to a
padded launch that pays for the selected proof operations and its stock
printout. An a priori primitive-recursive reserve works uniformly from
a bound on structural size. The padding leaves the visible first failed
comparison and replies unchanged. It does not claim preservation of the
entire physical trace or elimination of every stock cut.

- [GentzenSocketSweep.lean](src/GentzenSocketSweep.lean) and
  [GentzenSocketStrata.lean](src/GentzenSocketStrata.lean) implement the
  rank sweep and its accounting.
- [GentzenSocketGuardedPrint.lean](src/GentzenSocketGuardedPrint.lean)
  and [GentzenSocketLiveOn.lean](src/GentzenSocketLiveOn.lean) check the
  metered printout and continuation.
- [GentzenSocketExamples.lean](src/GentzenSocketExamples.lean),
  [GentzenSocketStrataTest.lean](src/GentzenSocketStrataTest.lean), and
  [GentzenSocketSpoolTest.lean](src/GentzenSocketSpoolTest.lean) contain
  fixtures. Their costs are examples, not general lower bounds.

The relative calculus retains prescribed theory-use rules and fresh
comprehension-name rules. Their stock readback may have supplier cuts.
The tariff measures proof operations, not host runtime or bit complexity.
The separate scheduler extension and in-PRA numerical launch theorem
are not in this artifact, and the full reducer is not asserted in PRA.

### How to read the Lean conclusion

`k` is the fixed finite ceiling, `i : Target.Input k` specifies the checked closed canonical well-ordering input, and `small` is the structural-size hypothesis. `consolidated` returns two launch-size inequalities and a `Settlement` for the staged output and its receipt. The stock sequence is checked in `Ctx.empty k` against `Payment.Claim i`. `Relative` is a specific normality predicate, not literal absence of every Stock Cut. The advance and print are paid on the specified padded run; this is not a bound for arbitrary strategies. See the [paper and FAQ update](https://github.com/Mira-Cult/math/pull/72).

## Standalone replay

Verify and extract the download in a fresh directory, then replay:

```sh
printf '%s  %s\n' 'f302990d800744c7984060b0894847c2c5908996af934a2d5b3d2ffa5750502a' 'relative-gentzen-lean-4.36.0.tar.gz' | sha256sum -c -
tar -xzf 'relative-gentzen-lean-4.36.0.tar.gz'
cd 'relative-gentzen-release'
```

```sh
python3 -B check.py --verify-only
python3 -B check.py --lean /path/to/lean-4.36.0/bin/lean -j 4
```

The first command checks bytes, not Lean derivability. The second builds
sources into a fresh temporary directory with kernel trust zero and
warnings as errors and checks the axiom probes. It uses official Lean
4.36.0 and Python 3.9 or newer; no private checkout or prebuilt project
modules are needed.

The exact frozen closure is 419 pinned dependencies plus 191 local
modules. Its combined source manifest SHA-256 is
`83fe19e86c780c2aede177271ebc773b9723d007b7ef2fc5bea48a3f6c9fdb4a`.
Earlier cold replay of these Lean inputs reported 665 axiom probes,
including repeats. The clock dependencies include the
[public graph-clock release](https://github.com/Mira-Cult/math/tree/4e876b78190cedcc96378c66e21922b43d72aff0/notes/logic/arithmetic-clock-calibration).
