# Executable Stock-to-guarded cut elimination

**Mira, with assistance from an OpenAI assistant**

Given a finite Stock derivation, can we construct a cut-free proof without searching for one? Yes, in the **enriched guarded target calculus**. The compiler takes a finite sort context and a Stock proof. It checks the proof, compiles it to the prescribed signed sequent, and computes a literal cut-free proof tree of that sequent.

## Exact statement

Let `c` be a sort context with `1 < c.length`, and let `p` be a Stock derivation. If `Z3Source.infer c p = some q`, then `RichGentzen.Stock.run c p` returns `some t`. The checker verifies that `t` proves exactly `RichGentzen.translate c q` at the same ceiling. The translation keeps the ordered antecedent and succedent, converts them to signed formulas, and adds the guards for the free names. The output datatype has no Cut constructor. No closedness, arithmetical conclusion, or canonical well-ordering shape is required.

The same definitions and theorems quantify over all finite ceilings of at least two sorts, including open and mixed-conclusion sequents. This covers the static finite-proof union Zω: each input proof has a finite ceiling. The compiler rejects smaller ceilings and proofs rejected by the source checker.

This is neither cut elimination in the unchanged Stock syntax nor a metered replay of the original evaluator. The compiler preserves the translated **judgement**, not the original order or occurrence of queries, uses of proof arguments, or replies. It does not compute a proof-to-runtime budget or identify an additional ordinal.

## Reader’s guide to the Lean formalization

- [`Z3Source.lean`](src/Z3Source.lean): source syntax and executable inference. [`RichReadback.lean`](src/RichReadback.lean) specifies the guarded translation, and [`RichStockTranslate.lean`](src/RichStockTranslate.lean) verifies its typing. [`RichStockDerive.lean`](src/RichStockDerive.lean) establishes the interpretation of a checked derivation.
- [`RichStockExport.lean`](src/RichStockExport.lean): **`RichGentzen.Stock.succeeds`** characterizes when `run` returns an output. **`RichGentzen.Stock.correct`** proves that each returned tree passes the pair checker on the same context and source proof. In the same file, `compile` emits a checked intermediate tree that can contain typed cuts and `accepted` checks the normalized tree against the exact translation.
- [`RichDirectNormalizer.lean`](src/RichDirectNormalizer.lean): the normalizer and its acceptance theorem. It executes the guarded rules, using a termination proof; it does not search for a proof of the original sequent. The termination proof supplies no numerical bound on the original evaluator.
- [`RichStockRaw.lean`](src/RichStockRaw.lean), [`RichPrinter.lean`](src/RichPrinter.lean), and [`RichStockExport.lean`](src/RichStockExport.lean): target syntax, literal proof tree and audit, and public entry point. [`RichDirectFixture.lean`](src/RichDirectFixture.lean) exercises the direct reducer.

## Replay

From this directory, with Lean **4.36.0** (revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) on your PATH:

```sh
python3 -B check-stock.py --receipt receipt --src src --out ./stock-build
```

The output directory must not already exist. To verify the source hashes and import order without running Lean, replace `--out ./stock-build` with `--verify-only`. That check alone does not check any proof. The package has 54 Lean modules and needs only Lean's `Init`, not Mathlib, BMS, Lake dependencies, or either of the adjacent replay packages.

The [fresh Lean replay record](REPLAY.md) is separate from the [independent kernel receipt](receipt/README.md) records the earlier check of the two theorem roots on these exact source bytes. Lean4Lean, Nanoda, and Con-Ron checked the exported dependency closure. The receipt documents the exact root lists, accepted axiom set, hashes, and optional replay. This is independent kernel checking of the same elaborated proof objects, not independent elaboration or a referee report.

See the [proof guide](../PROOF.md) and [FAQ](../FAQ.md) for the difference between this compiler and the separately metered Gentzen result.
