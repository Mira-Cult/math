# ACA₀ and finite induction-fragment source compiler

This source-only Lean archive is the actual compiler dependency closure supporting the arithmetic-fragment source theorems in the operational ordinal analysis. It contains **605 exact Lean modules**, not just interfaces. Download the [source-only archive](aca-compiler-source.tar.gz) and [source manifest](MANIFEST.tsv); archive SHA-256: `73d22b1baf7654437c5b51d93331587966e22f94d35a08071a21dba2e7c64274`. It imports only Lean's standard libraries (Init and Std). The file `MANIFEST.tsv` lists each module, its original Git blob SHA-1, its independent SHA-256 and its archive member. The files in `roots/` are byte-identical browsable copies of the corresponding actual archive members. They do not stand alone without the dependency closure.

## Statements and source guide

The main entry points are in the namespace `Subclock.FiniteType.Extract`.

| Source | Checked declaration and exact purpose |
|---|---|
| [ModeAcaCompilerFinal.lean](roots/ModeAcaCompilerFinal.lean) | `compileACAComputedChecked`, `compileACAComputedChecked_spec`, `compileACAComputedChecked_bound`: takes the submitted PR comparator and original Stock proof; succeeds exactly for the independent ACA admission predicate and original numerical well-ordering end sequent, producing an actual dependent `(l : Nat) × Reader (some l) p` with height at most the computed sufficient cap. The cap need not be minimal. |
| Same file | `compilePacked`, `compilePacked_bound`, `compilePackedChecked`, `compilePackedChecked_spec`: the fixed-level first-order compiler with the exact independent `PackedGate l 0 2 pf` and required original sequent. No per-proof quotation or externally supplied realization. |
| [ModeAcaFirstChecked.lean](roots/ModeAcaFirstChecked.lean) | `compileFirstOrderChecked_spec`, `compilePrenexSource`, `compilePackedSource`: success iff the direct first-order admission predicate; independent usual prenex and indexed packed source gates imply success at the chosen cap in the explicit free total graph / PR graph-equation presentation. |
| [ModeAcaPackedComplete.lean](roots/ModeAcaPackedComplete.lean) | `PackedParse.decode_complete`: independent indexed grammar admission; every admitted packed Σ/Π-plus induction formula is parsed at or below its supplied level. The grammar permits like-quantifier blocks, arbitrary bounded numerical quantifiers at every level, and nested bounded matrices. |
| [ModeArithmeticPrint.lean](roots/ModeArithmeticPrint.lean) | `Reader.literal`: the existing reader's paid chronological first-failure receipt, at the sufficient guard, for the original comparison and stream. |
| [ModeAcaFinalControl.lean](roots/ModeAcaFinalControl.lean), [ModeAcaFirstControl.lean](roots/ModeAcaFirstControl.lean) | Literal source controls: a closed Stock proof of the represented zero comparator's well-ordering sentence with arithmetic comprehension cut, cap zero; free graph-equation proof and higher-block opposite-polarity bounded collection controls at prescribed caps. These are compiler/typechecked-reader fixtures, not linear-order calibration examples or native execution-time measurements. |

The compiler provides the source-to-sufficient-finite-type-reader result for the original two-sorted arithmetic-comprehension/induction source and the stated fixed-level IΣₗ₊₁ / IΠₗ₊₁ grammar. Its latter input uses explicit numerical graph-equations and the free total stream graph, with canonical numerical-bound encoding. Other presentations, including arbitrary primitive-recursive function term syntax, need their own source adapter. The output is a finite-level script with the stored-fold implementation in the original grade-zero reader. In particular it is **not** an all-play restriction of the unrestricted arrow-only R0 machine and does not establish a pure-rule exact ordinal calibration by itself.

## Exact source and replay

- Lean 4.36.0 release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` (toolchain provided).
- Historical fresh dependency-directed strict replay on 24 December 2026: **606/606 checked**, from source and no preinstalled project oleans. One parallel process exited without a diagnostic, and the freshly built closure was resumed with two jobs. The historical run included one additional local regression `ModeAcaNumericControl` which was not committed and is not in this archive. The exact committed five-root closure is the 605 modules supplied here.
- Historical replay ran with trust level zero, warnings as errors; no `sorryAx` reports. In particular the decisions and cap bounds for the final endpoints and packed/prenex source functions printed only standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`.
- For this source export, **all 605 source blob bytes** were independently reconstructed and hash-verified, and the exact committed import closure was checked with the supplied replay planner. The large kernel replay was not repeated during this export. The historical receipt does not assert generic runtime materialization; evaluating a full extracted reader's height exceeded the earlier environment resource limit. The actual ACA control's proof checker, admission, and computed cap returned successfully, but this is not a certificate of native execution.

To verify the source archive and dependency closure without running Lean:

```sh
python3 replay.py --plan
```

To replay the complete 605-module closure from the exact source-only archive:

```sh
python3 replay.py --build --lean /path/to/lean-4.36.0/bin/lean --jobs 2
```

The five roots used by the historical manifest and the supplied replay are `ModeAcaFirstControl`, `ModeAcaRecipeCompiler`, `ModeAcaExecutable`, `ModeAcaStockControls`, and `ModeAcaFinalControl`. The script verifies each source hash and that the set of modules is precisely the transitive closure of these roots; it then builds dependency-first in a clean temporary directory with the historical options. It requires standard Python 3 and Lean, no downloaded project oleans or external libraries. A full build may require substantial time and memory. The replay prints root axiom reports and rejects compilation failures or `sorryAx` reports.
