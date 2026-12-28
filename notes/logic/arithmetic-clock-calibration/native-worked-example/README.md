# Worked example of source-linked native cut reduction

This example supplements the [public operational clock guide](../operational-ordinal-analysis/README.md) and the [guarded cut-free compiler](../guarded-cut-free/README.md). It illustrates a concrete finite selected-site proof transformation, not a general theorem pricing every higher-order reduction.

Take the nine-node source proof of \(\forall X (\exists n\,X(n)\to\exists n\,X(n))\). The inner existential-left and outer universal-right sites have distinct original occurrence paths. After repairing the inner site, the retained ancestor is reloaded from the current target tree, not the stale original text. A second example repeats the same proof at two disjoint sites, showing why proof occurrence is not syntax equality. See [the mathematical supplement](paper/paper.tex) · [PDF](paper/paper.pdf).

## Reader's guide to the Lean formalization

The target is the checked signed guarded sequent calculus, with the source's scope and guards. A raw compiler emits a checked tree that can still contain cuts. A local symbolic normalizer produces a checked cut-free replacement in its current signed frame, and then performs the actual contextual edit. A source path, target path, signed frame, expected current subtree and original source occurrence distinguish an edit ticket from an arbitrary proof of the same formula.

| Named checked statement | Exact scope |
|---|---|
| [**LaverNestedTheoryKernel.nestedEigenAccepted**](formalization/theorems/LaverNativeNestedEigenSource.lean) | The literal nine-node source proof checks against its specified closed higher-order sequent; the same file checks the two selected sites and original cut count. |
| [**LaverNestedTheoryKernel.nestedEigenRun_exists**](formalization/theorems/LaverNativeNestedEigenRun.lean) | Given the successful literal raw compilation, the inner edit changes the actual outer ancestor; original outer owner remains unchanged, later normalization uses the rebound current tree, and the final checked root has zero cuts. |
| [**LaverNestedTheoryKernel.nestedEigenPaid**](formalization/theorems/LaverNativeNestedEigenPaid.lean) | For the run data, there are native grants and unit descent blocks starting at two previously reserved omega slots; the same-epoch stale outer ticket is rejected, correct edits are accepted, and the final rank is zero. The theorem asserts actual native step and receipt existence, not that all expanded algebraic operands are serialized. |
| [Raw origin ancestry](formalization/theorems/LaverNativeRawOriginAncestry.lean), [ancestor rebind](formalization/theorems/LaverNativeRawAncestorRebind.lean), [current local compile](formalization/theorems/LaverNativeLiveEigenCompile.lean) | Preserve source occurrence, target ancestry and frame; the current local subtree is used instead of pretending that a singleton origin view constitutes a new full compiler output. |
| [**LaverNestedTheoryKernel.originalLivePostorder**](formalization/theorems/LaverNativeLivePostorderInit.lean) | For an accepted original source of at least two sorts, successful raw compilation, and finite list of original eigenvariable owners with the specified later-disjoint-or-proper-ancestor relation, the executable schedule succeeds, the owner sequence and checked root are preserved, and the issued rank is omega times the list length, final rank zero. An arbitrary selected subset need not remove all remaining cuts. |
| [**LaverNestedTheoryKernel.antichainCase_checked**](formalization/theorems/LaverNativeFiniteAntichainCheck.lean) | The literal disjoint-copy example satisfies the concrete checker and selected-site theorem; the copies' source paths distinguish them. |

The browser files above are exact source copies of modules in the archive. To resolve every import, use the complete selected dependency archive described below, rather than compiling a browsable endpoint by itself.

### Actual evaluator outputs

* [Nested run](formalization/theorems/LaverNativeNestedEigenEval.lean): source path \(\epsilon\) and inner target path \(0^7\); initial guarded record count 72 and one cut, inner local replacement 84 and 370 commands, retained root 91 and zero cuts, next local job takes 447 commands and yields 96 records with zero cuts. Root-record quotes are 92 and 97; finite replay debits are 462 and 544.
* [Finite postorder](formalization/theorems/LaverNativeLivePostorderEval.lean) reproduces both selected sites through the generic schedule, with the 91-record current ancestor.
* [Disjoint and stale-ticket tests](formalization/theorems/LaverNativeFiniteAcceptanceEval.lean): 19 source nodes, 145 raw records and two cuts, two distinct chosen sites, 183 final records, 740 commands, 349 root-record charge, zero cuts and checker acceptance; stale ticket rejected and current ticket accepted.

The decimal fixture quantities are executable evaluator outputs. They are not new kernel numeral-equality theorems. A bounded attempt to check the full concrete evaluator equality by kernel reduction did not finish. Separate source acceptance, ancestor rebind, edit and debit theorems were replayed strictly. The accounting measures issued representative local commands and guarded-record emission/replay, not total preparation CPU time or output bits.

## Reproduce the exact source artifact

The [archive](formalization/worked-example-source.tar.gz) contains precisely 448 Lean source files in the import closure of the six named fixture and selected-postorder roots (plus the three Lean built-in imports). The [source manifest](formalization/SOURCE-MANIFEST.tsv) gives every module in topological order with SHA-256. Archive SHA-256: `e2203175315e66d904dca579a8c35a65f135fe747ce1b05116af96ae8c9d6e9d`. Manifest SHA-256: `709465cd0549b96d70ac448de70f81a14dbf8dc6ddef0e2f91df5ceb7007340d`.

Extract into a new empty directory. This archive contains only source files and a standalone checker. Use Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

```sh
mkdir worked-example-source
tar -xzf formalization/worked-example-source.tar.gz -C worked-example-source
cd worked-example-source
python3 verify.py --verify-only
python3 verify.py --lean lean --build ./build --eval
```

The verify-only command checks every byte hash and listed import order, not proof validity. The second command requests a fresh isolated strict build (warnings as errors, trust zero), followed by the three finite evaluator runs. It can take substantial time. The source files' original theorem and copyright comments are unchanged. The 448-module selection was verified byte-for-byte against the earlier 457-source receipt, including the named endpoints. The earlier verification rebuilt 23 endpoint modules in an isolated output with already verified dependencies and later checked the three additional concrete acceptance modules; the four finite executable cases passed. The named theorem axiom reports in that verification used standard Lean axioms only. This is **not** a newly completed cold replay of the entire 448-module archive.

The finite selected-site theorem cannot be extrapolated to arbitrary online higher-order witness creation, new residual-cut owners or unrestricted reentry. The count and allowed postorder list are inputs to its budget.
