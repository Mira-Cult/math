# Exact selected-policy arithmetic calibration

The accepted output rank sets of the original two finite arithmetic proof compilers have supremum exactly epsilon-zero, for either Boolean observation mode (false = visible selected reply tree, true = physical tree of the very same selected policy). This is not a claim about arbitrary grade-zero programs or all legal clock plays.

## Exact theorems

- [SelectedACADirect.lean](SelectedACADirect.lean): `selectedACARankSet`, `selectedACARankUpper`, `selectedACARankCofinal`. Membership is literal success of `compileACAComputedChecked p pf`, with its actual returned finite Reader and any width at least its actual installation guard.
- [SelectedPADirect.lean](SelectedPADirect.lean): `selectedPARankSet`, `selectedPARankUpper`, `selectedPARankCofinal`. Membership is literal success of `compileFirstOrderChecked l p pf` on its original first-order graph-equation source endsequent, with the actual returned Reader and an actual legal installation width. This does not assert cofinality of the separately typed, stricter external PAStock AST importer.
- [SelectedACASupremum.lean](SelectedACASupremum.lean) and [SelectedPASupremum.lean](SelectedPASupremum.lean): `selectedACARankLUB`, `selectedACARankSup`, `selectedPARankLUB`, `selectedPARankSup`, each for every `full : Bool`. Both suprema equal `ε₀`.
- [SelectedArithmeticCofinality.lean](SelectedArithmeticCofinality.lean): shared root and exact source/endpoint axiom reports.

No proof-search bound, primitive-recursive proof printer, or all-legal selected/physical rank equality is inferred from source-certificate existence. The earlier PAStock upper result is unchanged.

## Paper-level proof

Let $D_j$ be the primitive-recursive comparison of the finite-depth hereditary Cantor-normal-form tower, on all natural-number codes. Invalid codes are placed in their numeric order before the valid codes. The literal comparison is a well-order; the resulting order types $\gamma_j$ are cofinal in $\varepsilon_0$. The construction gives an actual source proof of well-ordering for each tower: the fixed finite-depth alphabet minimum argument and arithmetic comprehension suffice in ACA0. The original least-set representation of primitive recursion is equivalent, by literal arithmetic comprehension and number induction, to its beta-coded arithmetic graph. Translation of the resulting proof therefore gives admission by the original arithmetic-comprehension checker, not just truth of a substitute comparison. In particular the actual checked ACA compiler produces a Reader.

For the first-order compiler, start from the admitted ACA0 derivation and eliminate the well-ordering goal to the original graph-plan sequent: the antecedents are the finite arithmetic graph laws and the totality/functionality assumptions for the free stream, and the consequent is its failure to descend. These are arithmetic formulas with the two free unary predicate parameters. In any model of first-order PA in the expanded language with these two predicates and induction for its arithmetic formulas, the definable sets give an expansion satisfying arithmetic comprehension. Soundness of the original arithmetic-leaf deduction in this expansion therefore makes the graph-plan endsequent valid in every such first-order model. The complete first-order calculus yields a proof using only arithmetic rules, numeric quantifiers and number induction. The Hilbert-to-Stock translation preserves the exact ordered sequent, including its primitive connective normalization, and the first-order gate. A finite maximum over the translated induction-recipe levels supplies the compiler cap. Thus the original first-order graph-equation checker admits a proof and its actual checked compiler produces a Reader. No assertion of an executable uniform proof printer is needed.

For every successfully returned finite Reader, both selected-policy ranks satisfy $r_Q\le r_P<\varepsilon_0$, at every legal width. When the comparison is $D_j$, the visible rank equals precisely $\gamma_j$ (the exact order type of the comparison, including its invalid-code padding). Thus every ordinal below $\varepsilon_0$ is exceeded by an actual compiled visible rank, and by that same Reader's physical rank. Applying the uniform upper bound and these cofinal witnesses to the two sets of accepted output ranks shows that each has least upper bound and supremum $\varepsilon_0$. This proves both directions for both original compilers without substituting an abstract rank family.

The literal source proof families are in [SelectedACAAdmission.lean](SelectedACAAdmission.lean) and [first-order-source/ArchivePATowerCompiled.lean](first-order-source/ArchivePATowerCompiled.lean); the actual order type equality is [SelectedTowerCalibration.lean](SelectedTowerCalibration.lean). The pure ordinal supremum step is [SelectedRankSupremum.lean](SelectedRankSupremum.lean).

## Replay

See the existing [README.md](README.md) for the original archive and selected-rank dependency pins. Use the exact public `aca-compiler` source archive (SHA256 `73d22b1baf7654437c5b51d93331587966e22f94d35a08071a21dba2e7c64274`), the existing sibling `pa-stock-reader` sources, a public checkout with `lean/arithmetic-henkin` and `lean/ordinal-analysis-adapters/selected-arithmetic-source-436`, and Mathlib/Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). For example, with the intact archive:

```sh
python replay_joint.py --archive /path/to/aca-compiler-source.tar.gz \
  --public-lean /path/to/math/lean --pa-source ../pa-stock-reader \
  --work-dir /path/to/empty-build-directory --lean "$(command -v lean)" \
  --lean-path "/path/to/mathlib-and-dependency-olean-search-paths" \
  --profile both --jobs 2
```

Use `--plan` to check hashes, declaration-level ABI identity, and module closure without compiling. `--profile aca` or `--profile pa` restricts the target. The exact shared parser, scoped syntax, PR operations/pairing/word coding, and original WO formula are checked before import aliases are substituted. The replay changes no actual archived compiler definition. It performs a namespace-only disambiguation where archived word imports introduce another `graph` name. The old rank compatibility adaptation removes an unrelated modern position-rank theorem absent in the archive, as in the existing selected-rank replay. The generic arithmetic Henkin library remains a separate public package; the flat `first-order-source` directory is intentionally isolated to replay the actual historical compiler's flat ABI.

Verified on the exact joint ABI using reused strictly checked dependencies and fresh strict source endpoints, not a single fresh 1,083-module cold run. The plan checks 1,083 source modules and 14 external import roots; closure SHA256 on the pinned source checkout and staging overlays: `b76c2b4717565192838a5175e027d734c5f0b2e81b6a5c4c22312a884f8ecaa7`. The 603 original archive modules completed; 417 modern source-side modules completed or reused independent checked objects; 12 qualified generic and 21 exact PA bridge modules replayed strictly; the final 10 rank/cofinality modules including their shared root passed. The eight endpoint reports are only `propext`, `Classical.choice`, `Quot.sound`. See [cofinality-receipt.json](cofinality-receipt.json).
