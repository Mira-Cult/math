# PA with predicate parameters: direct operational source adapter

The source is first-order classical LK for PA with free unary predicate
parameters, not the old named-variable Hilbert proof format or a blanket
claim about every presentation of PA. Numeric terms and Peano axioms are
shared with the finite-order arithmetic calculus. The actual source grammar
excludes real quantification, comprehension, real equality and higher
sorts. It uses the common arithmetic inference engine for the logical rules.

The accepted end sequent is the original direct first-order graph-equation
presentation, `firstOrderSentence p`: two free unary predicates represent an
arbitrary total functional stream and the exact numerical graph catalogue
for the PR comparison input `p : PR 2`. The source proof is independently
checked before compilation; its induction recipe cap is a static scan on
the input tree. No search for candidate proofs, proof checker encoded in the
reader, supplied realization, or per-proof semantic quotation is used.

| Module | Exact purpose |
|---|---|
| PAStockSource | Separate source formula/sequent/proof data types and recursive syntax map to the actual finite-order raw syntax; shared LK inference and exact conclusion preservation. |
| PAStockImport | Reverse executable parser for raw proof trees, exact syntax readback in both directions, injective embedding, exact raw importer domain and preserved inference. |
| PAStockReader | Static maximum finite induction recipe scan, all-source-proof fragment admission, exact checked source compiler and exact raw-proof import/compile domain. |
| PAStockTransport | Instance of the theory-neutral dependent compiler transport. The output is the actual `Reader (some cap) p`, not an untyped witness. Exact acceptance, static width and finite-recursor cap, selected policy and unchanged reply receipts are exposed. |
| PAStockControl | Literal authored raw proof regression at computed caps 0, 1, 2; rejects malformed proofs and nonnumeric source syntax. These are compiler controls, not linear-order cofinality witnesses. |

## Mathematical calibration and scope

The accompanying [paper proof](../pa-protocol-transport.md) establishes the
exact supremum epsilon-zero of the selected visible and full physical ranks
for this profile, using a tree-preserving System T CPS translation. The released [Article 2, Theorem 6.1](../../../ordinal-analysis-edition/02-graded-clock/manuscript.tex) gives a direct arithmetic upper bound in addition to the earlier Xiao–Sun comparison. The mathematical lower construction is a
cofinal family of actual first-order PA predicate proofs, using explicit
finite transfinite-induction templates and the exact tagged graph equations.
This is not a Lean formalization of the System T ordinal bound, a checked
raw proof printer for that entire cofinal family, or a literal object-PRA
descent derivation. Different PA proof formats require their own syntactic
translator. In particular the separate all-legal bare-arrow clock
calibration is not an unchanged-reply implementation of this selected
stored-fold policy.

## Strict replay

Dependencies:
- [Exact source-only arithmetic compiler archive](https://github.com/Mira-Cult/math/tree/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/aca-compiler),
  archive SHA256 `73d22b1baf7654437c5b51d93331587966e22f94d35a08071a21dba2e7c64274`.
- [Generic dependent compiler transport](https://github.com/Mira-Cult/math/blob/main/lean/ordinal-analysis/OrdinalAnalysis/Transport.lean)
  (build with compatible Lean 4.36.0).
- Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

The backend archive uses the old canonical module names and should be replayed
in isolation, rather than combining competing old and refactored arithmetic
syntax modules in one elaboration environment. The adapter contains no copy
of the backend sources. The included script verifies the pinned manifest,
then builds the transitive adapter closure with trust level zero and warnings
as errors, rejecting any sorryAx. The plan finds 600 existing archive
modules and five new source modules, plus the already built generic transport
dependency. Build the latter first on the same Lean release and point the
script to its module directory:

```sh
python3 replay_adapter.py --archive-dir /path/to/aca-compiler \
  --ordinal-path /path/to/ordinal-analysis/.lake/build/lib/lean \
  --lean /path/to/lean-4.36.0/bin/lean --jobs 2
```

Add `--plan` for source verification and closure size without compiling.

## Verification receipt (2026-12-31)

Fresh strict Lean 4.36.0 replay passed **all 605 original archive modules**.
The five additional modules then passed strict compilation against those
fresh oleans and the checked generic transport dependency (610 total original +
adapter modules in that replay directory). All 30 new axiom reports contain
only standard Lean axioms (propext, Classical.choice, Quot.sound); no
sorryAx or warnings. The exact source import was executed and returned true;
the literal checked sources evaluated their pre-reply cap scans to 0, 1, 2.
Their successful compiler results and rejection of malformed input are
kernel theorems, not a native timing test of the complete extracted physical
reader. No claim of materializing the whole cofinal proof family is made.
The supplied replay planner was independently run and selected 605 modules
(600 old + 5 new).
