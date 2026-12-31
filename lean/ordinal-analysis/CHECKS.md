# Checked scope of the ordinal-analysis capability API

The public baseline is commit b2b8e04d29b2feb6ed19c098f61b4e7f83bea706. This release adds the 214 separately specified capability contracts and evidence matrix. It does not assert that every listed capability is installed for every theory.

## Recorded verification

- The core package and ten standalone domain imports were built and strictly checked with Lean 4.36.0 (the version used by the concrete public adapters); the unchanged core toolchain declaration remains 4.33.1, which was not independently replayed.
- Earlier 201-contract baseline: 60 build jobs, 158 granular axiom reports (156 axiom-free, standard-only otherwise). The concrete joint adapter passed 498 jobs and 32 standard-only axiom reports.
- The source transport extension reached 212 IDs, with 19 standard-only transport axiom reports and 502-job component adapter regression.
- The 213-ID exact-rank-selector extension passed 64 core build jobs and explicit host, recursive, numerical and object-certified toy examples. The 214th restricted-strategy contract and its projections were strictly checked additively against that baseline; all 214 canonical names were checked. No new full clean build at this last checkpoint is asserted.
- The extensive Laver adapter import closure was not independently replayed in this capability pass.
- This public packaging change leaves the checked Lean source declarations unchanged. The generator and public source links are independently checked at release. The concrete package dependencies remain at their specified toolchains.

## Reproduce

Run [check-capabilities.sh](check-capabilities.sh) from the core package under the intended Lean toolchain and [generate-granular-matrix.py](../ordinal-analysis-adapters/generate-granular-matrix.py) in the adapter tree. See [MatrixAudit.lean](MatrixAudit.lean), [GranularAudit.lean](GranularAudit.lean), and [the joint concrete adapter](../ordinal-analysis-adapters/granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean). Historical checks are summarized above rather than shipped as large logs.

The [matrix](../ordinal-analysis-adapters/GRANULAR_MATRIX.md) links each capability to a declaration and each marked instance to scoped evidence. [Paper-level evidence](../ordinal-analysis-adapters/PAPER_EVIDENCE.md) links the edition and theorem locators. Toy examples demonstrate the API, not theory-level calibration.
