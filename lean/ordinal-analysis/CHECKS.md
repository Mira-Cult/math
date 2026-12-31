# Checked scope of the ordinal-analysis capability API

The 218-capability baseline is recorded in the public repository along with the separately specified contracts and evidence matrix. It does not assert that every listed capability is installed for every theory.

## Recorded verification

- The core package and ten standalone domain imports were built and strictly checked with Lean 4.36.0 (the version used by the concrete public adapters); the earlier toolchain declaration was 4.33.1, which was not independently replayed. The current core declares and has been built with Lean 4.36.0.
- Earlier 201-contract baseline: 60 build jobs, 158 granular axiom reports (156 axiom-free, standard-only otherwise). The concrete joint adapter passed 498 jobs and 32 standard-only axiom reports.
- The source transport extension reached 212 IDs, with 19 standard-only transport axiom reports and 502-job component adapter regression.
- The 213-ID exact-rank-selector extension passed 64 core build jobs and explicit host, recursive, numerical and object-certified toy examples. The 214th restricted-strategy contract and its projections were strictly checked additively against that baseline; all 214 canonical names were checked. No new full clean build at this last checkpoint is asserted.
- The earlier reading core, including the universe-generalized strategy contracts and five new generic reading modules, passed a 74-job Lake build on Lean 4.36.0; the fresh reading closure passed 23 jobs. The concrete ordinary-ordinal reading module and three selected strategy dictionaries passed strict individual Lean checks against its actual imports and Mathlib v4.36.0. All 24 reported new endpoint axiom checks use only standard Lean axioms.
- The higher support contracts now take a parameterized admission-evidence family; the predilator case is one specialization, not an extra capability ID. The new operator closure, trace, list, decorated-history and higher-orbit modules passed a 21-job targeted build after that change; actual clock-native operators passed a 124-job closure build and 13 explicit neutral capability endpoints passed strict source replay.
- The exact singleton-family minimum passed its complete 1,938-job Mathlib-enabled build (including reused dependency artifacts); the separately checked relative-computability and finite-prefix modules give components of the oracle-relative theorem.
- The optional concrete native Laver ordinal and chart dictionary modules passed strict Lean checks, but the extensive historic Laver arithmetic adapter import closure was not fully cold-replayed in this capability pass.
- The earlier 90-job core Lake build and all 214 capability declaration probes passed (Lean 4.36.0). The current generator and source links are independently checked. The strategy generalization changes only the rank universe, and the higher-support generalization specifies admitted functors (the capability IDs are unchanged); the concrete libraries provide actual mathematical witnesses.

- The autonomous-notation extension adds four general mathematical contracts, including a finite many-sorted term grammar with typed open terms, one-hole contexts, and an exhaustive initial-segment hierarchy. The structural interpretation and all three union-WF theorems are axiom-free; substitution and hole-filling semantics use only standard Lean axioms. See the [autonomous calibration target](AUTONOMOUS.md).

## Reproduce

Run [check-capabilities.sh](check-capabilities.sh) from the core package under the intended Lean toolchain and [generate-granular-matrix.py](../ordinal-analysis-adapters/generate-granular-matrix.py) in the adapter tree. See [MatrixAudit.lean](MatrixAudit.lean), [GranularAudit.lean](GranularAudit.lean), and [the joint concrete adapter](../ordinal-analysis-adapters/granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean). Historical checks are summarized above rather than shipped as large logs.

The [matrix](../ordinal-analysis-adapters/GRANULAR_MATRIX.md) links each capability to a declaration and each marked instance to scoped evidence. [Paper-level evidence](../ordinal-analysis-adapters/PAPER_EVIDENCE.md) links the edition and theorem locators. Toy examples demonstrate the API, not theory-level calibration.
