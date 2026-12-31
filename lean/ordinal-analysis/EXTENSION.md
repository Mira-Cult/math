# Theory-neutral capability extension

The extension builds on the public ordinal-analysis package at commit
 b2b8e04d29b2feb6ed19c098f61b4e7f83bea706. Existing concrete adapters are retained.

The extension is organized into independent modules:

- Justification: literal object-formula and host relative WF.
- Notation: fundamental sequences, partial ordinal operations, rank equations,
  exact pointwise cross-representation comparison.
- Families: autonomous rule signatures, all-legal WF, width bounds and
  structural restrictions against nominated benchmarks.
- Realization: uniform proof data and total raw numerical interfaces.
- Strategies: actual oracle transcript trees and unrestricted deterministic
  strategy optimality.
- Profiles: target-specific optional dependent registry entries.
- Operators: finite-support linear order operators and higher operators with
  independently meaningful WOPs and object implications.
- Examples: negative calibration/listing sanity facts and positive canaries.

Build the entry point with `lake build`; for an explicit audit run
`lake env lean --trust=0 -DwarningAsError=true -DElab.async=false CapabilityAudit.lean`.
The catalogue documents the exact proof scopes and distinguishes toy
instances from real theory adapters.

## Granular follow-up

Derivations adds independent proof/checker/implicit judgment/semantic
validity contracts, stated completeness and reification, raw literal
proof checking, proof-code encoder/decoder realization, syntactic
preservation/reflection/conservation and modelwise transfer. A host
existence theorem is not a materialized object proof.

Granular exposes individual named capabilities for the meaningful clauses
of the existing composites, with exact projections and selected reassembly
lemmas. EffectiveComparison separates scalar rank comparison, host embedding
or label existence, recursively computed realization in a fixed computation
model, checked numerical syntax, and all-raw numerical realization.

The catalogue's primary [granular matrix](../ordinal-analysis-adapters/GRANULAR_MATRIX.md)
lists 201 individual IDs. The [granular consumer audit](../ordinal-analysis-adapters/granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean)
instantiates concrete legacy adapter clauses without improving their actual
scope. No base theory or interpretation is hardcoded into the core.

## Canonical namespace and adapter dictionaries

The individual public IDs now use exactly one namespace hierarchy:
`OrdinalAnalysis.Capability.<Domain>.<Name>`. Import
`OrdinalAnalysis.Capability` for the entire capability API, or import an
individual domain module. The 201 rows are unchanged in mathematical
scope: Reduction 51, Realization 40, Derivation 34, Notation 22,
Operator 15, Calibration 14, Justification 11, Strategy 7, Resource 5,
Strength 2. The 180 WIP-introduced contracts have canonical declarations;
the remaining 21 are definitionally identical aliases to the already
published contracts, keeping old proven consumers working. The former
flat Granular import reexports the umbrella; it no longer defines a
parallel namespacing scheme. Genuine inputs and supporting data such as
Order, Calculus, RuleFamily, Machine, NamedBase, ReadingProblem and
OrderFunctor remain ordinary implementation types, not capability IDs.

The opt-in [Adapters API](OrdinalAnalysis/Adapters.lean) supplies
typeclass dictionaries indexed by a selected dependent profile and its
actual contract. Runtime operators can be used with explicit dictionaries
or locally inferred ones. The actual theory/base syntax and exact
relationships remain in the target types, not in string identifiers.
A Type-valued dictionary is not automatically computable, and no Prop
existence theorem is silently turned into data. See [usage guide](ADAPTERS.md)
and the concrete consumer's actual evaluated comparator and guarded proof
compiler.
