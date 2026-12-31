# Aggregate finite-kind order-operator syntax

This adapter instantiates the theory-neutral formation-indexed aggregate
synthesis with actual finite-kind operator syntax. Each stage constructs
one potential term by joining rule alternatives at their result type,
and applying already aggregated premise terms before taking the next join.
It does not enumerate source expression outputs.

* `stageTerm`: one pure typed operator term at the bounded root signature.
* `stageTyped`, `synthTermPresent`: actual syntactic typing and exact
  presence iff a bounded formation exists.
* `treeBound`, `selectFormationExact`, `everyTreeHasAggregate`: every
  finite independent locally checked formation appears at a diagonal
  stage. The host selector uses classical choice; it is not an effective
  numerical compiler.

The root context contains a proper opaque order variable and the six
ordinary operator primitives (zero, one, sum, product, exponent words,
indexed sum). Type and term dictionary constructions reuse the existing
finite-kind syntax with no Ask constructor in formation. Type conversion
uses checked local type-beta edges, not an unverified normalization
algorithm. See the separate neutral `Aggregate` and
`OperatorArithmetic` modules for mathematical witness transport and
ordinary order semantics.

**Scope:** this adapter checks the concrete syntax layer. Its unit
relation deliberately does not assert semantic order embedding,
effective realization, or object-theoretic well-foundedness. Those
require a separate model with the actual embedding relation. The
paper-level theorem is not marked as kernel-verified by this adapter.


## Simply typed semantic aggregate

[SimpleProfile.lean](OrdinalAnalysisAdaptersAggregate436/SimpleProfile.lean)
instantiates actual semantic generation, well-foundedness and initial-cut
exhaustion for the simply typed order/arrow grammar, with genuine
order embeddings and pointwise joins, ordinary addition, product,
exponent words and Orbit at every simple state type. Its full stage
union is well-founded. This is a distinct host-level component, not
a full polymorphic finite-order or object-theory instance.
[Primitives.lean](OrdinalAnalysisAdaptersAggregate436/Primitives.lean)
also checks the ordinary primitive substitutions in actual typed syntax.
