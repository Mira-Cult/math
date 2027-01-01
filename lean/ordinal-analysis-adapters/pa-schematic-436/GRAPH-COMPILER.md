# Fixed primitive-recursive graph proof compiler

A literal numerical compiler for PA graph certificates of each fixed primitive-recursive
description. The target is the original `PALogic.PRRepresentation.compile` formula,
with ordinary canonical logical alpha normalization, not a new proof predicate.

`GraphProofData p` carries actual finite source PA proof certificates of each
composition/recursion graph law. `graphProofDataExists` proves that a valid
finite roster exists, from actual PA derivability and original certificate
completeness. This existence theorem is separate from the executable compiler;
the finite roster is furnished as a data argument, and no search or choice is
used by `GraphProofData.compile` or `fixedCompiler`. The latter computes its
common canonical alpha offset from that roster. The graph proofs at zero,
successor and projection are constructed directly. Composition specializes its
supplied universally closed law certificate and applies it to actual child
proof certificates. Primitive recursion is the actual ordinary `PR.recN` on
the numerical argument, preserving the checker assertion by quantifier-free
induction in the supplied arbitrary PRA model.

Main endpoints:

* `GraphProofData.compileValid`: arbitrary input code environment and
  sufficiently large common offset, actual checker acceptance.
* `GraphProofData.fixedCompilerValid`: actual PR AST at its explicitly
  selected offset, accepted original PA proof of the graph of its input's
  actual model value, for all models of PRA, including nonstandard values.
* `graphCompLawDerives`, `graphZeroLawDerives`, `graphSuccLawDerives`: actual
  PA-only source derivations (the proof replay rejects comprehension).
* `recGraphCourseValid`: generic numerical recursion checked using literal
  quantifier-free model induction.

The source-law certificates are static for the fixed PR description.
This is not yet the arbitrary-body Sigma1 receipt bridge or the forward
quantified reflection reduction. In particular, no graph formula's truth is
inferred from the presence of a merely semantic witness.
