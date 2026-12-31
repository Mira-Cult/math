# RCA₀ and WKL₀ source-calculus adapters

The same Hilbert certificate datatype, logical/equality/arithmetic schemes,
and canonical numerical codecs used by [ACA₀](../aca0-436/) are reused.
The theory switch is explicit: `false` selects RCA₀, `true` selects WKL₀.

- [RCA0Syntax](../../l2-logic/L2Logic/RCA0Syntax.lean): a bounded-formula
  grammar and prenex Σ⁰₁/Π⁰₁ presentations; restricted induction; exact
  Δ⁰₁ comprehension-instance recognition with the equivalence premise
  in the literal formula.
- [RCA0Certificate](../../l2-logic/L2Logic/RCA0Certificate.lean):
  independent restricted derivability; exact executable admission;
  accepted certificate ↔ source proof existence, with unrestricted
  arithmetic comprehension excluded.
- [WeakKonig](../../l2-logic/L2Logic/WeakKonig.lean) and
  [WeakKonigPaths](../../l2-logic/L2Logic/WeakKonigPaths.lean):
  a literal binary-tree axiom via positive heap codes. A branch is an
  unbounded downward-closed subset without sibling pairs; the checked
  theorem extracts a genuine infinite binary-extension path.
- [CodedRCA0](../../l2-logic/L2Logic/CodedRCA0.lean):
  exact comprehension axiom semantics and checked proof soundness in
  coded **standard-number** models satisfying Δ⁰₁ comprehension and,
  when enabled, the branch property.

[Certificates](OrdinalAnalysisAdaptersRCA0WKL0436/Certificates.lean)
instantiates the actual source checker, materialization, model soundness,
and `Provides` contracts. [Codecs](OrdinalAnalysisAdaptersRCA0WKL0436/Codecs.lean)
reuses the existing proof and formula codes, with exact executable raw
admission. This is a source-calculus result, not a literal PR realization,
nonstandard-model soundness theorem, or a calibration of either theory's
proof-theoretic ordinal.

The syntax uses the usual prenex level-one schemas over elementary
arithmetic, rather than accepting every syntactically different formula
provably equivalent to such a schema as a primitive axiom. Weak König's
lemma uses the equivalent standard binary-prefix-set formulation.

Build: Lean 4.36.0, `lake build`.
