# Literal arithmetic-comprehension proof translation

This optional package connects the original named second-order arithmetic
Hilbert calculus (`L2Logic.ACA0`) to the original unindexed Stock LK checker
(`Z3Source.infer` in `ArithmeticCalculus`). It is not a standard-model
truth argument. Each translated theorem has literal accepted raw proof data.

* `ArithmeticCalculusL2.Scoped` gives typed two-sort syntax, exact
  simultaneous substitution and raw-scope proofs. Its definitions of
  `arith` and `Scoped.Aca.ACA` are from the deployed ACA reader compiler.
* `Checked c G D` contains a raw `Z3Source.Pf`, its exact inference result
  and its arithmetic gate certificate.
* `Named.translateAx` translates all 21 actual ACA0 axiom constructors;
  `Named.derives` translates actual derivations, with additional axioms
  admitted only through separately supplied translations.
* `Named.aca0` handles the empty-extra-axiom theory.
* `Named.closedDerives` handles genuine closed set-name scope and produces
  accepted proof data at context `[0,0]`. It discharges the unused dummy
  real by a literal empty-set comprehension derivation; no scope-deletion
  oracle is used. Free numerical names in this closed-context endpoint
  are specialized to zero; for a closed sentence this changes no free name.
* The primitive numerical less-than predicate is represented by existential
  successor difference. Its zero and successor axioms are proved in Stock,
  not added to the Stock language.

These endpoints are proof-data **existence**, not executable or
primitive-recursive compilation from proposition-valued Hilbert proofs.
They are a syntax-directed bridge, not yet the exact source-input
cofinal family of the old PA/ACA reader compiler. No equivalence of the
old least-set PR graph formula and the PA beta-coded graph formula
is claimed here.

Build: `lake --wfail build` with Lean 4.36.0. No Mathlib dependency.
