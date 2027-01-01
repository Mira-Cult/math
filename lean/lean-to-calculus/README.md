# Lean to calculus: core

A small theory-neutral compilation engine. Depends only on Lean.

* `@[calculus_source]` requests compilation of a dependency, not trust in
  its target meaning. `plan` reads constant references from the actual
  kernel declaration type and body. It follows the selected dependency
  graph transitively and separately reports the unselected frontier.
* `Backend` supplies the target-specific elaborator. `run` visits the
  dependency plan in dependency-first order and caches named artifacts in
  the environment, scoped by backend and source declaration. A backend
  must actually produce a declaration. The backend is also responsible
  for the exact checked artifact type and for rejecting unsupported input.
* `Representation Key Source Code` is a coherent keyed encode/decode/validity
  typeclass; `Code` is not assumed numeric. Alternative keys can coexist.
  `Operation` specifies the host commuting diagram, not a proof-code
  theorem. A target backend supplies its own definability/checker evidence.
* `Calculus` and `ProofTransport` specify a literal judgment map, preservation
  of derivability, and preservation and reflection of meaning. Transports
  compose. No strength-based inference is made.

The core does not know PRA, PA, Stock, ordinal notations or any arithmetic
coding. It does not claim that arbitrary untagged Lean theorem bodies have
been compiled. For a concrete backend see the sibling `lean-to-pra`.

Build and test: `lake --wfail build LeanToCalculus +LeanToCalculus.Tests`.
The test imports the public root and instantiates a non-numerical target
representation, as well as checked transport composition.

Backends with different supported source declaration classes can use
`runWith backend root select` to choose the requested dependency subgraph.
The explicit root is still always compiled and the unselected frontier is
reported. The original `run` API retains its default selection of all
`@[calculus_source]` tagged declarations. For example, a proof compiler
and an operation-definition compiler can share the engine without treating
a tagged function body as a theorem.
