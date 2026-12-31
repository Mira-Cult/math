# Concrete ordinal-analysis capabilities using Mathlib

Optional Lean 4.36.0 package, leaving the neutral ordinal-analysis core free
of Mathlib and of particular theories.

[ReadingRanks.lean](OrdinalAnalysisMathlib/ReadingRanks.lean) instantiates the
actual ordinal rank of well-founded relations, the chronological singleton
strategy, finite private-work bounds, and the optimal finite-batch strategy.
For every infinite well-order on the natural numbers of type λ and every
correct deterministic strategy with nonempty finite requests, the optimal
batch rank is 1 + (λ / ω), with ordinal division on the left. The selected
strategy returns the first failure. Ordinal block coordinates are constructed
from the actual order type, not assumed. The host strategy selection does not
claim computable position information.

[ReadingCapabilities.lean](OrdinalAnalysisMathlib/ReadingCapabilities.lean)
provides separately named exact optimality, termination, and answer
interfaces for use in the matrix. These are cross-cutting reading results;
they are not another ordinal analysis of finite-order arithmetic.

To build:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
MATHLIB_CACHE_DIR="$PWD/.mathlib-cache" lake exe cache get Mathlib.SetTheory.Ordinal.Rank Mathlib.Computability.RecursiveIn
lake build
lake env lean --trust=0 -DwarningAsError=true -DElab.async=false OrdinalAnalysisMathlib/ReadingRanks.lean
lake env lean --trust=0 -DwarningAsError=true OrdinalAnalysisMathlib/ReadingCapabilities.lean
lake env lean --trust=0 -DwarningAsError=true OrdinalAnalysisMathlib/SingleRanks.lean
```

[SingleRanks.lean](OrdinalAnalysisMathlib/SingleRanks.lean) proves the exact single-question optimum on every infinite numerical well-order, with a selected earliest-failure strategy and its restricted optimality. It verifies the equivalent formula B = 2 + γ, U = ω + γ using actual ordinal addition. [RelativeComputability.lean](OrdinalAnalysisMathlib/RelativeComputability.lean) proves the relative recursive minimization helper; the full oracle-relative reading theorem is still separate.

The exact Mathlib release is pinned in the manifest. The optional package
contains legacy imports into the mathlib module system (Lake may display
a module-system recommendation); strict source checks passed using the
same Lean toolchain and actual cached Mathlib imports. The complete package Lake build also passed (1,937 jobs; shared cached Mathlib dependencies).
