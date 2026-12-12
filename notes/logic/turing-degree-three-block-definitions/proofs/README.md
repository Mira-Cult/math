# Proof guide

The [main proof](../proof.md) contains the uniform compiler for $\Delta^0_2$ singletons and the matching lower bound. In the guide below, a proof labeled “excerpt” supplies only the sections used; older conditional routes are not premises of the final theorem.

| Part of the proof | Arguments |
| --- | --- |
| The bounded interval and ambient no-cover test | [Main proof, §§1–3](../proof.md), [two-way generic decoding](two-way-decoding.md), [relative traceability from one minimal auxiliary](minimal-auxiliary.md), [bushy-tree splitting](bushy-tree-splitting.md) |
| The actual order-coding interface | [Numerical incidence lattice](incidence-lattice.md), [static tables](static-tables.md), [standard numerals](standard-numerals.md), [static rail compiler](static-rail-compiler.md), [standard charts](standard-charts.md), [external outputs](external-output-chart.md), [onto projections](onto-projections.md), [whole-ideal coding](whole-ideal-coding.md) |
| Anchoring the arithmetic compiler in the real degree order | [Local codes](local-code-transport.md), [local and arithmetic coding](local-and-arithmetic-coding.md), [anchored rigidity](anchored-rigidity.md), [supported compiler and jump graph](supported-compiler.md), [ANR corollary](anr-definition.md) |
| Exact block count and lower bound | [Main proof, §§4–5](../proof.md); [independent two-type construction](minimal-degrees.md) |
| Extensions | [Nonhigh auxiliary](nonhigh-auxiliary.md), [delayed slalom](delayed-slalom.md), [relative activation](reverse-jump-comparison.md), [uniform activation table](relative-activation-table.md), [finite arithmetic staircase](arithmetic-staircase.md), [arithmetic anchor](arithmetic-anchor.md), [coanalytic compiler](coanalytic-compiler.md), [hyperarithmetic staircase](hyperarithmetic-staircases.md) |

**External foundations.** The lower-bound construction uses the initial-segment theorem in [Kjos-Hanssen, Theorem 2.6](https://arxiv.org/pdf/1408.3158#page=5) and the Jockusch–Slaman extension theorem as stated in [Montalbán, §7.2](https://math.berkeley.edu/~antonio/papers/Tdegrees.pdf#page=12). The upper-bound argument uses [Slaman–Woodin's coding and persistence methods](https://math.berkeley.edu/~slaman/talks/sw.pdf), the [ZFC degree-rigidity theorem](https://github.com/openai/math/blob/main/lean/OAI/Computability/DegreeRigidity/Main.lean), and the cited relative minimal-cover and exact-pair results. Individual proof files identify the external theorem used at each step.

**What was checked.** Independent internal readers checked the two-way decoder, the two cases excluding false bounded anchors, the arithmetic chart and its ambient onto condition, persistence and the rigidity reduction, the prenex transformation, and the lower-bound extension argument. The hyperarithmetic and coanalytic extensions received separate proof reviews. No Lean formalization of the new results and no external referee review are claimed.

**Version note.** The earlier [four-block construction](../../turing-degree-four-block-definitions/README.md) is preserved as a separate proof. This section supersedes its worst-case three-or-four bracket; it does not change the older argument.
