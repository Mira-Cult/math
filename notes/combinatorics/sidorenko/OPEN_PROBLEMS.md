# Open questions

The statements below are distinct endpoints. The unconditional twelve-vertex example answers Sidorenko's conjecture negatively in general. It does not decide the fixed Möbius ladder or the exact minimum size.

## The fixed ten-vertex graph

For $`H_0=K_{5,5}\setminus C_{10}`$, determine whether

```math
t(H_0,W)\ge t(K_2,W)^{15}
```

holds for every symmetric measurable $`W:[0,1]^2\to[0,1]`$. A proof must cover arbitrary graphons, equivalently every finite symmetric nonnegative rational kernel after the standard approximation and scaling arguments. A counterexample must provide a strict witness. The exact graph and homomorphism normalization are in the [overview](README.md#the-fixed-graph-question).

The [moment bounds](proofs/README.md#moment-and-local-stability-results), [contrast bounds](proofs/README.md#contrast-transitivity-and-rank-specific-results), rank-specific results and host-specific estimates impose useful regimes but do not cover all kernels. The unrestricted problem remains open.

## The graph with one rung removed

The ten-vertex census leaves $`H_0`$ and $`H_0`$ with one rung deleted as the only possible counterexamples at that order. The second graph has fourteen edges. Determine whether it is Sidorenko. Its answer can change the minimum size pair even if the fixed graph $`H_0`$ is Sidorenko.

## The exact minimum pair

Determine the lexicographically least pair $`(|V(H)|,|E(H)|)`$ among finite simple bipartite graphs that fail Sidorenko's inequality. The current proved interval is

```math
(10,14)\le (|V(H_{\min})|,|E(H_{\min})|)\le (12,20).
```

The lower endpoint follows from the four-side theorem, the block-tree and reflection criteria, and the exact five-by-five reduction. The upper endpoint is the explicit graph in the paper. Settling the two ten-vertex survivors alone would not classify all eleven-vertex graphs if both are Sidorenko.

## Scope of the alternate rank-layer method

The [rank-layer route](proofs/twelve-activation.md) is proved for the displayed six-point incidence graph. Extending its analytic premise to other complexes requires new local rank-layer estimates and a new singular-configuration analysis. A separate [17-vertex proposal](REFERENCES.md#arun26) assumes such an extension for a seven-point complex. The cited note does not re-derive that analytic premise, so its proposed graph is not an unconditional counterexample in this account.

The fully centered square-sign classification in [the method-limit manuscripts](proofs/README.md#limits-of-centered-square-sign-methods) applies only under the stated centering, sampling and codegree hypotheses. It does not constrain arbitrary graphons or other constructions.
