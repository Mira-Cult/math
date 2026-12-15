# An elementary sparse-host bound for $`H_0`$

This note concerns the fixed graph [H₀](../README.md#fixed-graph-question). It gives a finite-host sufficient condition, not a decision for all graphons.

Let `G=(X,Y,E)` be a finite simple bipartite host with nonempty parts of sizes `n_X,n_Y` and edge density `p=|E|/(n_X n_Y)`. Let `t_bip(H₀,G)` be the probability that independent uniform images of the five left and five right vertices of H₀ map every edge of H₀ to an edge of G. Repeated source vertices are allowed, as in the canonical homomorphism-density model.

**Proposition (one-side collapse).** For every such host,

`t_bip(H₀,G) ≥ p⁵ max(n_X⁻⁴,n_Y⁻⁴)`.

Consequently `t_bip(H₀,G) ≥ p¹⁵` whenever `p ≤ min(n_X,n_Y)⁻²⁄⁵`. In particular, for any `n`-vertex simple graph `G`, writing `p=2|E(G)|/n²`, its homomorphism density satisfies `t(H₀,G) ≥ p¹⁵` when `p ≤ n⁻²⁄⁵`.

**Proof.** Restrict the homomorphism sum to assignments in which all five left vertices have the same image `x∈X`. Each right vertex has exactly three neighbors in H₀, so its image can be any neighbor of `x`; the five right images are independent. This restricted contribution is exactly

`n_X⁻⁵ ∑_{x∈X} (deg(x)/n_Y)⁵ ≥ n_X⁻⁴ p⁵`,

where Jensen's inequality gives the last step. Interchanging the two sides gives `n_Y⁻⁴ p⁵`. All omitted assignments have nonnegative weight. The density condition is equivalent to `p¹⁰≤min(n_X,n_Y)⁻⁴`. For an ordinary simple host, take `X` and `Y` to be two copies of its vertex set and use its adjacency matrix; the side-respecting count is then precisely `t(H₀,G)`. ∎

The two collapse families can also be combined. Their intersection consists of assignments constant on both source sides, and contributes exactly `(n_X n_Y)⁻⁴p`. Inclusion-exclusion therefore gives an additional bound

`t_bip(H₀,G) ≥ (n_X⁻⁴+n_Y⁻⁴)p⁵ − (n_X n_Y)⁻⁴p`.

For square regular simple hosts with `n_X=n_Y=n`, the one-side criterion covers `p≤n⁻²⁄⁵`; [PW26b, Theorem 5.1](../REFERENCES.md) gives the different sparse criterion `p≤n⁻¹⁄²` and also treats square regular `C₄`-free hosts without this density limit. The proposition makes no assertion about dense finite hosts or arbitrary graphons, and no novelty claim is made against uncatalogued earlier sparse bounds.
