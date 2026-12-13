# All operations with canonical socle PSL₂(p) × PSL₂(p) over a prime field

**Independently reviewed classification for [claim 0146](../claims/0146.md).** For every prime p≥5, let T=PSL₂(p), X=PGL₂(p), and n=|T|. Among all finite simple nonassociative left Bol loops whose canonical left multiplication group G has socle T×T, the following table gives the number of loop-isomorphism classes. Every listed loop is proper. The order column distinguishes the two possible canonical groups, T² and the equal-parity subgroup of X². The hypothesis prescribes only the abstract socle. It permits every possible canonical overgroup, stabilizer and inversion.

| Prime p | Order n | Order 2n | Total |
| --- | ---: | ---: | ---: |
| 5 | 1 | 2 | 3 |
| 7 | 2 | 1 | 3 |
| 11 | 3 | 1 | 4 |
| 23 | 2 | 1 | 3 |
| 29 | 1 | 2 | 3 |
| 59 | 2 | 1 | 3 |
| Other p≡1 mod 4 | 0 | 2 | 2 |
| Other p≡3 mod 4 | 1 | 1 | 2 |

The corresponding order-n constructions are the endpoint pairs in the [paired PSL₂ table](../update-2026-11-16/manuscripts/radical-free-psl2-path-classification.md#all-field-paired-psl-assembly) at `e30af949531c0ebcc9f7533b04fc1e7fc6858563`, with path length one. The order-2n loop present at every p uses the exact factorization of X by a projective point stabilizer and a nonsplit cyclic torus of order p+1. The additional order-2n loop at p≡1 mod 4 uses the regular dihedral group of order p+1 described in the [equal-parity swap classification](0146-psl2-equal-parity-swaps.md). At p=5 these constructions give the two order-120 classes of the [A₅² theorem](0145-a5-square-canonical-socle.md).

## Exhaustion of the overgroups and inversions

Write N=Soc(G). Since N is centerless, its centralizer in G is trivial: any nontrivial normal subgroup contains a minimal normal subgroup of G and thus meets N. The group G embeds in Aut(N) and contains its inner subgroup N. The identical argument gives O₂(G)=1. Automorphisms of G restrict faithfully to N: their action on each g∈G is determined by conjugating the faithful image of g in Aut(N). The [inner-inversion theorem](../sources/factor-permutation/exact-factorization-criterion.md#inner-inversion-and-the-generalized-fitting-subgroup) at `84eba0ffd4dfab4b6d64853a3131010ad2b945b8` therefore forces the formal inverting involution to act on N as an element outside G. For prime p, Aut(T)=X. Hence the actual marked extension acts faithfully inside X wr C₂.

The [factor-permuting exclusion](0146-psl2-factor-permuting-exclusion.md) at `86d9fd02512296d30459d10471a9760813486571` exhausts every group G interchanging the two factors. Otherwise G is the inverse image, inside X², of a subgroup C of the two determinant parity bits. Up to exchanging coordinates, C is zero, a single-coordinate line, the diagonal line, or the full two-dimensional group.

* At C=0 the [reviewed prime-field assembly](../advances-2026-11-16/manuscripts/radical-free-fixed-factors.md#prime-field-assembly-without-an-inversion-hypothesis) at `3dd83d3983cbc62b8e8b467339f77656efd01bb8` gives the entire order-n column.
* If inversion preserves both factors, its image belongs to X². With the full code this would be an inner automorphism of G. For either line the [nonpermuting inversion proof](0146-psl2-nonpermuting-inversions.md) excludes every possible selected class union and stabilizer.
* If inversion exchanges factors, it induces the swap of the parity bits. It fixes C pointwise, since the images of the generating translations are inverted and every element of C squares to one. Thus among nonzero choices only the diagonal line occurs. The restriction of inversion to N then has form (u,u⁻¹) times the swap with u∈X. Independent conjugation in X², preserving the equal-parity G, turns it into the pure interchange. The equal-parity swap classification gives the entire order-2n column, including existence and its isomorphism criterion.

All surviving operations have been obtained from faithful exact factorizations, with simplicity and properness supplied under the cited construction hypotheses. The two columns have different orders. Within each column the cited classifications already quotient by loop isomorphism. Distinct prime parameters have nonisomorphic simple factors, since |PSL₂(p)| strictly increases with p. This theorem imposes no classification on other canonical socles; the separate field-extension case PSL₂(8)² is [claim 0144](../claims/0144.md).

## Review and provenance

Two independent AI readers checked the overgroup and inversion exhaustion, comparison with the pure-group count, and isomorphism test. A separate check covered both line codes. After the equal-parity embedding argument was made explicit, two readers accepted the corrected argument and the assembled result. These are scoped checks, not a formalization or a new audit of the imported results. [Pinned source](https://github.com/Mira-Cult/math-wip/blob/59917eb9e447f3561325b7cbae46befb38205ad5/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/psl2-prime-square-socle-classification.md).
