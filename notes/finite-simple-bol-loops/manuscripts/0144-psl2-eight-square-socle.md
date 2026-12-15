# The PSL2(8) square canonical socle

This is an independently reviewed continuation of [public claim 0144](../claims/0144.md). Subject to the inputs below, exactly two isomorphism classes of finite simple proper left Bol loops have `Soc(LMlt(Q))≅PSL2(8)²`. Their orders are 504 and 1512. The first is the previously classified pure-socle loop; the second is the exact-factorization loop from

    X=PΓL2(8)=A B,    A≅C9,    B≅2³:(7:3),    A∩B=1.

Three independent model reviewers checked the argument and reran its finite certificate at `c27b48ef236ae895d14bc545f705316176f0a21c`. The all-socle reduction in [odd outer square socles](0144-odd-outer-square-socles.md), source `1c44e0316a0f88e1a0f68951bf6972a0cd17ce1f`, has independent mathematical review under its stated inputs. The faithful generated-folder, normal-subloop and canonical inversion interfaces are [C0001](../sources/foundations/C0001.md) at `9431ade99316d6bc62efb389492fef385b510b45` and [C0007](../sources/foundations/C0007.md) at `932ead5db5f39045e2085caa6b062f6b981b2813`. The pure-socle classification is the [even-field paired PSL2 theorem](../sources/factor-permutation/radical-free-even-psl2-paths.md), reviewed at `184bc5f1b24d05d4dac1860060c6189afefda70c`, together with the [even-field inversion exhaustion](../sources/factor-permutation/radical-free-fixed-factors.md#even-field-canonical-groups-without-an-inversion-hypothesis), reviewed at `b17c2467313411fe894e1ef58c7d6c253d2e5ce3`. For properness of the constructed loop use Nagy, *A class of simple proper Bol loops*, [arXiv:math/0703919v1](https://arxiv.org/abs/math/0703919v1), Theorem 3.6, under its faithful almost-simple factorization hypotheses, as source-audited in [the A5 outer-code source](../sources/factor-permutation/radical-free-a5-outer-codes.md#explicit-factorization-and-canonical-group).

## Reduction and actual packing

Put `T=PSL2(8)`, `n=|T|=504`, and `X=Aut(T)=T⋊C3`, of order 1512. The cited odd-outer square reduction says that the actual inversion pairs the two factors and, after gauging, every possible canonical folder has one of the following groups and full marked sections:

    e∈{1,3},  X_e=T⋊C_e,
    G_e={(x,y)∈X_e² : xT=(yT)^−1},
    K={(x,x^−1):x∈X_e},  τ(x,y)=(y,x).

The case `e=1` gives exactly one loop of order 504 by the cited reviewed pure-socle theorem. We classify `e=3` below. In this case `|G|=3n²` and `|K|=3n`, so `|H|=n=504`. The image of H in the quotient `G/N≅C3`, `N=T²`, is all of C3: otherwise `H≤N`, a proper normal subgroup containing H, contrary to the cited simple-loop criterion. Let `A` and `B` be the actual coordinate projections of H. Both map onto `X/T=C3`, and their orders divide 504.

Set

    L={(a,b)∈A×B : aT=(bT)^−1},
    D={(z,z^−1):z∈A∩B} = K∩L.

The quotient maps from A and B are onto, so `|L|=|A||B|/3`. Since H is contained in L, and distinct elements of K occupy distinct cosets of H, the map `H×D→L`, `(h,d)↦hd`, is injective. Indeed, if `hd=h'd'` then `d'd⁻¹∈H`; since `K=K⁻¹`, this is a product of two selected section elements and the transversal condition forces `d=d'` and `h=h'`. Thus

    504 |A∩B| ≤ |A||B|/3 ≤ |X| |A∩B|/3 = 504 |A∩B|.

The second inequality is the set-product bound `|AB|≤|X|`. Equality holds throughout: `AB=X`, and `L=HD` with unique expressions. This conclusion does not assume X is real, any quotient folder, or independent projections.

## Finite factor-pair census

The self-contained GAP certificate [verify_psl2_eight_square.g](../sources/code/verify_psl2_eight_square.g) constructs X as the degree-nine semilinear projective action on `P¹(F8)`. It enumerates all 25 conjugacy classes of subgroups, filters actual possible projections by surjectivity to `X/T` and divisibility of their orders by 504, and enumerates simultaneous conjugacy orbits of factor pairs using `N_X(B)\X/N_X(A)`. The only ordered factor-pair orbits are

    (|A|,|B|,|A∩B|) = (9,168,1), (168,9,1).

The 9-factor is cyclic, and the 168-factor has structure `2³:(7:3)`. The certificate also checks absence of any nonidentity pair `(a,b)` with opposite field labels and `b` conjugate in X to `a⁻¹`. It returns one orbit in each orientation. Thus, up to simultaneous X-conjugacy and swapping coordinates, there is one candidate pair.

For the orientation `|A|=9`, `|B|=168`, the subgroup L has size `9·168/3=504=|H|`; hence the actual stabilizer is forced to be `H=L`. Necessity therefore yields a unique canonical folder up to simultaneous conjugacy and the factor swap, and hence at most one loop-isomorphism class in the e=3 branch. We do not claim that all potential different factorizations of a general group have this property; it follows here from the stated exhaustive orbit calculation.

## Construction and checks

The factor pair found by the certificate satisfies `AB=X` and `A∩B=1`. Both factors are core-free: every nontrivial normal subgroup of the almost-simple group X contains T, whereas each factor is smaller than T. Both map onto `X/T`, so `X=TA=TB`. Nagy's cited Theorem 3.6 applies to this actual almost-simple exact factorization and supplies a finite simple **proper** left Bol loop of order `|X|=1512`. Its generated canonical group is the displayed G, with full anti-diagonal K and `H=(A×B)∩G`; indeed `X'=T` and the anti-diagonal generates precisely the inverse-quotient fiber product. The two order-504 and order-1512 loops are nonisomorphic because their orders differ.

For an independent check of the local marked-square condition, an element of H has opposite field labels. If both labels are zero, its first coordinate is in `A∩T≅C3` and its second in `B∩T≅2³:7`, which is 3-free. If the labels are nonzero, the first coordinate has order 9 because A is cyclic, while 9 does not divide `|B|=168`. Thus, except at identity, the two coordinates cannot be inverse-conjugate in X. Since products of two elements of K have exactly the inverse-conjugate coordinate property, `H∩K²=1`. The certificate checks the same condition directly, including the field-label restriction.

The normal and core checks also retain the original G. Its nontrivial proper normal subgroups are `T×1`, `1×T`, and `N=T²`. Any nontrivial normal subgroup intersects N because `C_G(N)=1`; its intersection with N is a product of the simple factors, and a subgroup meeting exactly one factor centralizes the other and lies in the first. For `N`, the strict normal criterion reads `|KN/N|=3>1=[G:HN]`. For each individual T-factor, the K-image is all X, whereas the H-image is A or B, so strictness holds. Neither individual factor lies in H, hence `Core_G(H)=1`. These checks corroborate the construction; the cited Nagy theorem is what supplies its properness.

## Evidence and review limits

Run `gap --quitonbreak -q -b notes/finite-simple-bol-loops/sources/code/verify_psl2_eight_square.g`. GAP 4.15.1 produced 25 subgroup classes, the two ordered factor-pair orbits displayed above and no marked-square collision. At `c27b48ef236ae895d14bc545f705316176f0a21c`, Three independent AI reviewers accepted the packing argument, factor-pair exhaustion, construction and isomorphism conclusion under the cited inputs. Each ran the committed certificate with GAP 4.15.1 and obtained the displayed results. The census relies on GAP’s subgroup-class and double-coset algorithms. The reviewers relied on the cited upstream folder and pure-socle deductions. The last reviewer also checked Nagy’s Theorem 3.6 against the original source. The conclusion concerns this socle.
