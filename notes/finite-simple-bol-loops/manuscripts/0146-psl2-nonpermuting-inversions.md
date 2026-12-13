# Prime-field PSL₂ squares: nonpermuting inversion

This independently reviewed argument concerns [claim 0146](../claims/0146.md). It uses the faithful generated simple-folder, canonical marked-involution, and normal-quotient interfaces in [C0001](../sources/foundations/C0001.md) and [C0007](../sources/foundations/C0007.md), including the conclusion that the stabilizer maps onto the diagonal outer code. It also uses Dickson's subgroup classification as stated in Guralnick–Zieve, *Polynomials with PSL(2) monodromy*, Annals of Mathematics 172 (2010), Appendix Theorem A.1 and Lemmas A.2–A.3, printed pp. 1354–1355; see [REFERENCES](../sources/foundations/references.md). For the application of the PSL₂ subgroup theorem to PGL₂(p), embed PGL₂(p) into PSL₂(p²) as in the [equal-parity argument](0146-psl2-equal-parity-swaps.md). Their review is recorded below.

Let p≥5 be prime, T=PSL₂(p), P=PGL₂(p), and N=T². Suppose the canonical group G is the inverse image in P² of either the one-coordinate code ⟨(1,0)⟩ or the equal-coordinate code ⟨(1,1)⟩, and the canonical inversion fixes both factors. Assume moreover that its induced automorphism on N is represented by an element of P² outside G. Then no faithful generated simple Bol folder exists. For canonical socle N this hypothesis follows from the [faithful socle action and inner-inversion exclusion](0146-psl2-factor-permuting-exclusion.md#interface-and-class-sizes) at `86d9fd02512296d30459d10471a9760813486571`: C_G(N)=1, O₂(G)=1 and canonical inversion is outer.

Write H for the actual stabilizer, W=H∩N, K for the actual transversal, and Λ for the marked involutions. The cited normal-quotient interface gives HN=G. Since K generates G, K meets both N-cosets of G. Each selected N-orbit of marked involutions is present in full; no independence of labels is used. Put

    e=(-1)^((p−1)/2),   n=|T|=p(p²−1)/2,
    i=p(p+e)/2,          f=p(p−e)/2.

The two inner involution labels have sizes 1 and i; the unique diagonal-outer involution class has size f. These follow from the split/nonsplit PGL₂ centralizers, of orders 2(p−1) and 2(p+1). In particular n/f=p+e and i+f=p². The transversal identity is |H||K|=2n² and, since H maps onto G/N, |W|=n²/|K|.

## One-coordinate diagonal code

The second fixed coordinate is outer for both marked fibers; on the first, one fiber has outer label and the other has inner labels. Thus

    |K| = f(f+a+bi),  a,b∈{0,1}, a+b>0.

The outer/outer class is compulsory, and a,b record actual selection of the two inner labels. Divisibility by |G| gives

    f+a+bi divides p(p−e)(p+e)².                         (1)

If (a,b)=(0,1), the divisor is p², while the right side has p-valuation one. If (a,b)=(1,1), it is p²+1, and reducing the right side modulo p²+1 gives 2(1−ep), whose absolute value is smaller and nonzero. If (a,b)=(1,0), put d=p²−ep+2. Twice (1)'s right side is divisible by d, and reduction modulo d gives 4−12ep. For p≥17, d>12p+4. The remaining primes p=5,7,11,13 fail (1) directly. This exhausts the one-coordinate code.

## Equal-coordinate diagonal code

The outside-G condition makes the two local inversion parities different. In each code fiber one local coordinate is inner and the other outer. Thus

    |K|=f(a+bi),   0≤a,b≤2,   a+b≥2,                    (2)

where a and b count selections of the inner identity and involution labels across the two fibers. Each fiber has at least one selected label. In particular (2) retains high-only fibers. Divisibility gives

    a+bi divides 2n(p+e).                                (3)

If a,b>0, set d=2a+bp(p+e). From (3), d divides 2p(p²−1)(p+e); polynomial reduction after multiplication by b² gives

    d divides 4a(bep+2a+b).

For p≥37 the absolute value on the right is strictly below d. Direct integer divisibility for primes 5≤p<37 and a,b∈{1,2} leaves only p=5, (a,b)=(1,1), with |H|=45; this is impossible since H maps onto C₂. If a=0, both fibers must select their high label, giving (a,b)=(0,2). If b=0, both select their low label, giving (a,b)=(2,0). These two cases remain to be excluded.

### High/high

Here |W|=(p²−1)/2, so p does not divide |W|. The square of the outer involution class contains every semisimple element of T. Indeed any semisimple element lies in a split or nonsplit PGL₂ torus. The torus normalizer contains involutory reflections in both determinant parities; choose an outer reflection r. If g∈T is in the torus, both r and rg are outer involutions, and their product is g. All outer PGL₂ involutions are T-conjugate. Thus their class square contains g. More explicitly, for split tori use the projective matrices with rows (0,t),(1,0) and vary t in F_p×. For nonsplit tori use z↦u z^p on F_{p²} and vary the norm of u in F_p×. These projective involutions reverse the torus, and the determinant parities cover both choices. The inner involution class square also contains identity.

If an element of W lies in one coordinate factor, its nonidentity coordinate is semisimple, by p∤|W|, and the preceding class-square calculation puts it in Λ², a contradiction. Hence both projections of W are injective. As H/W has order two and maps onto the equal code, the actual projection of H on either coordinate has order 2|W|=p²−1 and is a p′ subgroup of P.

For p≥7 this is impossible by Dickson's list: a p′ subgroup of a Borel has order at most p−1; a torus normalizer has order at most 2(p+1); and the exceptional groups have orders at most 60. At p=7 the required order 48 does not divide 60 or 24, and at p≥11 it exceeds 60. The p=5 equal-code setting is also covered by the reviewed [A₅-code inversion theorem](../sources/factor-permutation/radical-free-a5-code-inversion.md), under its pinned inputs.

### Low/low

Here |W|=n(p+e)/2. For p≥7 this exceeds n. Both coordinate projections of W are proper: if one were full, Goursat's lemma would either put an entire normal T factor inside H, contradicting faithfulness, or make W a full diagonal strip of order n. For p≥13, Dickson's list bounds each proper T projection by p(p−1)/2; its square is strictly less than n(p+e)/2. This is a contradiction. The p=5 case is covered by the A₅-code theorem above.

For p=7, |W|=504. Dickson's list and the prime 7 force one projection into a Borel of order 21, while the other has order at most 24. Thus both bounds are equalities and W is the direct product of a 21-subgroup and an S₄ of order 24. For p=11, |W|=3300: similarly one projection is a Borel of order 55 and the other an A₅ of order 60, and W is their direct product. Since H normalizes W and surjects onto the equal outer code, each coordinate normalizer must contain an element outside T. An outer normalizer would give a proper parity-surjective subgroup of P of order divisible by 48 or 120, respectively. It is proper since the nontrivial indicated subgroup is not normal in T. In PGL₂(7), the Borel has order 42, the torus normalizers have orders at most 16 and the exceptional orders 12, 24, 60 are not multiples of 48. In PGL₂(11) the Borel, torus normalizers and exceptional orders are all below 120. Dickson’s types therefore exclude the required normalizer. This excludes both small cases.

## Review and provenance

Three independent AI readers checked both code lines, actual marked class unions, mixed-case arithmetic, semisimple class squares and small projection orders. Two also checked the residual divisibility calculations numerically. The canonical and A₅ input conditions remain in force. These are scoped checks, not a formalization or a new audit of the imported results. [Pinned source](https://github.com/Mira-Cult/math-wip/blob/59917eb9e447f3561325b7cbae46befb38205ad5/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/psl2-square-nonpermuting-inversions.md).
