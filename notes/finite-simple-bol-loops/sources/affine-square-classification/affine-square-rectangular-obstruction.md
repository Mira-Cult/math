# Rectangular obstructions for higher-rank affine squares

[Published result and scope](../../manuscripts/0138-affine-square-operations.md). This is the mathematical source at `136d6cdb291212eed435a8a0dbf5ce69dc5a255d`, with public links and review labels updated.

This is an **unreviewed proposed extension** of [0323:C0010](../../claims/0010.md). Let q=s² be a square prime power of characteristic p, let d≥4, V=F_q^d, X=V⋊SL_d(q), and let σ act on X by the s-power field automorphism. Suppose a finite simple proper left Bol loop has canonical left multiplication group X² and canonical inversion preserves the two displayed factors. Under the canonical-folder interfaces recalled below:

1. the inversion cannot have field type on both factors, in any characteristic;
2. if p is odd, it cannot have field type on exactly one factor and linear type on the other.

Thus for odd q no factor-preserving inversion with a field coordinate occurs. The argument also gives the limited ordinary–ordinary test in the final section. It does not classify the remaining inversions, groups, or operations. For d=2 and q≥4 the [odd](../full-socle-completion/paired-affine-odd-inversions.md) and [even](paired-affine-binary-inversions.md) proofs exclude every factor-preserving inversion. In dimension three the separately reviewed [odd](affine-square-three-odd-fields.md) and [even](affine-square-three-even-fields.md) arguments do the same for every q. The ordinary–ordinary test below applies to every odd prime power q, including nonsquares.

## Automorphisms and the actual marked set

Write A=SL_d(q). The natural module V is irreducible even as an F_p A-module: elementary transvections isolate a nonzero coordinate and generate all scalar multiples of every coordinate vector. Every nontrivial normal subgroup of X contains V, because C_X(V)=V; hence V is characteristic. The centralizer of A in End_Fp(V) is F_q, as is seen by commuting with elementary transvections. Consequently every F_p-linear normalizer of A is semilinear: it normalizes this scalar field, and after a field automorphism is removed it is F_q-linear. It follows that every automorphism of X consists of a semilinear action on V together with a derivation in D=Z¹(A,V): after removing the standard semilinear automorphism, the residual automorphism fixes V and A modulo V and is given by a 1-cocycle. Conversely every such cocycle gives an automorphism. No assertion that all derivations are inner is needed. The center of X is trivial, and the same normal-subgroup argument makes X directly indecomposable; commuting normal projections therefore show that every automorphism of X² permutes its two factors.

Let an involution in Aut(X) have semilinear part T and derivation δ∈D. Conjugation by a residual derivation b replaces δ by δ+(1−T)b, where T acts on D by transport of structure; the involution condition is δ+Tδ=0. For a linear involution in odd characteristic take b=−δ/2. If T has field part σ, it has a fixed basis. Indeed, choose z in F_q outside F_s. For every v, the fixed vectors v+Tv and zv+σ(z)Tv span v over F_q because z≠σ(z). A basis extracted from the fixed vectors conjugates T to σ in GL_d(q), and D is an F_q-vector space on which σ acts semilinearly. Choose c∈F_q with c+σ(c)=1 and take b=−cδ; then (1−σ)(cδ)=δ. This works also in characteristic two. Hence, after separate automorphisms of X, field coordinates are σ and odd-characteristic linear coordinates are diagonal involutions B_j with j minus eigenvalues. The normalization conjugates the full folder, and does not assume H¹(A,V)=0.

For a field coordinate, all involutions in Xσ form one X-class F. Indeed, if gσ is involutory with g∈SL_d(q), a basis fixed by gσ gives g=hσ(h)⁻¹ for h∈GL_d(q). Since det g=1, det h lies in F_s×; multiplying h on the right by a suitable element of GL_d(s) makes det h=1. The affine translation is removed by additive descent (or explicitly by a trace-one scalar), so conjugacy is by X. The centralizer is ASL_d(s), whence, with n=d(d+1)/2,

    |X|_p=q^n,   |F|_p=q^{n/2}.

For p odd, the involutions in a linear outside coset are the classes C_j of affine involutions whose linear part has j minus eigenvalues, where j has the parity prescribed by that coset's determinant. Diagonalization and conjugation by a translation remove the translation part; adjusting an eigenbasis determinant inside the eigenspace centralizer gives one SL_d(q)-class for each j. Here C_0={1}, and

    |C_j|=q^{e_j} [d choose j]_q,    e_j=j(d−j+1).

The Gaussian binomial counts the minus eigenspaces, each admits q^{j(d−j)} complementary plus spaces, and the translation has q^j choices.

We use the canonical-folder interfaces in [the d=2 proof](../full-socle-completion/paired-affine-odd-inversions.md): for G=X², stabilizer H, canonical transversal K and inversion t, the marked set Λ=tK is a nonempty union of G-conjugacy classes of involutions in Gt, K generates G, |H||Λ|=|G|, and H is disjoint from every conjugate of K⁻¹K except at 1. In particular H∩Λ²=1. Coordinatewise conjugacy is independent, so with two field coordinates Λ=F×F. With one field and one linear coordinate, Λ=F×S where S is a nonempty union of selected C_j. If S=C_0, the second label of t is also 1, so the second projection of K is trivial, contrary to generation. These are necessary conditions; no assumption that t normalizes H is used.

For any selected product class whose representatives act nontrivially on the two translation spaces, the square of that class contains all of V². Indeed, in each coordinate, products of a representative and its conjugates by translations give the image of 1 minus its action on V. This includes zero and a nonzero vector. The class square is invariant under X, and A is transitive on V minus zero. Products in the two coordinates can be chosen independently. The field class and each odd ordinary C_j with j>0 have this property. Hence in both field cases, and whenever an ordinary–ordinary cell has both indices positive,

    H ∩ V²=1.                                                (1)

## Square-zero rectangles

For 0≤a≤d put R_a={1+N:N(V) lies in a fixed a-space E and N(E)=0}. In a basis adapted to E, R_a is an elementary abelian p-subgroup of SL_d(q) of order q^{a(d−a)}; its matrices have N²=0 and rank N≤a. We need the following actual affine-lift statements, including N=0.

**Field lemma.** Every (v,1+N) lies in F² if N²=0 and d−2 rank N≥2, in any characteristic. To prove this, take a Jordan basis of N adapted to v: if Nv≠0 use f₁=v and e₁=Nv; if 0≠v∈im N use e₁=v; if v∈ker N\im N use v as a singleton. For N=0 use a basis containing v if v≠0. At least one singleton remains available to scale the basis determinant to 1 (for N=0 there is ample room). In this basis N and v have prime-field entries. On each pair define B e_i=e_i, B f_i=−f_i; when Nv≠0 replace the formula for f₁ by B f₁=−f₁+e₁, and when 0≠v∈im N reverse the signs on its pair. When v is a singleton negate it. On the other singletons choose signs to make det B=1, using an unused singleton. For N=0, negate the singleton v and one other singleton if p is odd, or use B=1 in characteristic two; if v=0 use B=1. Then B²=1, BNB⁻¹=−N and Bv=−v+Nv. Coordinatewise σ in this determinant-one basis belongs to Xσ; Bσ is an involution in that coset and reverses (v,1+N). Thus Bσ and (Bσ)(v,1+N) are both in F. This includes characteristic two, where signs coincide.

**Ordinary lemma.** Suppose p is odd and j>0. Every (v,1+N) lies in C_j² if N²=0 and rank N≤a_j=min(j−1,d−j). Use the same adapted Jordan basis and the same pair formulas. On singletons choose signs so that B has exactly j minus eigenvalues; if v is a singleton it must be negative. There is room because r≤j−1 and r≤d−j. For N=0 choose a j-dimensional minus space containing v, if v≠0. Then B²=1, BNB⁻¹=−N and Bv=−v+Nv, so b=(0,B) reverses g=(v,1+N). Both b and bg are affine involutions with minus multiplicity j: B(1+N)=(1−N/2)B(1−N/2)⁻¹ is conjugate to B. Hence g=b(bg)∈C_j². In particular C_j² contains every translation.

## Sylow bounds

Write u=d(d−1)/2 and a_F=floor((d−2)/2), R_F=a_F(d−a_F). By (1), H embeds in A². A Sylow p-subgroup of its image can be conjugated into U², where U is the upper unitriangular subgroup of order q^u. If all affine lifts of a product of rectangle subgroups lie in Λ², then the Sylow subgroup meets that product trivially. The product-set formula gives the upper bound |H|_p≤|U²| divided by the rectangle product's order; the rectangles need not be normal in U².

With two field coordinates, the field lemma supplies R_{a_F} in both coordinates, and the cardinality formula gives

    |H|_p=q^n,    |H|_p≤q^{2u−2R_F}.

For d=2m the difference n−(2u−2R_F)=3m−2; for d=2m+1 it is 3m−3. Both are positive for d≥4. This excludes field–field in every characteristic.

Now let p be odd and Λ=F×S. Let m be the minimum e_j among the selected classes, allowing j=0. Since [d choose j]_q≡1 mod p and the strictly concave quadratic e_j has at most two minimizers, their coefficient 1 or 2 is nonzero modulo p. Therefore |S|_p=q^m and

    |H|_p=q^{3n/2−m}.

Choose a selected j>0 with e_j=m when m>0, and any selected j>0 when m=0. Put R_j=a_j(d−a_j). The two square lemmas yield |H|_p≤q^{2u−R_F−R_j}. Since m≤e_j and

    e_j−R_j=max(j,d−j+1)≤d,

it is enough that R_F>d(d−7)/4+d. The difference between the two sides is (3d−4)/4 for even d and (3d−9)/4 for odd d, strictly positive for d≥4. This excludes the mixed case, including selections containing C_0.

## A limited ordinary–ordinary test

Suppose p is odd and both coordinates have linear involution type. Write Λ⊆S₁×S₂ as its actual union of product classes C_j×C_k. Let M=min(e_j+e_k) over all selected pairs, with multiplicity prime to p. The class-size congruence gives |Λ|_p=q^M. Consider any minimizing pair (j,k) for which both indices are positive. The ordinary lemma, applied to that selected product class, gives collision-free rectangles R_{a_j}×R_{a_k}; (1) holds because both indices are positive. Hence

    |H|_p=q^{2n−M} ≤ q^{2u−R_j−R_k}.

But the exponent on the left exceeds that on the right by

    2d−(e_j−R_j)−(e_k−R_k)
      =2d−max(j,d−j+1)−max(k,d−k+1),

which is positive unless both j and k belong to {1,d}. Thus every minimizing pair with both indices positive must consist of endpoint indices. This is a necessary test, not an exhaustion of the remaining endpoint cases. In particular, suppose d is odd, p≥d, both linear cosets have determinant one, and no selected pair has a zero coordinate. Then j,k are positive even indices, so neither is an endpoint. For any fixed j there are at most two k with e_j+e_k=M; there are (d−1)/2 possible positive even j. Thus the minimizing multiplicity is at most d−1<p, and the test excludes this entire case.

The canonical-folder interfaces are inputs. The deductions above do not establish a general higher-rank operation classification.
