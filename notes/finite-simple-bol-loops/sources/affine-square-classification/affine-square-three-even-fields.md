# The affine square in dimension three over fields of characteristic two

[Published result and scope](../../manuscripts/0138-affine-square-operations.md). This is the mathematical source at `1f4ac738d9a241db4aba67bbf8e1e0ae2150fab6`, with public links and review labels updated.

**Proposed theorem for [0323:C0010](../../claims/0010.md).** For q=2^f, f≥1, put V=F_q³, A=SL₃(q), X=V⋊A. If a finite simple proper left Bol loop has canonical left multiplication group X², its canonical inversion exchanges the factors. Consequently the [prime-dimensional swap theorem](paired-affine-prime-dimensions.md) at `f48f8aae51bb1c8313de73db9ec8ce21ab0d1c48` and the [regular subgroup parameters](nonbruck-affine-cocycle-data.md) at `0aef10b81068306fe6beb6f8a925fd9ecbfa9fc3` give precisely its operations up to isomorphism, conditional on their cited construction and folder inputs. There are seven classes for q=2. The proof below for all q≥4 uses no finite mask computation.

## Coordinate classes for q≥4

Use the [original marked folder](../odd-completion/elementary-two-marked-lifts.md): H is the identity stabilizer in X², K generates X², Λ=tK contains t and is invariant under group conjugacy, H∩Λ²=1, and |H||Λ|=|X|². Since V is faithful irreducible and C_X(V)=V, it is the unique minimal normal subgroup of the centerless X. The [direct-square argument](../full-socle-completion/paired-affine-odd-inversions.md#direct-squares) shows every automorphism permutes the factors. Suppose t acts separately by α₁,α₂. The outside marks identify with a union of Cartesian products of X-conjugacy classes of elements squaring to one in the cosets Xαᵢ in Aut(X), with X identified with Inn(X). This also permits the identity label in an inner coset. Multiplication of two marks and conjugation agree with these operations on the coordinate labels.

The restriction of any automorphism of X to V normalizes A in GL_{3f}(2). Commuting with the elementary matrices I+aEᵢⱼ identifies the endomorphism centralizer with the F_q scalars, so this normalizer is ΓL₃(q). All semilinear maps induce automorphisms. The residual automorphisms fixing V pointwise are cocycles d:A→V, acting by (v,a)↦(v+d(a),a). For q≥4 all such cocycles are principal. Average on the odd-order determinant-one diagonal torus to make d vanish there. The root subgroup I+tEᵢⱼ commutes with the diagonal element with entries s,s on i,j and s⁻² on the third coordinate, for s≠1. This diagonal element has no fixed nonzero vector, and the cocycle identity forces d to vanish on the root subgroup. These subgroups generate A. Therefore Aut(X)=V⋊ΓL₃(q).

With trivial field action, an involutory automorphism has linear determinant one since its square is one. It is inner. In X the elements squaring to one have the following classes. A transvection is a matrix 1+N with N of rank one and N²=0. Writing N=uφ with φ(u)=0 gives n=(q²+q+1)(q²−1) possible transvections by choosing the image line and then a nonzero functional on the quotient. They form one A-class, since an adapted basis can be adjusted to determinant one on a third vector. The four affine classes and their sizes are

| Class | Description | Size |
|---|---|---:|
| 1 | Identity | 1 |
| P | Nonzero translations | q³−1 |
| U | Over a transvection, translation in im N | qn |
| D | Over a transvection, translation in ker N outside im N | q(q−1)n |

Indeed (v,1+N) squares to one iff v∈ker N. Translation conjugation adds im N. For N=E₁₂ the diagonal elements diag(s,s,s⁻²) act transitively on nonzero vectors of the one-dimensional quotient ker N/im N since squaring is a field automorphism. Call U and D the high classes. Generation forces a high class to appear in each inner coordinate: otherwise the linear coordinates of the marks are all the identity and those of K are all the same, hence trivial since 1∈K.

For each class P,U,D its square contains V. Two distinct labels with the same linear part yield a nonzero translation in the square, and A is transitive on all nonzero vectors. Each high-class square in fact contains **every affine involution**. To obtain (v,1+uφ) with v∈ker φ, choose u₁ in ker φ independently of u, and put u₂=u+u₁. The two transvections 1+uᵢφ multiply to 1+uφ. For class U their allowed translations are the independent lines spanned by u₁,u₂, so their products give all v∈ker φ. For class D choose w∈ker φ outside the line of u₁ and outside the translate by v of the line of u₂. Such w exists because 2q<q². Then w and v+w are allowed translations for the two D labels. In both cases the first linear factor acts trivially on the second translation. Finally, P times either high class, in either order, covers every affine element with transvection linear part: above each transvection the high fiber has at least two members, and a nonzero translation fills any prescribed difference by choosing a suitable member.

## Two inner coordinates

Put W=H∩V² and L=|Λ|. Each coordinate occurs in a high class, so Λ² contains V×1 and 1×V separately by squaring pairs while holding a mark in the other coordinate fixed. Therefore W projects injectively to each V and |W|≤q³. If a selected pair has both classes nonidentity, its square contains V² and W=1. Now |X|₂=q⁶, |A|₂=q³ and H/W embeds in A². The order identity implies q³ divides L in all cases, and q⁶ divides L whenever a nonidentity pair is selected in both coordinates of a single cell.

Also H has even order. Otherwise L is a multiple of q¹². The total number of available labels in one coordinate is q³+q²n=q⁶+q⁵−q², so L≤(q⁶+q⁵−q²)²<2q¹² for q≥4. This would give |K|=q¹², violating the [prime-power exclusion](../../claims/0011.md) reviewed at `932ead5db5f39045e2085caa6b062f6b981b2813`.

Consequently a high class cannot be paired with a high class: its square contains every element of X² squaring to one and H contains a nonidentity involution. Nor can both a pair (P,high) and a pair (high,P) be selected. Products between the two pairs cover all pairs whose linear parts are both transvections. If one coordinate of an involution is a translation or identity, the square of the selected high/P pair in the appropriate orientation covers it, since P²=V and each high-class square covers all involutions. Again this would meet H.

It remains to exclude selections without either configuration. Interchanging the two coordinates, assume that no (P,high) pair occurs. Set x=q and Q=q³. Let a,d∈{0,1} indicate the cells (1,1),(P,P), and let b∈{0,1,2} count (1,P),(P,1). For each high class count its partners equal to 1 in either orientation, obtaining u₀,z₀∈{0,1,2} for U,D. Count its partners equal to P, obtaining u₁,z₁∈{0,1}; only (high,P) is allowed. Then

    L = a+b(Q−1)+d(Q−1)²
        + x n [u₀+u₁(Q−1)+(x−1)(z₀+z₁(Q−1))].

Set e=u₀−u₁ and g=z₀−z₁. Since x³ divides L, reduction modulo x gives a−b+d=0, as this integer has absolute value ≤2. After division of the remaining expression by x, reduction modulo x gives e=g: n is odd and e,g are both between −1 and 2. The remaining degree-two term x²ng must be zero modulo x³, forcing g=e=0 since |g|<x. Hence u₀=u₁ and z₀=z₁. At least one is positive by generation, so a (high,P) pair occurs and x⁶ divides L. The expression now becomes

    L = (b−2d)x³+d x⁶+x⁴ n(u₁−z₁+x z₁).

Successive reductions give b=2d, u₁=z₁ and z₁=0, since those coefficients have magnitude less than x. This contradicts generation and excludes both inner coordinates for all q≥4.

## Field coordinates

A nontrivial field involution requires q=s² and has field part σ fixing F_s. Every involutory semilinear map T on V with field part σ is GL₃(q)-conjugate to σ: for c with c+σ(c)=1 the two fixed vectors v+Tv and cv+σ(c)Tv span v over F_q. A fixed translation of T can be removed since v=(1+T)(cv). Thus one can normalize the coordinate automorphism to σ. All involutions in the coset Xσ form one X-class F, since for a linear-semilinear involution aσ with a∈A the change of basis h satisfies a=hσ(h)⁻¹ and det h∈F_s×. A further diagonal change of basis over F_s makes det h=1. Its centralizer is ASL₃(s), so |F|₂=q³. Translation conjugation shows F² contains V.

F² also contains every affine lift (v,1+N) of a transvection. If v∈im N translate it away. If Nv≠0 take basis Nv,v,e₃ with e₃∈ker N independent of Nv, and normalize its determinant on e₃. For v∈ker N outside im N take basis Ne₂,e₂,v and adjust e₂ and Ne₂ by the same scalar to make the determinant one, possible because squaring is surjective. The case v=0 allows adjustment on any spare vector in ker N. These are changes within X to representatives with N=E₁₂ and translation 0, e₂ or e₃, all over F₂. Over F₂ write 1+E₁₂ as (1+E₁₂+E₁₃)(1+E₁₃). The fixed planes of these two linear involutions are distinct. The first preserves its own fixed plane, so the latter plus the image of the second fixed plane span the whole space. Affine involution lifts of these two matrices over F₂ therefore realize any prescribed F₂-translation. Both commute with σ. Multiplying both lifts by σ gives two members of F with exactly the same product, proving the assertion for the original lift.

For two field coordinates Λ=F×F, W=1, and |H|₂=q⁶ by the class count. A Sylow 2-subgroup therefore maps isomorphically onto a Sylow subgroup of A². Its image contains (1+N,1) with rank N=1. Its lift in H belongs to F²×F² by the affine-lift and translation properties, a contradiction.

For one field coordinate, Λ is F times a union of inner classes containing at least one high class. Their squares imply W=1, forcing q³ to divide the total selected size on the inner coordinate. Reduction modulo q forces both low classes or neither of them, since their residues are 1 and −1. Their combined contribution is divisible by q³. The high contribution is one of qn, q(q−1)n or q²n. Each fails divisibility by q³ since n is odd. This excludes every field-coordinate case.

## The smallest field and the seven operations

At q=2 the torus proof of cocycle vanishing does not apply. The [GAP 4.15.1 certificate](code/verify_affine_square_32.g) constructs X=AGL₃(2) on its eight points and computes Aut(X) of order 2688. Its only outside involutions form a class of size eight, all fixing V pointwise. If a coordinate action is outer then all labels in that coordinate, and hence all translations in the projected K, centralize V. Since C_X(V)=V, they cannot generate X.

For two inner coordinates the actual X-classes are 1, P of size 7, and two high classes of size 42 each over nonidentity linear involutions. The certificate multiplies each high class with itself and checks that its square contains 1 and every X-element of order two or three. If any high-high pair is selected, H can therefore have no prime divisors other than seven. Then |H|≤49 since |X|=1344, whereas |Λ|≤92² and 49·92²<1344². If a (high,P) pair is selected, W=1 and H∩(X×V) is a 7-group injecting into the first A, so its order is at most seven. Projecting onto the second A gives |H|≤7·168. With high-high pairs excluded there are at most 64+2·84·8 selected marks, fewer than 1344²/(7·168), again impossible. The same applies in the opposite orientation. The remaining high classes must pair with 1. A selected (high,1) forces H∩(X×1) to be a 7-group of order dividing seven. Thus |H| divides 7·1344, and L is a multiple of 192. The possible low-low cell sizes are 1,7,7,49 and the four high-singleton cells have size 42 each, with at least one selected in each orientation. Their sum is at most 232 and none of the allowed sums equals 192, as the certificate checks. This excludes all factor-preserving actions at q=2.

The same certificate enumerates regular subgroups in the group generated by V and a fixed Sylow 2-subgroup of the linear complement. Every regular subgroup has 2-power linear image and can be moved inside that group by a linear conjugation. The final conjugacy orbits are taken under the entire linear complement of order 168. There are 28 regular subgroups in the chosen Sylow group, in eight distinct linear orbits. Removing the translation orbit gives seven loop classes. Their regular subgroups have types C₄×C₂ (three), D₈ (two), C₂³ (one) and Q₈ (one). This corrects the former four-dihedral count in [C0004, Theorem 2.1(4a)](../foundations/C0004.md); the count of seven nontranslation classes agrees. This is a count for the indicated left multiplication group. Other canonical groups at order 1344 are outside this proof.

Independent mathematical and code review of the new deductions is pending.
