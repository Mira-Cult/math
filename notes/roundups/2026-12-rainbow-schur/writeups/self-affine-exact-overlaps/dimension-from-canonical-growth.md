# Certified Hausdorff dimension from exact-overlap automata

This is a result for the input class specified below, not a dimension formula for arbitrary self-affine systems. The algorithm allows arbitrary exact word overlaps. It uses finitely many integer/algebraic operations and rational error bounds, with no polynomial-time claim.

## 1. Represented class and theorem

Input consists of a common nonsingular rational matrix $A$, a rational $0<\rho<1$ with $\|A^{w_i}\|_2\le\rho$ for each supplied exponent, and finitely many pairs $(w_i,t_i)$ with positive integer $w_i$ and rational vector $t_i$. The maps are $F_i(x)=A^{w_i}x+t_i$. At least one map is supplied. This is a representation of a subclass of the canonical input; the common base and exponents are part of the supplied data, not inferred for every arbitrary tuple. Each norm bound can be checked by positive semidefiniteness of $\rho^2 I-(A^{w_i})^{\mathsf T}A^{w_i}$. In particular one can take $m_0=w_1$ as a power with $\|A^{m_0}\|_2\le\rho$; the base $A$ itself need not be Euclidean contractive.

We treat either:

- $d=1$ and $A=\lambda\in(0,1)$;
- $d=2$ and $A$ has nonreal conjugate eigenvalues $\lambda e^{\pm i\theta}$ with $\theta/\pi$ irrational. Here $\lambda=\sqrt{\det A}\in(0,1)$.

In the planar case, the irrationality condition is decidable in this rational class. Write $\mu,\bar\mu$ for the eigenvalues. The ratio $r=\mu/\bar\mu=e^{2i\theta}$ has
$$
 r+r^{-1}=\frac{(\operatorname{tr}A)^2}{\det A}-2\in\mathbb Q.
$$
If $r$ is a root of unity this rational value is an algebraic integer, hence an integer. Conversely an integer value in $[-2,2]$ is one of $-2,-1,0,1,2$, each giving roots of unity by the quadratic equation for $r$. Thus the stated eligibility tests are finite exact tests. For nonreal eigenvalues one can explicitly choose an algebraic real basis making $A$ equal to $\lambda R_\theta$: with $\mu=u+iv$, let $J=(A-uI)/v$, so $J^2=-I$, and use the basis $e_1,Je_1$. These basis vectors are independent over $\mathbb R$. This change of coordinates is bi-Lipschitz, hence preserves Hausdorff dimension, though $A$ need not be a similarity in the original Euclidean coordinates.

**Theorem.** Construct the finite trimmed graph $D$ of canonical representatives described below, let $M_D$ be its adjacency matrix counting **digit-labeled edges**, and put $\gamma=\rho(M_D)$, spectral radius (not the supplied contraction bound). For the original attractor $K$,
$$
       \dim_H K=\min\!\left(d,\frac{\log\gamma}{-\log\lambda}\right).
\tag{1}
$$
This gives a deterministic algorithm returning rational $l\le\dim_H K\le u$ of width at most $2^{-n}$ on every eligible input, including systems with exact overlaps and repeated representations. In this class (1) is Hausdorff dimension, not an approximation to affinity dimension.

The finite-state equality result below has a broader scope than (1): it needs only a common nonsingular rational contracting $A$, in any dimension. Nothing here promotes its word growth to Hausdorff dimension for all such matrices.

## 2. Weighted words as a regular language

Clear all translations' denominators by a homothety, which does not change dimension. Let $\mathcal D\subset\mathbb Z^d$ contain the translated vectors $t_i$ and zero. A digit $u\in\mathcal D$ stands for the map $x\mapsto Ax+u$. Its length-$m$ word $u_0\cdots u_{m-1}$ stands for
$$
       x\mapsto A^m x+\sum_{j=0}^{m-1}A^j u_j,
\tag{2}
$$
composed in the displayed outer-to-inner order. Encode generator $i$ by $t_i0^{w_i-1}$. The regular language
$$
       L=(\,\bigcup_i\{t_i0^{w_i-1}\}\,)^*
$$
contains exactly the unit-step encodings of concatenated original maps. Two different parses of one encoding are harmless: they represent the same composition (2). Length is total weighted length, never the number of original codewords. Different unit lengths correspond to different linear parts: $A^\ell\ne I$ for all $\ell>0$ since $A$ is nonsingular and has a contractive power.

## 3. An exact-equality automaton, not a near-overlap test

For a pair of synchronized equal-length digit words use $d_j=u_j-v_j$. Reading left to right, start at zero and update $c_{j+1}=A^{-1}(c_j+d_j)$. Acceptance means ending at zero. On an exact collision of length $N$, every intermediate carry has **both** forms
$$
 c_k=\sum_{j<k}A^{j-k}d_j
     =-\sum_{j=k}^{N-1}A^{j-k}d_j .
\tag{3}
$$
Let $M_0$ bound the largest digit-difference Euclidean norm (e.g. maximum $\ell_1$ norm). For each $0\le r<m_0$ use a rational bound $U_r\ge\|A^r\|_2$, e.g. its sum of absolute matrix entries. Then $\|A^{qm_0+r}\|_2\le\rho^q U_r$ and $\|c_k\|_2\le R=M_0\sum_{r=0}^{m_0-1}U_r/(1-\rho)$ by the **second** expression in (3). This also works in nonnormal Euclidean coordinates; it is not a bound on forward carries which cannot close.

**A fast integral case.** If $A=B/b$ with integer nonsingular $B$, $b>0$, and $\gcd(b,|\det B|)=1$, (3) makes the coordinates both rationals with denominator supported on $\det B$ and rationals with denominator supported on $b$. They are therefore integers. This includes every rational scalar in lowest terms, and each individual reduced rational coordinate in a diagonal base. This case needs no algebraic matrix calculation.

**General rational A.** Choose an algebraic Jordan basis $S$ for $A$, with $J=S^{-1}AS$ in Jordan form over a number field $F$. Choose a positive integer $D$ such that $DS$ and $DS^{-1}$ have algebraic-integer entries. This is effective: compute the algebraic eigenvalues and Jordan basis by exact field arithmetic and row reduction; for any algebraic entry $\xi$ the leading coefficient $l$ of a nonzero integer polynomial of it makes $l\xi$ integral (substitute $\xi=(l\xi)/l$ and make the resulting polynomial monic). Use the product of the selected positive leading coefficients. For planar nonreal eigenvalues there is a simple explicit version: if $A=B/b$, $\mu,\bar\mu$ are the eigenvalues of integer $B$, and $B_{12}\ne0$ (forced by nonreal eigenvalues), take columns $(B_{12},\mu-B_{11})^{\mathsf T}$ and its conjugate. They are integral over $\mathbb Z$; multiplying the inverse by $D=|\operatorname{Norm}(\det S)|=B_{12}^2 |(\operatorname{tr}B)^2-4\det B|$ makes it integral as well. For a rational scalar or diagonal base one can take $S=I$ and $D=1$.

For any prime $p$, choose a nonarchimedean absolute value on $F$ extending the rational $p$-adic one. Algebraic integers have norm $\le1$; hence in the coordinate max norm the row operators $S,S^{-1}$ have norm $\le p^{v_p(D)}$, by the ultrametric inequality. Apply (3) in Jordan coordinates. On a block with eigenvalue $|\beta|_p\le1$, all nonnegative powers of the block have norm $\le1$, by the binomial formula (integer binomial coefficients and nonnegative powers of $\beta$); use the second expression in (3). On a block with $|\beta|_p>1$, all negative powers have norm $\le1$, by the finite expansion
$$
  (\beta I+U)^{-q}=\sum_{\ell=0}^{d-1}(-1)^\ell
        \binom{q+\ell-1}{\ell}\beta^{-q-\ell}U^\ell
  \quad(q\ge1,\ U^d=0);
$$
use the first expression. The digits are integer vectors, so $\|S^{-1}d_j\|_p\le p^{v_p(D)}$. Taking the maximum over the blocks and multiplying back by $S$ gives $\|c_k\|_p\le p^{2v_p(D)}$ for every $p$. As $c_k$ is rational, this says $D^2c_k\in\mathbb Z^d$. This proof does not need to decide the $p$-adic size of any eigenvalue in the algorithm. Only the bound $D$ is needed. In the fast integral case take $D=1$.

Enumerate the rational lattice $D^{-2}\mathbb Z^d$ in the coordinate box with radius $R$. Keep the synchronized update when it lands in this box-lattice; otherwise reject that path. Accept at state zero. Membership is exact rational arithmetic with finitely many states. Equation (3) shows that **every** exact collision has its entire path among the states. Conversely, any accepted path must have $c_m=0$ in (3), hence is an actual equality of affine maps (2). Bounding by a box may admit extra intermediate states but cannot admit a false equality. This is a finite-*word* zero test; it does not assert a bounded set of *near*-overlap types or recognizability of all infinite zero representations.

Take any fixed total order on $\mathcal D$. Intersect this synchronized relation with $L\times L$ and the regular condition “the second word is lexicographically smaller” of the same length. Project onto the first word; by closure of regular languages under synchronized finite-state projection this is regular. Subtract it from $L$. The result $L_{\rm can}$ contains **exactly one** accepted word for every affine map at a weighted length. This uses same-length lexicographic order on a finite set, not a least infinite expansion. A deterministic automaton for $L_{\rm can}$ follows by subset construction and complementation. Trim states not both accessible from the start and able to reach a final state. In its adjacency matrix count distinct digit labels separately even if they lead to the same state.

Let $N_n=|L_{\rm can}\cap\mathcal D^n|$. The standard finite matrix path count yields $N_n\le C_\epsilon(\gamma+\epsilon)^n$ for every $\epsilon>0$. Arbitrarily long accepted words exist (repeat one generator), so the trim graph has a recurrent component and $\gamma\ge1$. Let $q$ lie in a strongly connected component attaining $\gamma$, fix a path with label $p$ from the start to $q$, and fix a path with label $s$ from $q$ to a final state. Write $M_n$ for the number of length-$n$ return words at $q$ **within that component**. Perron–Frobenius for an irreducible nonnegative matrix, along multiples of its period when needed, gives
$$
             \limsup_{n\to\infty}M_n^{1/n}=\gamma .
\tag{4}
$$
The determinism and digit multiplicities make these counts counts of distinct words, not counts of nondeterministic parses or repeated copies of a map.

## 4. Upper cover and the free return-block subsystems

Let $w_{\max}=\max_i w_i$. On every infinite original address, the first time its cumulative weight reaches $n$ has weight $m\in[n,n+w_{\max}-1]$. The corresponding cylinder map is represented by some canonical word, so these $N_m$ maps over the indicated weights cover $K$ by its images. The diameter of any such image is $\le C_K\lambda^m$, by the scalar or the fixed linear conjugacy in §1, with no assumption of disjointness. For $r>\log\gamma/(-\log\lambda)$, take $\epsilon>0$ so that $(\gamma+\epsilon)\lambda^r<1$. The cover's total $r$-dimensional cost tends to zero, proving the upper half of (1), clipped by $d$.

For any $n>0$ with $M_n\ge1$, regard the $M_n$ return words at $q$ as a new finite IFS $\mathcal B_n$; all its maps have linear part $A^n$. **Their semigroup is free.** Distinct concatenations of the same number of blocks give distinct digit words because they are split into fixed-length $n$-blocks. Both, on inserting the **same** access $p$ and coaccess $s$, lie in $L_{\rm can}$. If the unaided words gave the same affine map, composing with the same maps for $p,s$ would give equal maps at identical length, contradicting canonical uniqueness. Different numbers of blocks give different nonidentical powers of $A$, so do not collide either. This argument does not require any one return word to be an original parse or a concatenation of complete original letters.

Likewise the return-block attractor $K_n$ satisfies $F_p(K_n)\subseteq K$. For each infinite block sequence, close any finite concatenation using the same suffix $s$. The resulting word with access $p$ is in $L_{\rm can}\subseteq L$, and so its map sends $K$ into $K$. Evaluating these extensions at a fixed $x_0\in K$ converges to the point of $F_p(K_n)$ coded by the infinite block word: the necessary evaluation tail $F_s(x_0)$ is fixed and is contracted by ever longer prefixes. $K$ is closed. Thus no unproved “all DFA cycles are source IFS words” assertion is used.

In dimension one the block maps are algebraic similarities with no exact overlaps, so [Hochman 2014, Theorem 1.5](https://doi.org/10.4007/annals.2014.180.2.7) gives
$$
         \dim_H K_n=\min(d,\log M_n/(-n\log\lambda)).
$$
In dimension two conjugate by the algebraic real basis of §1. All linear parts of the new block IFS are $\lambda^n R_{n\theta}$, whose orthogonal action is linearly irreducible: it leaves no real line invariant since $\theta/\pi$ is irrational. Even a finite invariant union of lines is impossible (each fixed line would have a periodic orbit). Translations after conjugacy are algebraic and the no-exact-overlap property is unchanged. Hence [Hochman, higher-dimensional Corollary 1.7](https://arxiv.org/abs/1503.09043) gives exactly the same assertion for $d=2$. For $M_n=1$ the conclusion is merely dimension zero and also follows directly. If explicit exponential separation is desired, the original rational translations of distinct $k$-block compositions differ in some coordinate by at least $b^{-nk}$ for a common integer denominator $b$ of the entries of $A$ (translations were scaled to integers); bi-Lipschitz conjugacy preserves this lower bound up to a fixed positive constant. Thus the relevant scale separation is not an assumed numerical tolerance.

By (4), taking these block lower bounds along the period subsequence yields the lower half of (1). No exact-overlap theorem has been applied to the **original** overlapping IFS.

## 5. Certified intervals and examples beyond weak separation

There is a uniform finite algorithm: validate the supplied class, integerize the translations, compute $D$ or use the fast integral case, build and determinize the synchronized smaller-twin language, trim the canonical graph, and compute the largest nonnegative real spectral root across its strongly connected blocks. The spectral radius of a nonnegative integer block is algebraic (Perron–Frobenius) and is the largest real root of its characteristic polynomial. One can use exact integer polynomial arithmetic and real root isolation, then rational bounds for $\lambda,\log\gamma,\log\lambda$; $\lambda<1$ ensures that eventually the divisor interval excludes zero. Clipping by $d$ and refining until width $\le2^{-n}$ proves termination. An alternative that avoids characteristic polynomials uses the minimum and maximum row sums of powers on each irreducible nonzero block: their $n$-th roots enclose the block radius and tend to it by comparison with the positive Perron vector. Take the maximum of these enclosures across blocks. Zero spectral blocks and the case $\gamma=1$ pose no logarithm problem for the nonempty original language. Rounding for log can use the absolutely convergent series for $2\operatorname{artanh}((x-1)/(x+1))$, after factoring out a power of two. No bound that is polynomial in the bit length of the carry radius, DAG determinization size, or requested error is asserted.

For concrete planar controls put $B=\begin{pmatrix}0&-2\\1&1\end{pmatrix}$, $A=B/3$. Then $\det B=2$, $\|A\|_2=\sqrt{3+\sqrt5}/3<4/5$, and the eigenvalue ratio test is $1/2-2=-3/2\notin\mathbb Z$. In the original Euclidean coordinates $A^{\mathsf T}A$ is not scalar. Let $e=(1,0)^{\mathsf T}$.

- For homogeneous digits $0,Be,3e$, there is an equal-map pair $(Be,0)$ and $(0,3e)$. No single generator is another or a composition (different attenuation or translation). With digit order $0<Be<3e$, any canonical word avoids the contiguous factor $(Be,0)$ because replacing it by $(0,3e)$ is lexicographically smaller and preserves the map. In disjoint successive pairs there are at most eight choices, so $\gamma\le\sqrt8<3$. The naive similarity dimension $\log3/\log(3/\sqrt2)$ is already below 2, and the overlap causes a strict drop from it.
- With the nine residue digits $\{0,1,2\}^2$, distinct words of the same length give distinct translations. Multiply the difference by $3^{n-1}$, reduce modulo 3, and use invertibility of $B\bmod3$ to identify the last digit; repeat. Add $3e$ to this alphabet; it now has the nonredundant word collision above and still at least $9^n$ distinct translations at unit length $n$. Those translations stay in a bounded region, so some distinct pair have distance $O(3^{-n})$. Their relative map at common linear part $A^n$ is a nonzero translation of size $O(\lambda^{-n}3^{-n})\to0$, since $3\lambda=\sqrt2>1$. Thus the identity is accumulated by nonidentity relative cylinder maps, showing failure of weak separation. The finite exact-equality automaton still applies.

The source boundary matters. The [Lau–Ngai finite-type theorem](https://doi.org/10.1016/j.aim.2006.03.007) obtains spectral data under conditions implying weak separation. The example above shows that those conditions cannot be presumed on our whole adopted class. The exact digit carry is related to finite-state schemes for numerical representations; compare [Frougny–Pelantová on infinite zero representations](https://arxiv.org/abs/1512.04234), which is a different infinite-language problem. The [Hochman–Rapaport planar theorem](https://doi.org/10.4171/JEMS/1127) and self-affine affinity estimates are not used as black-box dimension answers for these overlapping inputs. What is used here is the exact synchronized finite-word quotient, regular growth, and transfer to the cited **free** similarity subsystems. No exclusive novelty or extension to arbitrary planar rational affine systems is claimed.
