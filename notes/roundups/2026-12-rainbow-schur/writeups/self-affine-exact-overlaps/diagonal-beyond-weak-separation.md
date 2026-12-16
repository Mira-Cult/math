# An exact-overlap carpet with both projected weak separation conditions false

This concrete nonconformal example meets the [projection certificate](diagonal-projection-certificate.md) without either projected weak separation condition (WSC). It has a closed-form dimension and its exact collisions are not inherited from repeated generators.

## Maps and statement

Put
$$
 a=5,\quad b=151,\quad c=157,\quad
 D=\{0,1,\ldots,9\}\cup\{10,20,\ldots,100\},\quad
 A=\operatorname{diag}(a/b,a/c).
$$
For each $r\in D$ include $F_r(x)=Ax+(r,r)$, and add $F_B(x)=Ax+(b,c)$.
If $K$ is their attractor, then
$$
 \boxed{\displaystyle
 \dim_H K=\frac{\log((21+\sqrt{417})/2)}{\log(151/5)} .}
$$
The linear part has unequal eigenvalue moduli, so the system cannot be made into Euclidean similarities by linear conjugacy. The set is not contained in a line: $0$, the fixed point $p$ of $F_1$ with both coordinates positive, and $F_0(p)=Ap$ are noncollinear. The 21 generators are distinct, but $F_5F_0=F_0F_B$. No generator is a composition of two or more: their linear parts would differ. If a unit-square convention is needed, the homothety by $1/200$ makes all generators map the unit square into itself.

## Exact map invariant

Encode a symbol as $(r_i,\mu_i)$: the ordinary $r_i\in D$ has $\mu_i=0$, and $B$ has $(r_i,\mu_i)=(0,1)$. Append $\mu_N=0$ at the end of a length-$N$ word. For either denominator $d\in\{b,c\}$ and $\lambda=a/d$, the translation is
$$
 \sum_{i=0}^{N-1}\lambda^i(r_i+d\mu_i)
    =d\mu_0+\sum_{i=0}^{N-1}\lambda^i s_i,\qquad
 s_i=r_i+a\mu_{i+1}.
$$
The same finite record $(\mu_0;s_0,\ldots,s_{N-1})$ represents equality of maps in either coordinate. To prove necessity at fixed positive length, clear $d^{N-1}$ in a translation equality and reduce modulo $d$. Since $\gcd(a,d)=1$ and $|\Delta s_i|\le105<d$, this gives $\Delta s_{N-1}=0$ whenever $N-1\ge1$. Iterate downward, removing the last zero term and clearing the appropriate shorter denominator. The remaining condition $d\Delta\mu_0+\Delta s_0=0$ separates both terms by the same strict bound. Sufficiency follows by substitution. The empty word is unique; distinct lengths have distinct scales. Therefore the two synchronized kernels coincide exactly, and the projected and full map counts are identical.

## Finite growth calculation

The output language of the records can be read by a two-flag nondeterministic automaton. After reading the initial flag $\mu_0$, the state before output $s_i$ is $\mu_i$. On label $s$, a transition from $u$ to $v$ is possible when $s-av$ lies in $D$ for $u=0$, or equals zero for $u=1$. The final flag must be zero. Determinizing, the subsets $\{0\}$ and $\{0,1\}$ are equivalent (both accepting, and every outgoing transition from $1$ already exists from $0$). Call their class $G$ and the nonaccepting singleton $\{1\}$ class $J$. From $G$ there are 20 labels to $G$ and $|(D+a)\setminus D|=14$ to $J$; from $J$ only labels $0$ and $a$ survive, leading respectively to $G$ and $J$. Here $D\cap(D+a)=\{5,6,7,8,9,10\}$. Both initial flags are counted as distinct record prefixes. Thus with adjacency
$$
 M=\begin{pmatrix}20&14\\1&1\end{pmatrix}
$$
the map count at length $N$ is $(1,1)M^N(1,0)^{\mathsf T}$, and its growth rate is the Perron root $\gamma=(21+\sqrt{417})/2<21$. Since $21<151/5$, the dimension formula follows from the [projection certificate](diagonal-projection-certificate.md). No rate from a limiting geometric-overlap estimator is needed.

## Each projected WSC fails

Fix $d=b$ or $c$, $q=d/a=1/\lambda$, $L=\lceil q\rceil=31$ or $32$. The difference set $D-D$ contains every integer in $[-100,100]$: for $1\le k\le100$, take $m=\lceil k/10\rceil$, and write $k=10m-(10m-k)$ with $10m\in D$, $10m-k\in\{0,\ldots,9\}$.

Start the scalar carry $h_0=0$, choose $\delta_0=1$, and thereafter choose an integer $\delta_i$ nearest to $-h_i$ and set $h_{i+1}=q(h_i+\delta_i)$. This gives $h_1=q$, $|h_i|\le q/2$ for $i\ge2$, and $|\delta_i|\le L$. Also $v_5(h_1)=-1$; if $v_5(h_i)=-i<0$, the integer $\delta_i$ cannot cancel its negative valuation, so $v_5(h_{i+1})=-i-1$. Thus the carries are infinitely many distinct numbers in a bounded interval.

Take two distinct carries arbitrarily close. Left-pad the shorter increment word by zeros to the longer length $N$, leaving its terminal carry unchanged. Subtract the two padded words coordinatewise; all increments now lie in $[-2L,2L]\subset D-D$. Realize each as the difference of two ordinary digits. By linearity of the recurrence the resulting two length-$N$ maps have nonzero normalized translation difference $h_j-h_k$: the terminal carry is precisely $\lambda^{-N}$ times their translation difference. These relative maps approach the identity but are never the identity.

For the bounded local multiplicity formulation of WSC, this also produces arbitrarily large clusters of distinct maps. For any finite target $\ell$, construct $\ell$ pairs of equal-scale word maps, choosing blocks from innermost to outermost, swapping the pair order to make each translation difference positive. If the inner blocks have total length $t$, the new block adds to the total translation **normalized at the final scale** a binary choice with gap $\lambda^{-t}\delta$, where $\delta>0$ is that pair's own normalized gap. Choose $\delta$ small enough that the new gap is less than half the least existing positive subset-sum spacing (omit this condition for the first pair) and at most $2^{-j}$ for block $j$. Old gaps stay unchanged in final-scale units. The $2^\ell$ resulting translations are distinct and lie in an interval of length at most the final scale. Evaluating at a fixed projected attractor point shows that $2^\ell$ distinct cylinder maps at one scale hit a ball of that radius. This disproves WSC in the stopping-scale local multiplicity sense too.

## Prior-art scope

Bárány–David, [*Weakly separated self-affine carpets*, arXiv:2506.06851v2](https://arxiv.org/pdf/2506.06851v2), Theorem 1.1, assumes either WSC in **both** principal projections or coordinate ordering and ROSC with WSC in the $y$-projection. This example fails projected WSC in both coordinates, so neither alternative applies, regardless of coordinate naming. Their $\S 5.2$ also uses finite Perron counting for a different exact-overlap example; Perron counting itself is not a novelty claim. The contribution here is the concrete finite invariant, projection argument and beyond-these-hypotheses instance, not priority against every dimension theorem.
