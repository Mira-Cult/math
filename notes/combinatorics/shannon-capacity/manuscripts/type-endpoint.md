# A weighted endpoint and a memory obstruction on the seven-cycle

At the [threshold for agreement](type-tests.md) of the Lovász
and fractional clique cover exponents, it is open here whether
the Shannon exponent also agrees. We reduce this issue to a
single rational type or, equivalently, to one directional
derivative of weighted capacity. We give a strict weighted gain for every positive perturbation where
each fixed regular language has a plateau.

## Contact types

Use [the type notation](type-tests.md#statements), with natural
logarithms and letters numbered $`0,\ldots,6`$ in cyclic order.
For general real probability vectors take $`f_\alpha(p)`$
to be the upper limit of $`n^{-1}\log\alpha(G_{n,p^{(n)}})`$
over lengths tending to infinity and empirical distributions
$`p^{(n)}\to p`$. This is upper semicontinuous by a diagonal
argument. At rational points of full support this agrees with
the fixed-type limit, since one can append $`o(n)`$ fixed
letters to correct frequencies. Indeed take the smallest
admissible length at least $`\max_i n p^{(n)}_i/p_i`$.
The same entropy upper bounds hold by upper semicontinuity of
$`f_\vartheta,f_\kappa`$.

Take $`U=01,V=12,W=34,Z=56`$. Assign these four edges positive
probabilities summing to one. Write $`d_i`$ for the sum of those
incident to vertex $`i`$. Put
```math
   x^*=(1,8,1,6,3,3,6)/9,\qquad p_i=d_i x_i^*.
```
By [the path construction](type-tests.md#attainment-and-rational-approximation)
and (5) there, $`f_\vartheta(p)=f_\kappa(p)=-\sum_i p_i\log d_i`$.
This includes the distribution attaining the threshold $`2+2^{1/9}`$.

**All or none.** If $`f_\alpha(p)=f_\vartheta(p)`$ for even one
such choice of probabilities, then
```math
            f_\alpha(r)\ \ge\ H(r)+\sum_i r_i\log x_i^*
                       \qquad\text{for every distribution }r.       \tag{A}
```
In particular equality holds at every $`p`$ above.

Indeed take independent sets of words of types $`p^{(n)}\to p`$
witnessing the hypothesis along a subsequence. The sum of the word
weights $`\prod_j d_{i_j}`$ is $`D_n=e^{-o(n)}`$ and is at most
one. These weights are probabilities of disjoint events for
independent edge choices, namely that each chosen edge contains
the corresponding letter. Choose $`s\to\infty`$ with $`s=o(n)`$
and $`-\log D_n=o(s)`$. On taking a uniformly ordered sample
of $`s`$ distinct positions,
the probability of any ordered subword is its iid probability
under $`p`$ times $`e^{o(s)}`$, uniformly. Each successive draw
has relative error $`o(1)`$ since $`p>0`$. Hence for some choice
of positions the words having prescribed type $`r^{(s)}\to r`$
there carry weight at least
```math
         D_n \exp\left(sH(r)+s\sum_i r_i\log p_i+o(s)\right).
```
Sample edges on all remaining positions. Among words compatible
with these edges outside, the retained subwords are distinct and
independent. Taking expectations bounds the last display above by
$`\alpha(G_{s,r^{(s)}})\prod_i d_i^{s r_i^{(s)}}`$.
This proves (A). The same sampling argument applies in
any graph with a common maximizing vector for the two upper
exponents at a full-support type and a clique distribution
as in (5) of [the type proof](type-tests.md#which-types-meet-both-upper-bounds).

## Equivalent first derivative

Let $`\Lambda(t)`$ be the capacity with product weights from
```math
       w(t)=(1+t,2,1+t,1,1,1,1), \qquad t\ge0 .
```
Thus $`\Lambda(t)`$ is the supremum over $`n`$ of the $`n`$-th
root of the maximum total weight of an independent set. Then
```math
   \Lambda(0)=4,\qquad \Lambda'_+(0)\le 2/9,
```
and equality in the derivative is equivalent to (A). In particular
it is equivalent to equality in the entropy bound at the single
rational type $`(1,16,1,6,3,3,6)/36`$.

The four edges with equal probabilities give the upper bound
at zero. The independent set $`\{1,3,6\}`$ attains it. By
concatenation and the polynomial number of types,
```math
    \log\Lambda(e^s-1)=
       \max_p \big(f_\alpha(p)+p_1\log2+s(p_0+p_2)\big).
```
Indeed every limiting type gives a lower bound and an optimal
sequence has a subsequence with a convergent type carrying at
least a polynomial fraction of the weight. The right derivative
at zero of this maximum is the largest $`p_0+p_2`$ among the
maximizers at zero, by compactness and upper semicontinuity.

For each such maximizer take a maximizing theta-body vector $`x`$.
Every step in
```math
 f_\alpha(p)+p_1\log2
 \le H(p)+\sum_i p_i\log(w_i(0)x_i)
 \le \log\sum_i w_i(0)x_i \le\log4
```
is an equality. Thus $`p_i=w_i(0)x_i/4`$, and all four edges
are tight. The tight-edge argument gives
$`x_0=x_2\le1/9`$, with equality only for $`x=x^*`$.
Indeed if all coordinates lie in $`(0,1)`$, the three gaps
between paths $`012,34,56`$ have angle sum at least $`\pi`$,
and the product of their $`r_e`$'s in
[the angle calculation](type-tests.md#the-angle-constraint)
is $`x_0/(1-x_0)`$. Thus this ratio is at most
$`\cos^3(\pi/3)=1/8`$. Equality forces all three ratios
$`r_e`$ to be $`1/2`$, determining $`x_3=2/3,x_5=1/3`$.
For boundary points apply the interior result to strict
convex mixtures with $`x^*`$.
Consequently $`\Lambda'_+(0)\le2/9`$ with equality
precisely when the asserted rational type attains the entropy
bound, proving the equivalences.

There is a strict increase for **every** $`t>0`$. For each $`n`$
we have
```math
                  \Lambda(t)^n\ge4^n-1+2nt.
```
Start with all words on $`\{1,3,6\}`$, delete $`3^n`$, and
replace the words with just one letter different from $`3`$,
in position $`i`$, by
```math
        3^{i-1}e4^{n-i}\ (e=0,2),\qquad
        4^{i-1}5 3^{n-i}.
```
Each unchanged word separates from a replacement away from its
exceptional position. Replacements of the same form with different
positions separate at the later one, and those of opposite forms
at the earlier. At equal positions use independence of
$`\{0,2,5\}`$. Counting weights proves the inequality.

## A finite-state obstruction

Let $`L`$ be any regular language over the seven letters such
that $`L`$ at each length is independent. There exists
$`\varepsilon_L>0`$ such that
```math
  \limsup_{n\to\infty}
       \left(\sum_{u\in L,\ |u|=n}\ \prod_j w_{u_j}(t)\right)^{1/n}
                  \ \le\ 4 \quad(0\le t\le\varepsilon_L).
                                                                    \tag{B}
```
Thus no one regular language realizes the strict increase above.
More generally use any edge probabilities defining $`d`$ above
and weights $`d_0(1+t),d_2(1+t)`$ on $`0,2`$, with $`d_i`$
on other letters. Then the same statement holds with right side
one. In particular such a language has a strict entropy loss at
every displayed contact type with positive edge probabilities.

Replace $`1`$ by two nonadjacent twins $`1_U,1_V`$, keeping all
their adjacencies to the other letters. Include every lift of
every word. This preserves regularity and independence, and the
new letters have respective weights given by the probabilities
of $`U,V`$. Equivalently the eight letters lie in four cliques
```math
              U=\{0,1_U\},\quad V=\{2,1_V\},\quad
              W=\{3,4\},\quad Z=\{5,6\}.
```
At zero the weight of a letter is its clique probability. The
choice of equal probabilities gives (B) after rescaling by four.

Use a deterministic finite automaton with all states accessible
from the initial state and leading to acceptance, allowing missing
transitions. We may assume the language is nonempty. Distinct
paths with the same start, finish and length have separated
output words. Indeed prepend and append common paths to obtain
accepted words, which are distinct by determinism. Call the
clique of a letter its label. In particular a label word together
with the start and finish determines at most one path.

Consider a strongly connected component. If some label word
of length $`m`$ is absent even with arbitrary start and finish
in the component, the total weight of its internal paths of
length $`n`$ at zero is at most
$`D^2(1-\eta)^{\lfloor n/m\rfloor}`$, where $`\eta>0`$
is the probability of that word and $`D`$ the number of states.
This follows by sampling independent labels in disjoint blocks.
For small positive $`t`$ the additional factor $`(1+t)^n`$
still gives exponential decay.

We claim that a component admitting every label word contains
**no** transition outputting $`0`$ or $`2`$. Its internal path
weights thus sum to at most $`D^2`$ for every length and $`t`$.
This proves (B) and its generalization since an entire path
visits components without repetition and the possible divisions
of its length are polynomially many. At a contact type, positive
frequency of $`0,2`$ would pay the exponential factor
$`(1+t)^{n(p_0+p_2+o(1))}`$, proving the stated strict loss.

### Reducing paths to permutations

Inside such a component let $`M_v`$ count paths of label word
$`v`$, by start and finish. These nonzero $`0,1`$ matrices multiply
by concatenation. Among nonempty words choose a product of
minimum real rank and take an idempotent positive power $`E=M_z`$,
which exists by eventual periodicity. Its rank is unchanged by
minimality. Write $`I`$ for its diagonal ones. Then
```math
      |I|=\operatorname{rank}E,\qquad E[I,I]=\mathrm{Id},
               \qquad E=E[:,I]E[I,:].
```
Indeed rank equals trace. An off-diagonal one between two
diagonal ones would give an entry of $`E^2`$ at least two.
The last factorization now follows from the rank.

The matrices $`F_v=(E M_v E)[I,I]`$ are permutations. They have
full rank by minimality and the factorization. They form a finite
semigroup by $`F_u F_v=F_{uzv}`$, hence their inverses also belong
to it. A nonnegative matrix with nonnegative inverse permutes
the extreme rays of the nonnegative orthant, and here every
nonzero entry is one.

Choose any transition of the component. By strong connectivity
choose words $`r,s`$ of labels along paths connecting a state of
$`I`$ to its start and its finish to a state of $`I`$.
For each label $`\ell`$, paths of label
$`z r\ell s z`$ between states of $`I`$ thus give a permutation
$`\phi_\ell`$, and each path is unique for its starting state.
The chosen transition is one of the middle transitions, since
the paths of label $`z`$ can loop at the selected states.

Form a simple graph on $`I`$ by joining distinct states reached
from a common start by paths of equal length with confusable
outputs. Here confusable means equal or adjacent coordinatewise.
Each $`\phi_\ell`$ is an automorphism. Appending paths for that
label preserves confusability, since corresponding letters lie
in the same cliques. The permutation therefore preserves edges,
and the graph is finite.

For different labels, paths from equal or adjacent states going
to states that are equal or nonadjacent must have **separated
middle letters**. Otherwise append them to the witnessing paths,
or simply begin at the common state. Distinct final states would
be joined and equal final states would contradict separation of
distinct paths with common start and finish.

### Lifting a four-cycle

Represent each path by its pair of states $`(a,p)`$, where
$`a=\phi_\ell(p)`$. Two paths of different labels therefore
separate at their middle letters whenever the second entries
are equal or adjacent and the first entries are equal or
nonadjacent.

Arrange the labels in cyclic order $`U,V,W,Z`$. Any prescribed
path of any one label extends to four paths, one per label,
satisfying this condition on every successive pair including
the last and first. Indeed for the opposite label choose
$`(c,x)`$ with $`x=p`$ if its image there is nonadjacent to
$`a`$, allowing equality. Otherwise take $`c=a`$, so $`x`$ is
adjacent to $`p`$ by the automorphism property.

For either remaining label, if $`x=p`$, try the path starting
at $`p`$. If its image is adjacent to $`a`$ or $`c`$, take
instead the path ending at that one of $`a,c`$, whose start is
adjacent to $`p`$. This works since $`a,c`$ are equal or
nonadjacent. If $`c=a`$, try starts $`p,x`$. If both images
are adjacent to $`a`$, take the path ending at $`a`$, whose
start is adjacent to both $`p,x`$.

But separated middle letters around that cycle cannot include
$`0`$ or $`2`$. Either forces the other, then $`4`$ in $`W`$
and $`5`$ in $`Z`$, which are adjacent. This proves the claim.

The argument gives a gap depending on the language. It neither
decides the derivative for unrestricted codes nor proves a
strict gap at the threshold.
