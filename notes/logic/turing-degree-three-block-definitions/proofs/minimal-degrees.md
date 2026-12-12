# Two distinct degrees below $`0'`$ have the same $`\Pi_2`$ and $`\Sigma_2`$ one-types

Here $`\Pi_2`$ means a finite first-order prefix of the form $`\forall\bar y\exists\bar z`$, with a quantifier-free matrix in $`\{\le,=\}`$. Everything is evaluated in the **full** Turing degrees, and the formulas have no parameters. The result implies a lower bound of three blocks for any uniform bound on singleton definitions for all degrees below $`0'`$. It does not assert that every nonzero degree fails to have a $`\Pi_2`$ definition.

## 1. A computable host for all finite pointed lower intervals

Effectively list the finite lattices $`L_i`$ with marked atoms $`b_i`$, writing $`0_i`$ for the least element of $`L_i`$. Form a poset $`L`$ of sequences with either of two normal forms:

* Type 0: $`x_i=0_i`$ except at finitely many coordinates, and $`b_i\nleq x_i`$ for every $`i`$.
* Type 1: $`b_i\le x_i`$ for every $`i`$, and $`x_i=b_i`$ except at finitely many coordinates.

Use coordinatewise order. Coordinatewise meet stays in $`L`$: if either operand has type 0 so does the meet; two type-1 sequences have type-1 meet. To join, first form the coordinatewise joins $`z_i=x_i\vee y_i`$. If they are of type 0, keep them; otherwise the join is $`(z_i\vee b_i)_i`$, which has type 1. In the second case every upper bound must have type 1, so it must be above this displayed join. In particular this is a lattice with least element $`\mathbf 0=(0_i)_i`$ and atom $`\mathbf b=(b_i)_i`$. A sequence below $`\mathbf b`$ is either type 0, hence is $`\mathbf 0`$, or type 1, hence is $`\mathbf b`$.

The presentations of $`L`$ and $`L\times L`$ are computable. Codes are the type bit and the ordered finite list of deviations from its default, with only genuine deviations allowed. Equality, order, and joins are computed from the finite lattices at the finitely many exceptional coordinates, together with the known comparison $`0_i<b_i`$ of the common default types. Validity and enumeration of the finite operation tables and marked atoms are computable. No oracle is needed.

Embed $`L_i`$ in $`L`$ by taking coordinate $`i`$ equal to the original input $`x`$. Use off-axis entries $`0_j`$ if $`b_i\nleq x`$, and $`b_j`$ otherwise. This is an order embedding sending $`0_i,b_i`$ to $`\mathbf 0,\mathbf b`$; its image is the **entire** lower interval beneath the image of the top of $`L_i`$. In fact, any element below the top image has the off-axis entries bounded by $`b_j`$. Type 0 forces these entries to be zero by the atom property; type 1 forces them to equal $`b_j`$. In either case its $`i`$-th entry determines it by the same rule. Hence finite joins are preserved as well. In $`L\times L`$, place this interval in either factor with the other factor fixed at its bottom. No new points of the other factor enter that lower interval.

Apply [Lerman, *Degrees of Unsolvability*, Chapter XII](https://www.cambridge.org/core/books/abs/degrees-of-unsolvability/initial-segments-of-d00/4231E0025CEB45E5321483C621BECBA6), [Theorem 5.1, pp. 256–257](https://www.academia.edu/126415811/Chapter_XII_Initial_Segments_of_mathcal_D_0_0_), which realizes every recursively presentable upper semilattice with least element as an interval $`[0,g]`$ for some $`g\le 0'`$. Apply it to $`L\times L`$ (a formal greatest element can harmlessly be added). Since $`[0,g]`$ is downward closed in the full degrees, both marked atoms give actual minimal degrees $`b^{(1)},b^{(2)}`$ in the full degree poset, and each has a copy of every finite pointed lattice as a genuine principal lower interval, taking its mark to $`b^{(j)}`$. These degrees are distinct. Both are strictly below $`0'`$: they are incomparable and lie below $`g\le 0'`$.

## 2. Finite end extensions over true joins

Let $`U`$ be a finite actual sub-upper-semilattice of the degrees with bottom 0 and top $`t`$. Suppose a finite poset $`V`$ extends the induced order on $`U`$ and has no new element below an element of $`U`$. Then $`V`$ embeds into the full degrees over $`U`$. For each new $`w`$, put

```math
h(w)=\bigvee\{u\in U:u\le_V w\}.
```

If there is no old predecessor, use 0 as the empty join; for the application $`0\le_V w`$ for all $`w`$. Require, more generally, that every old $`u\le h(w)`$ be an old predecessor of $`w`$ in $`V`$. This extra condition is needed for arbitrary $`V`$, and holds in the application because $`V`$ originally comes from a true interval copy of $`U`$ with its true joins. For each new $`r`$ choose a fair independent random real $`G_r`$ and put

```math
f(w)=h(w)\vee\bigvee_{\substack{r\in V\setminus U\\r\le_V w}}\deg(G_r),
  \qquad f(u)=u\quad(u\in U).
```

Old-to-new positive relations hold via $`h(w)`$, and new-to-new positive relations hold by nesting the predecessor sets. For each old $`u\nleq_V w`$, one has $`u\nleq h(w)`$ by the stated condition. Conditional on an oracle of degree $`h(w)`$, the join of the finitely many displayed random reals does not compute a representative of $`u`$, with probability one. This is the relativized null-cone lemma: if a fixed machine computes a given $`A`$ from $`B`$ and a random real with positive probability, there is a finite cylinder on which that output event has probability $`>1/2`$. Relative to $`B`$, enumerate the probabilities of convergent computations giving each output bit in the cylinder until one exceeds $`1/2`$; this computes the corresponding bit of $`A`$. Thus $`A\le_T B`$. A finite join of independent fair reals is again fair up to a computable reindexing.

For $`w\nleq_V w'`$ with $`w,w'`$ new, the displayed join for $`w'`$ omits $`G_w`$. Conditional on all the other $`G_r`$, the oracle given by their join with a representative of $`t`$ computes only countably many possible $`G_w`$; so $`G_w`$ is not computable by it almost surely. This prevents $`f(w)\le f(w')`$ and also prevents any new element from being below an old element. A finite union of null exceptional sets completes the proof. In particular, the embedding preserves all failures of order and all equalities.

## 3. Transfer of parameter-free formulas

Fix one of the two marked degrees $`b=b^{(j)}`$ and any actual minimal degree $`c`$. Assume

```math
\mathcal D\models\forall\bar y\,\exists\bar z\,\theta(b,\bar y,\bar z).
```

Given any $`\bar y`$ in the full degrees with the distinguished element interpreted as $`c`$, take $`U`$ to be the true join closure of $`\{0,c,\bar y\}`$. It is finite; its greatest element is the join of the generators. It is a lattice because the meet of any two elements is the join of their finitely many common lower bounds. Its distinguished $`c`$ is a marked atom. Copy it to a principal lower interval under the first construction with the mark at $`b`$. Obtain witnesses $`\bar z`$ there in the full degrees. Every witness below the top of the interval already belongs to that copy of $`U`$. Every other witness is not below any member of the copy, so its finite induced diagram with the copy is an end extension. The old predecessors of each new witness are closed under true joins, which gives exactly the needed condition on $`h(w)`$ in Section 2. Apply that construction over the original $`U`$, with the same finite diagram transported there, and keep the witness values that already belong to $`U`$. As $`\theta`$ is quantifier-free and the finite diagram is preserved, this gives the required witnesses at $`c`$.

Taking $`b,c`$ to be the two marked degrees in either direction proves equality of their $`\Pi_2`$ one-types, and by negation also their $`\Sigma_2`$ one-types. The arbitrary challenge and the new witnesses in this argument are allowed above $`0'`$, as required by evaluation in the full Turing degrees. The only use of the below-$`0'`$ embedding is to put the two distinguished degrees in the target range.
