# Completing an exchange with two labels left open

Let $`A,B`$ be the labelled disjoint bases of a finite matroid $`M`$
restricted to their union. Write $`A=D+\{a,b\}`$ and $`B=E+\{c,d\}`$.
Suppose there are orders of $`D`$ and $`E`$ such that exchanging the two
lists pairwise from the start gives a serial prefix, and exchanging
the same lists in reverse order also gives a serial prefix from
the original bases. Then a full exchange exists, computable in
polynomial time given the two lists.

In particular the hypothesis holds whenever a bijection $`D\to E`$
has the property that every subset of $`D`$ can be simultaneously
exchanged with its image, keeping both bases.

## Proof

At each cut in the given forward list let $`U,W`$ be the current sets
of labels from $`D+E`$ in the first and second bases. Both
$`U+a+b,W+c+d`$ and $`U+c+d,W+a+b`$ are pairs of bases, by the forward
and reverse hypotheses respectively. In the two rank-two matroids
obtained by contracting $`U`$ and $`W`$ separately and restricting to the
four remaining labels, both $`ab`$ and $`cd`$ are bases.

If at any cut some mixed pair (one member of each of $`ab,cd`$) is a
basis in the first matroid and its complement a basis in the second,
perform the two residual exchanges there. The rest of the list
finishes by the reverse hypothesis.

Otherwise in each of the two matroids exactly two mixed pairs are
parallel pairs. Indeed independent pairs $`ab,cd`$ permit at most two
parallel pairs each involving one of $`a,b`$ and one of $`c,d`$.
To exclude all four choices, one matroid must have the parallel
pairs $`ac,bd`$ and the other $`ad,bc`$. The two assignments switch
between the initial and final cuts, since $`U,W`$ trade places. Hence
they switch at some step $`x\leftrightarrow y`$ with $`x\in D,y\in E`$.

Immediately before that step contract $`U-x`$ and $`W-y`$ separately
and restrict to $`a,b,c,d,x,y`$. Both rank-three matroids have the
same parallel pairs on contracting $`x`$, and opposite pairs on
contracting $`y`$. Relabel to have $`ac,bd`$ parallel modulo $`x`$ and
$`ad,bc`$ parallel modulo $`y`$. In either rank-three matroid each of
$`xac,xbd,yad,ybc`$ lies on a line. Each pair from $`a,b,c,d`$ is
independent, since it is independent after one of the two contractions.
Thus $`x,y`$ are independent as well, as parallel elements would
give identical contractions. Any triple of $`a,b,c,d`$ is a basis.
For example $`a,b,c`$ span $`x`$ using $`a,c`$ and so span $`x,a,b`$.
Also $`x,y`$ together with any one of the four remaining labels form
a basis. For example $`x,y,a`$ span $`c,d`$ by the two indicated lines.

Now replace the step by $`x\leftrightarrow c`$, $`a\leftrightarrow d`$,
$`b\leftrightarrow y`$. The intermediate triples on the two sides are
$`abc,xyd`$ and then $`bcd,xya`$, all bases by the preceding argument.
Afterwards the residual labels have changed sides, so finish by
the reverse hypothesis.

## A support condition

Use the supports $`P_i,Q_i`$ of the [multiple exchange criterion](acyclic.md).
On $`A`$ draw $`i\to j`$ when $`i\ne j`$ and $`Q_i\cap P_j\ne\varnothing`$.
If deletion of at most two vertices leaves this digraph acyclic,
there is a full exchange. Small ranks are immediate. Otherwise delete
two vertices and let $`D`$ be the remainder. For each $`i\in D`$ choose
any symmetric mate $`d_i\in P_i\cap Q_i`$. The choices are distinct,
since a common mate would give opposite arcs. In a topological order
of $`D`$ the chosen columns in the two support tests on $`D`$ are
triangular in opposite directions, with all diagonal entries present.
Thus every subset exchanges simultaneously with its chosen partners
by the triangular basis test. Apply the result above. Testing all
deletions of at most two vertices and the required supports takes
polynomial time with an independence oracle. A different argument
allows [three deletions](almost-three.md).
