# Covering a fixed positive language with two languages to avoid

For [positive-fragment membership](../README.md#positive-fragment-membership) use finite words including
the empty word, two variables, order, successor and their structural
complements. Predicates have only positive occurrences. For a finite
list of regular languages to avoid, a [cover](horn.md) of $`L`$ is a
finite family of positive languages whose union contains $`L`$, each
member disjoint from at least one language on the list.

Place and Zeitoun's general Covering Problem includes a decision procedure
for ordinary FO² covering ([MFCS 2016, §2, §5.3, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.77/LIPIcs.MFCS.2016.77.pdf)). The hardness
below concerns a fixed covered language and predicate-positive FO² with
successor, so it is a different fragment-specific cover problem.

**Theorem.** For every fixed nonempty finite predicate set there
is a fixed positive language $`L`$, tested by local conditions, such
that existence of a cover with two regular languages $`Y_1,Y_2`$ to
avoid is complete for the recursively enumerable languages. Either
one of $`Y_1,Y_2`$ can also be fixed. Hardness holds under either of
the following additional promises taken separately.

1. Both $`Y_i`$ are ordinary two-variable languages given by local
   conditions on endpoints and bounded factors.
2. Both $`Y_i`$ are downward closed under bit inclusion at equal length.

All constructed hard instances satisfy
$`L\cap\downarrow Y_1\cap\downarrow Y_2=\varnothing`$.
With just one language to avoid, existence of a cover of a positive
$`L`$ is simply disjointness.

**Proof.** Group the members of a cover into two positive languages
$`K_i`$, each disjoint from $`Y_i`$, using unions and allowing an empty
union. Thus recursive enumerability follows by enumerating positive
sentence pairs and testing the three regular containments

```math
L\subseteq K_1\cup K_2,\qquad
             K_i\subseteq Y_i^c\quad(i=1,2).
```

Use the [one-predicate hard instances](undecidable-separation.md#consequences)
of separation with ordinary local inputs $`X,Y`$ and no comparable
pair $`x\in X,y\in Y`$ with $`x\preceq y`$. We can
[fix either input](undecidable-separation.md#fixing-either-input).

First use two bits $`a,b`$. Write $`\bar x`$ for bitwise complement
and $`\mathbf1`$ for the all-ones track of the indicated length.
Set

```math
\begin{split}
 L&=\{(a,b):\forall z\, (a(z)\vee b(z))\},\\
 Y_1&=\{(\bar x,\mathbf1):x\in X\},\\
 Y_2&=\{(\mathbf1,y):y\in Y\}.
 \end{split}
```

A word of $`L`$ below both such words would give
$`x\preceq\bar a\preceq b\preceq y`$, which is impossible.
The local tests on $`Y_i`$ follow from those on $`X,Y`$.

If $`\varphi`$ separates $`X`$ from $`Y`$, use

```math
K_1=\neg\varphi(\bar a),\qquad K_2=\varphi(b).
```

The first test is positive after pushing the negation to atoms.
Each avoids its assigned language. If the first test fails on
$`(a,b)\in L`$, then $`\varphi(\bar a)`$ holds and $`\bar a\preceq b`$,
so the second test holds by monotonicity.

Conversely, for each $`x\in X`$ the word $`(\bar x,x)`$ lies in $`L`$
and is below $`(\bar x,\mathbf1)\in Y_1`$. It cannot belong to
$`K_1`$, hence belongs to $`K_2`$. So $`(\mathbf1,x)\in K_2`$ by
monotonicity. Restricting $`K_2`$ to $`a=\mathbf1`$, by substituting
truth for all $`a`$ tests, gives a positive separator of $`X`$ from
$`Y`$.

### Keeping the covered language positive with one bit

Use the [binary code](undecidable-separation.md#a-reduction-to-one-predicate)
$`c`$ with blocks $`1110\,a0\,b0`$ of length eight, and take
$`c(Y_1),c(Y_2)`$ as the two languages to avoid. These are still
ordinary local languages by the parsing argument in the
[ordinary hardness proof](undecidable-separation.md#consequences).
Let $`D`$ be the positive test for three consecutive ones starting
at the current position.

Use the following fixed positive language $`L'`$ in place of
$`c(L)`$. Require that every position be covered by some interval
of length eight starting at $`D`$ with a one at offset four or
six, counting from zero. This is a local test. At each position
take the disjunction of the eight possible displacements back
to the start, checking the indicated bits and existence of the
last position by fixed shifts. All these unary tests use just
two variables.

Let $`E`$ say that two $`D`$ starts occur at a distance from one
to seven, or that at a $`D`$ start a one occurs at offset three,
five or seven. This is also positive and false on all coded words.
We have

```math
c(L)\subseteq L'\subseteq c(L)\cup E.
```

Indeed in a word of $`L'`$ outside $`E`$ the indicated covering
intervals are disjoint or identical. They therefore partition
the word into exact blocks. The forced zero positions are zero
by exclusion of $`E`$, and the two data bits satisfy the defining
condition of $`L`$. This includes the empty partition.

Translate the two cover tests to codes by the binary code lemma
and add $`E`$ to one of them. This covers $`L'`$ whenever the
two-bit cover exists. Conversely pull a cover back along the
code, using $`c(L)\subseteq L'`$. Both translations preserve
positive two-variable syntax. A word of $`L'`$ below both coded
avoidance witnesses cannot be in $`E`$ by monotonicity, so it is
in $`c(L)`$, contradicting the two-bit exclusion by reflection of
comparisons.

One can ignore any extra predicates on all three languages and
recover a binary cover by setting these predicates to false. All
constructions keep any fixed avoidance side fixed. Finally, for
the downward-closed promise take the downward closures of the
languages to avoid. They are regular and do not alter disjointness
from an upward closed $`K_i`$. This proves the theorem. $`\square`$
