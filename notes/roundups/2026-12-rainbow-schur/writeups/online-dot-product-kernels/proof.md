# A paid online rank frontier for the dot-product kernel

We study the known kernel $K(x,z)=\langle x,z\rangle$ over a field
$F$. The feature matrices $X\in F^{n\times r}$, $Z\in F^{m\times r}$
are explicit, with $1\le r\le\min(m,n)$. A query is $v\in F^m$; the
answer is $Av=X(Z^Tv)$, not a compressed vector. Put

$$
N=n+m,\qquad d=r(N-r).
$$

The online circuit is nonuniform in $X,Z$. Each arithmetic gate has two
operands (including fixed scalar inputs) and one of $+,-,\cdot,/$.
It must be defined on every input in its claimed domain. Outputs select
registers or fixed constants. The offline stage may choose all circuitry
and constants with no restriction for the lower bounds; the upper
bounds below separately charge a constructive offline stage. There is
no data-dependent memory address, branching, unbounded-fanin arithmetic,
or batching of queries in the measured class. Each query gets charged for
explicit input acquisition and output writes, besides gates; if input
reads are optional the same worst-case order follows from matrices with
no zero columns. A scalar arithmetic operation counts one unit; bit
precision and compilation storage are separately specified.

- Over $\mathbb Q$ or $\mathbb R$ the worst-case online cost is
  $\Theta(N+d)$. There exist integer features of
  $O(d\log(N+2))$ bits per entry for which a circuit with at most
  $\lfloor d/8\rfloor$ gates cannot attain even arbitrarily accurate
  uniform approximation on the unit cube. A rational positive error
  cutoff and a witness are effectively constructible, not claimed
  efficiently constructible. One can instead use bounded rational
  features at the same bit size.
- Over $\mathbf F_q$ the worst-case online cost is
  
$$
\Theta\left(N+\frac{d}{1+\log_q N}\right)
$$

  with absolute constants, including when $q$ varies. A circuit and
  fixed coefficient wiring of this order can be compiled without forming
  $A$, with $O(rN)$ scalar acquisition and compilation operations
  and storage. For a fixed finite field this places the near-I/O range
  at $r=O(\log N)$, rather than constant feature rank as over
  $\mathbb Q$ or $\mathbb R$.

These are a scoped near-I/O threshold and accompanying barriers for one
literal kernel, not an algorithm or lower bound for every kernel model.
Classical dense-matrix counting, Lupanov block synthesis and linear
transposition are the baseline techniques; the proof combines them in
the paid rectangular feature model and gives a separate finite-bit
separation valid even for limits of nonlinear arithmetic computations
in the specified circuit class.

## 1. A full rank chart, and the paid upper bound over any field

On the chart where the first $r\times r$ submatrix is invertible,
any rank-$r$ matrix has a unique representation

$$
A=\begin{pmatrix}I\\C\end{pmatrix}P\begin{pmatrix}I&B\end{pmatrix},
 \qquad \det P\ne0.
$$

The free coordinates comprise the $d$ entries of $P,B,C$.
The entries in the first $r$ rows or first $r$ columns are
$\pi A=(P,PB,CP)$. They range over the whole open chart
$(P,U,V)$ with $\det P\ne0$, since $B=P^{-1}U,\ C=VP^{-1}$.
Every such matrix has allowed features
$X=\begin{pmatrix}I\\C\end{pmatrix}P$,
$Z=\begin{pmatrix}I&B\end{pmatrix}^T$.

Given arbitrary features, store them and wire the two direct
matrix-vector products of sizes $r\times m$ and $n\times r$.
Preprocessing acquires $rN$ field elements, uses $O(rN)$ operations
and stores $O(rN)$ field elements or circuit records. Each query takes
$O(rN+N)=O(d+N)$ since $N-r\ge N/2$. For integer features
of at most $b$ bits and integer query entries of at most $w$ bits,
the direct exact calculation can use intermediate bit length
$O(w+2b+\log(N+2))$: each output is a signed sum of at most $mr$
products of these three factors. Ordinary integer arithmetic therefore
gives a polynomial in this precision times $O(rN)$ bit-time bound;
we make no matching bit-time lower bound for arbitrary integer
programs. For rational features with numerator/denominator bit length at most
$b$, one can clear separate common denominators of $X,Z$ offline,
and the query denominator online. Multiplying all denominators gives
at most $rNb+mw$ denominator bits in this straightforward bound.
The lower bound is an arithmetic-gate lower bound even with uncharged
constants, not an assertion of optimal bit complexity.

## 2. Robust finite-bit barrier over characteristic zero

Fix $s=\lfloor d/8\rfloor$. Pad to $s$ gates if necessary by unused
arithmetic. A topology specifies the operation and two source choices at
each gate. In a source that is a fixed constant, give that occurrence
a fresh scalar parameter; allowing independent values only enlarges
the class. There are then at most $p=2s\le d/4$ scalar parameters for
any topology. A directly constant output contributes zero to the
differences below, so it just counts as one output option. The number of
topologies is at most

$$
T_0=4^s(m+s+1)^{2s+n}.
$$

For a computed function $f$, define the matrix of its probe differences

$$
D(f)_{ij}=f_i(e_j)-f_i(0).
$$

This definition makes no assumption that $f$ is linear. If $f(v)=Av$,
then $D(f)=A$. If $f$ approximates $Av$ on the unit cube in
entrywise error $\eta$, each entry of $D(f)-A$ has absolute value
at most $2\eta$. For a fixed topology each coordinate of $\pi D(f)$
is a rational function of the $p$ parameters with integer coefficients,
represented by an unsimplified numerator and denominator of degrees
at most $L=2^{s+1}$. Indeed an input coordinate at a probe is 0 or 1,
and each arithmetic operation at most doubles the largest prior
numerator or denominator degree. Taking the difference contributes
one final doubling. The unsimplified denominators are nonzero for
admissible parameter assignments by induction on the operations.
A topology with an identically vanishing divisor on some probe cannot
be admissible there and can be dropped.

**A polynomial relation with bounded degree.** Let
$D=4 d^2 L$. Take the $\binom{d+D}{d}$ monomials of degree at
most $D$ in the $d$ coordinates of $\pi D(f)$. Multiply their
representations by the common denominator $\prod_{j=1}^d Q_j^D$
where $Q_j$ is the $j$-th coordinate denominator. The resulting
polynomials in $p$ parameters have degree at most $dDL$.
They are linearly dependent over $\mathbb Q$: their number is at least
$(D/d)^d$, while the space they inhabit has dimension at most

$$
\binom{p+dDL}{p}\le (2dDL)^{d/4} < (D/d)^d .
$$

The strict inequality is $D^3>2d^5L$. For $p=0$ the stated space
has dimension 1 and the same conclusion holds. Clearing the coefficients
in a nonzero vector of dependence gives a nonzero integer polynomial
$H_T$ of degree at most $D$ in the probe coordinates, vanishing
on every admissible circuit with topology $T$.

Let $H$ be the product of the $H_T$'s over the finite topology
menu (use 1 for an empty menu). The preceding upper count is effective.
Each $H_T(P,PB,CP)$ is a nonzero polynomial, since the chart covers
all $(P,U,V)$ with $\det P\ne0$. Thus

$$
\det(P)\,H(P,PB,CP)
$$

is nonzero and has total degree at most $r+2DT_0$. A nonzero
polynomial of total degree at most $b_0$ cannot vanish on the product
of any scalar set of $b_0+1$ distinct values. This follows inductively
from the one-variable root bound. Using an integer grid with
$b_0+1$ points where $b_0=r+2DT_0$ gives $P,B,C$ with the
displayed expression nonzero. The feature entries after multiplication
have bit length $O(\log(b_0+2)+\log(r+2))=O(d\log(N+2))$.
Alternatively use a rational grid of the same number of points inside
$[0,1/r]$ for each parameter; both resulting feature matrices
then have entries of absolute value at most 1 and the same polynomial
bit bound. Here $n\le d,\ s\le d$, and
$\log T_0=O((s+n)\log(m+s+2))$; there is no invocation of
transcendental inputs or of an explicit fast construction of hard matrices.

For the witness $A$ found this way, $a=\pi A$ is outside the closed
zero set of $H$. Thus the probe coordinates of all size-$s$ circuits
stay a positive distance from it, including limits with varying
topology or unbounded scalar values. One effective certificate uses

$$
\mathcal L=\sum_{|\alpha|\ge1}
 |H_\alpha|\,|\alpha|\,(1+\|a\|_\infty)^{|\alpha|-1}.
$$

On the closed unit $\ell_\infty$ box around $a$ the sum bounds the
Lipschitz constant of the polynomial. If
$\eta<\min(1/2,\ |H(a)|/(4(1+\mathcal L)))$, then
$|H(\pi D(f))-H(a)|<|H(a)|$, a contradiction.
All ingredients can be found by enumerating topologies, polynomial
arithmetic, rational linear algebra and finite integer or rational
grid tests. This tolerance may be very small; no uniform fixed-error
lower bound is implied. In particular exact computation of this
rank-$r$ dot-kernel product needs more than $s$ arithmetic gates,
even after arbitrary preprocessing, completing the worst-case order
with Section 1. The counting-to-generic-lower-bound principle is
classical; the finite-grid certificate is included to make its data
requirements and nonlinear approximation scope explicit.

## 3. The finite-field transition with a charged compiler

First consider any fixed $a\times b$ coefficient matrix over
$\mathbf F_q$, with $a\ge b$. Choose

$$
k=\min\{b,\ \max\{1,\lfloor\log_q a\rfloor\}\}.
$$

When $a<q$, directly compute every row in $O(ab+a+b)$ operations.
Otherwise, partition the $b$ input coordinates into consecutive
blocks of size at most $k$. For each query compute every linear
combination within a block. A block of length $\ell$ needs
$O(q^\ell)$ operations: from combinations of the first $\ell-1$
inputs, append one chosen multiple of the last input; precomputing
the $q$ scalar multiples for each coordinate costs only
$O(\ell q)$, or build them one layer at a time with a summed
$O(q^\ell)$ bound. In the $\ell=1$ case it is simply $q$ single
products. Output rows choose one of these registers per block and add
the chosen registers. The choice for a row is fixed at compile time
by its coefficient block, **not** a dynamic lookup of query data.
Since $q^k\le a$, the work is $O(a\lceil b/k\rceil+a+b)$,
equivalently $O(a+b+ab/(1+\log_q a))$.
For $a<b$, compile the transpose on the larger output side
and then transpose its linear circuit. The latter step costs
$O(s_0+a+b)$ work and records for a size-$s_0$ linear circuit:
initialize an adjoint register at each vertex, add output adjoints
at their designated vertices, and for every weighted linear gate
pass its accumulated adjoint through the two weighted incoming
edges in reverse gate order. Input registers now are the transposed
outputs. The correctness identity follows by collecting coefficients,
or by the invariant for the linear functional on still unprocessed
registers. This yields

$$
O\left(a+b+\frac{ab}{1+\log_q\max(a,b)}\right)
$$

both ways. At compile time scanning each coefficient once produces the
block addresses; field elements use a fixed enumeration, with an address
of $O(\log(a+b+2))$ bits. Emitting the combination gates and reversing
a linear circuit takes a number of operations linear in their description.
This is the classical finite-alphabet block construction and
transposition, applied to two fixed factors rather than to the full
matrix of entries.

Apply this bound to $X$ and $Z^T$, using $r\le n,m$.
The function $x/(1+\log_q x)$ increases on $[2,\infty)$, and its value at $x=1$ is no larger than its value at the integer $N\ge2$. Using $n,m\le N$ gives

$$
\frac{n}{1+\log_q n}+\frac{m}{1+\log_q m}
     =O\left(\frac{N}{1+\log_q N}\right)
$$

uniformly in $q\ge2$. Consequently the required online bound and
$O(rN)$ compilation and storage bounds hold, with pointer bits charged
in a bit description. For fixed $q$, each field scalar has constant
size; for variable $q$, its representation takes $O(\log q)$ bits
and actual bit operation costs of field arithmetic are not claimed
constant. For example with a supplied finite-field polynomial basis one
can execute the compiler with a polynomial in
$\log(q+2)+\log(N+2)$ overhead per scalar/register operation.

**Matching nonuniform lower bound.** The rank chart in Section 1
has $q^d\prod_{i=1}^r(1-q^{-i})\ge q^d/4$ distinct matrices.
For the inequality, the $i=1$ factor is at least $1/2$, and the
product from $i=2$ is at least $1-\sum_{i=2}^\infty q^{-i}\ge1/2$.
Any size-$s$ circuit computes at most one matrix on all inputs,
regardless of whether its nonlinear gates happen to be useful. A
nonzero constant output is impossible for a linear map; choose a zero
output as a single distinguished option. Count two scalar choices
per gate and two source choices from $m+s+1$ possibilities each.
Padded size-$s$ circuits then number at most

$$
4^s q^{2s}(m+s+1)^{2s+n}.
$$

For $s\le d$, put $L_0=\log_q(N+2)$; since $d\le N^2$,
the base-$q$ logarithm of this count is $O(s(1+L_0)+nL_0)$
with absolute constants. If $d\le C N(1+L_0)$ for a sufficiently
large absolute constant $C$, input/output already gives the asserted
worst-case order. Otherwise choose $s=\lfloor c d/(1+L_0)\rfloor$ for
a sufficiently small absolute $c>0$; the count is strictly less
than $q^d/4$. Some exact rank-$r$ matrix is therefore unattainable,
even when its entire coefficient-specific circuit has been
preprocessed and can use arbitrary field constants. This also shows
that a uniformly sampled rank-chart matrix is hard with high
probability in the regime $d\gg N(1+L_0)$, not that the search for a
deterministic succinctly addressed explicit circuit-hard matrix is solved.

For $Q$ separate queries, the upper bounds have total
$O(rN+Q\cdot T_{\rm online})$ field/register operations, writing
each result and not batching them. The worst-case online order cannot
be removed by reuse of the same fixed circuit. This is not an
unrestricted RAM time or table-preprocessing lower bound.

## 4. Entry-oracle separation

The known dot-product formula with explicit feature inputs is not
equivalent to random access to an unspecified rank-$r$ matrix's
entries. Here one *entry query* returns a field element exactly and
adaptivity is allowed. Cost counts queries to the matrix, whether made
during a preprocessing phase or during the first vector query.
The deterministic exact worst-case over rank-$r$ matrices with
unknown anchor is $\Omega(nm)$ queries whenever $nm\ge2$.
Two independent adversaries show this for all $1\le r\le\min(n,m)$.

1. Even with the first $r\times r$ anchor location given, on
   $\operatorname{diag}(I_r,0)$ a single unqueried top-right or
   bottom-left entry can be changed to a nonzero value without changing
   rank. The same holds for every off-diagonal position inside $I_r$.
   With $v$ the all-ones vector each change affects a coordinate.
   Exactness requires at least $d-r$ probes on this path.
   If the field has more than two elements, diagonal positions also
   require probes: change 1 to any other nonzero value.
2. Supply an $(r-1)\times(r-1)$ identity block and set cross blocks
   zero. In the remaining $(n-r+1)\times(m-r+1)$ block put a single
   nonzero, of known value 1, at an arbitrary location. All matrices
   have exact rank $r$. For the all-ones vector the answer in the
   residual coordinates is the unit vector at the marked entry's row,
   independent of its column. To distinguish rows, the algorithm must
   eliminate every candidate in all but at most one row; this costs
   $(n-r)(m-r+1)$ zero-reply probes. If $n-r+1=1$ this bound is zero,
   but in that regime the first adversary suffices. This argument is
   an adversarial transcript consistent with at least one exact-rank
   completion throughout; the final algorithm need not identify a
   column.

Together $d-r+(n-r)(m-r+1)=nm+n-2r\ge nm-r\ge nm/2$
for $nm\ge2$. The larger lower bound is at least $nm/4$.
Reading all entries gives the matching query upper bound in this
unknown-anchor model (no optimal arithmetic after saving it is
asserted). For a rank-*at-most*-r promise, the all-zero matrix with
single-entry changes gives an exact $nm$-query worst-case directly.

In contrast, if an invertible anchor location $I,J$ is supplied,
reading the union of those $r$ rows and $r$ columns uses exactly
$d$ matrix probes and gives
$A=A_{:,J}(A_{I,J})^{-1} A_{I,:}$.
A fixed factorization is then obtained without materializing the
remaining matrix, with $O(r^3+(n+m)r^2)$ field operations by Gaussian
elimination and factor absorption. The first adversary is tight in
order for $nm\ge2$ (and exactly $d$ for fields of more than two
 elements) in this known-anchor-position model. If the values of the invertible
anchor are supplied in advance, the other $d-r^2$ probes are
both sufficient and necessary in the worst case by the same
top-right/bottom-left argument at the identity anchor. These lower
bounds address sensing needed for an oracle, not fast arithmetic
once feature coordinates are explicitly given.

## Prior-work scope

The generic dense arithmetic baseline and distinct fast structural
families are discussed by De Sa, Gu, Puttagunta, Ré and Rudra,
[*A two-pronged progress in structured dense matrix-vector
multiplication*](https://pmc.ncbi.nlm.nih.gov/articles/PMC6534155/),
Introduction and Theorem 1.1, SODA 2018. Pippenger
[*On another Boolean matrix*](https://web.vu.lt/mif/s.jukna/boolean/Pippenger.pdf),
TCS 11 (1980), 261–267, Introduction, discusses Lupanov's classical
rectifier-matrix counting and construction antecedents. Our finite-field
arithmetic proof uses the ordinary block and graph reversal ideas but is
given in full for the different model. Adaptive data structure results
are not counterexamples to the stated circuit model; compare the distinct
Boolean semiring, preprocessing and randomized access model in Larsen and
Williams, [*Faster online matrix-vector
multiplication*](https://arxiv.org/abs/1605.01695), §1, Theorem 1.1,
SODA 2017. No literature priority claim is asserted.
