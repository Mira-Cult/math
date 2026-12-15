# A genuinely nonconformal diagonal case with a decidable projection certificate

This is separate from the [linearly conjugate similarity family](dimension-from-canonical-growth.md). Take
$$
            A=\operatorname{diag}(\lambda_x,\lambda_y),\qquad
       0<\lambda_y<\lambda_x<1
$$
with rational positive entries, and the commensurable generators $F_i(u)=A^{w_i}u+t_i$ with rational translations and given positive integer weights. The canonical representation still allows exact overlaps. $\lambda_x$ is the **slowly contracting** coordinate. The two positive eigenvalues have different moduli, so this matrix is not a similarity up to linear conjugacy. We give a decision procedure for the specified subclass and a certified Hausdorff-dimension algorithm on accepted inputs, not all diagonal systems.

## 1. Exact certificate

Use the same weighted digit language $L$ over **vector** digits as in the main construction. Keep the digit pair synchronized even when computing a scalar projected relation: different vector letters can project to the same scalar. For words of the same weighted length define
$$
 E_x=\{(u,v)\in L\times L:\text{their slow-coordinate maps are equal}\},\qquad
 E_y=\{(u,v)\in L\times L:\text{their fast-coordinate maps are equal}\}.
$$
The full equality relation is $E_x\cap E_y$. Each of $E_x,E_y$ is recognized by the synchronized finite scalar carry automaton of [§3](dimension-from-canonical-growth.md#3-an-exact-equality-automaton-not-a-near-overlap-test) for its own reduced rational ratio; the difference digit uses the corresponding projected entries. The condition we require is
$$
                         E_x\subseteq E_y .
\tag{1}
$$
Thus identical slow maps at the **same weighted length** imply identical full maps. Distinct weights have different linear parts, in either coordinate. Use ordinary product/complement and reachability to decide emptiness of $E_x\setminus E_y$. If it is nonempty, an accepted word pair explicitly exhibits equal slow translation but different fast translation. This certificate never treats empirical projection injectivity or absence of tested collisions as infinite injectivity.

Compute the canonical growth root $\gamma_x$ for the projected maps using $E_x$. Equivalently, build the projected word language and minimize there; different projected words on the same original fiber are still compared as maps. The second eligibility condition is
$$
                    s=\frac{\log\gamma_x}{-\log\lambda_x}\ \le1 .
\tag{2}
$$
It is decidable on the boundary: $\gamma_x$ is the largest nonnegative real root of an integer matrix characteristic polynomial (or the maximum over such block roots), so compare it algebraically with the rational $\lambda_x^{-1}$, not by waiting for floating intervals to separate in an equality case.

## 2. Dimension

If both (1) and (2) hold, then the Hausdorff dimension of the **full planar attractor** equals $s$, and can be enclosed to any requested rational width by the effective method in the main note.

The slow projection of the original attractor is the attractor of the projected one-dimensional IFS, by applying projection to the defining union and uniqueness of the compact attractor. Thus the main dimension theorem on the line gives $\dim_H(\pi_x K)=\min(1,s)=s$; projection is Lipschitz, giving the lower bound. For the upper bound, (1) gives equality of the number of distinct full maps and the number of distinct projected maps at every weighted length. Full cylinders have diameter $O(\lambda_x^n)$ at weighted length $n$, since $\|A^n\|_2=\lambda_x^n$. The cover by stopped words in the finite band $n,\dots,n+w_{\max}-1$, and the projected Perron growth bound, therefore give dimension at most $s$ for the full set. This is not using pressure for an assumed exact affine dimension. When $s>1$ the projection clips at 1 and this equality proof does **not** proceed; an upper bound by $s$ need not equal the projection. Nor does the proof cover unaccepted inputs for which extra vertical choices survive a projected collision.

## 3. A nonredundant overlapping nonconformal example

Take $A=\mathrm{diag}(1/5,1/7)$, all $w_i=1$, and use digits
$$
          0=(0,0),\qquad 1=(1,1),\qquad B=(5,7),
$$
with alphabet order $0<1<B$. There are three distinct length-one maps and the word relation $10=0B$ in both coordinates. No generator equals any longer composition (their linear parts differ).

We show (1) and compute the exact $\gamma_x$. For any integer $b\ge3$, interpret the same symbols as $0,1,b$ and use base $1/b$. Write each digit as $b\mu+\nu$, where $\mu$ indicates $B$ and $\nu$ indicates $1$. On an exact collision, the usual carry $c_i$ is a multiple of $b$ from the forward recurrence. The backward geometric bound is $|c_i|\le b/(1-1/b)$, so $z_i=c_i/b\in\{-1,0,1\}$. For two digit choices write $\Delta\mu,\Delta\nu$ for their first-minus-second differences. The update is
$$
              z_{i+1}=b(z_i+\Delta\mu)+\Delta\nu .
$$
For $b\ge3$, staying in $\{-1,0,1\}$ forces $z_i+\Delta\mu=0$, and the next state is then $\Delta\nu$. Conversely any path obeying this test, starting and ending at zero, follows the exact carry recurrence and gives equality. Thus the synchronized equality relation is independent of integer $b\ge3$. In particular it is identical for $b=5$ and $b=7$.

A lexicographically smaller twin must first differ with input $1$ and twin $0$: at state zero an accepted update requires equal $\mu$'s, so $B$ cannot be the first difference. The resulting state is $1$. While it is $1$, the twin must have $B$ and the input must have $0$ or $1$; on $1$ it stays $1$, and on $0$ it returns to zero. An accepting path must return to zero, so the input contains the contiguous factor $10$. Conversely any such factor has the lex-smaller replacement $0B$ preserving the map. Therefore the canonical language is **exactly** the words avoiding $10$. Track whether the last symbol was $1$; the two-state adjacency matrix is
$$
 \begin{pmatrix}2&1\\1&1\end{pmatrix},
 \qquad
 \gamma_x=\frac{3+\sqrt5}{2}<5 .
$$
The actual dimension is
$$
        \dim_H K=\frac{\log((3+\sqrt5)/2)}{\log5}.
$$
This example has genuine exact word overlaps, and its two affine contraction moduli are distinct. It is an illustration of the projection certificate, not a claim that it characterizes computability for all nonconformal rational systems. For a rejection control, replace $B=(5,7)$ by $(5,6)$ while keeping the ratios. The word pair $10,0B$ agrees in the slow coordinate and disagrees in the fast one, so (1) is false; the algorithm reports the witness rather than computing the dimension by this argument.
