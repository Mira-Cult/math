# Joint filling in weighted strong powers

The
[seven-cycle construction](../paper/paper.pdf)
fills some slots using a list that reaches across several positions.
The difficulty is to align that list when comparing two messages.
The slot locations and even their number can depend on the message.
One can reserve positions for every possible request, use only the
reservations actually needed, and release the others. Here we allow
the positions that supply such slots to make requests of their own.
The requests can even form cycles among classes of positions.

We give a variational lower bound for any finite confusability graph.
For fixed finite data we compute exactly the best exponent of the
stationary counting argument. Its dual is a convex optimization in
logarithmic variables. A [specialization](#the-seven-cycle-certificate)
recovers the test for the seven-cycle. We also optimize the joint
law of the schedule choices and give a sharp bound on the number of
policies needed. A finite-depth argument shows when deterministic
choices alone recover the same supremum over systems of classes.

## Model

Let $`G`$ be a nonempty finite simple graph. Two letters are
confusable when equal or adjacent. A partial word may also contain
$`*`$ in any coordinates. Separation requires a pair of fixed,
nonconfusable letters at a common coordinate. A partial code is a
set of pairwise separated partial words. A code is ordinary if no
word has a free coordinate.

Give each vertex a weight $`\omega_v>0`$. Let $`\alpha_n`$ be the
maximum total product weight of an ordinary code in $`G^{\boxtimes n}`$,
with $`\alpha_0=1`$, and put
$`\Theta_\omega(G)=\sup_{n\ge1}\alpha_n^{1/n}`$.
For $`t>0`$ use partial word weights
```math
        w_t(z)=\prod_{j:z_j\ne *}(\omega_{z_j}/t).
```
The weight of a code is the sum of its word weights. A partial
code of weight greater than one proves $`\Theta_\omega(G)>t`$.
Indeed the [filling lemma](../paper/paper.pdf)
applies verbatim, since the $`\alpha_n`$ remain supermultiplicative
and each ordinary filling contributes its product weight.

## Positions and slots

A **class** $`i`$ has positions of length $`n_i>0`$. The class at
each position is fixed throughout a code. In each class specify a
finite family of **layouts**. A layout consists of disjoint slots,
each an ordered tuple of coordinates, and a nonempty partial code
on the remaining coordinates. Call this the residual code.
A slot has positive width and a **role**. Each kind of slot has a
function mapping partial words of that width to roles. The inserted
word must induce the specified role. Every role in use admits a word.
All the data below are finite, with at least one class.

* The **left** slots form a sequence. A kind $`j`$ specifies the
  class, the sequence of previous left width indices and roles,
  and the next width index. Widths may have distinct indices even
  for the same length. The depth is one plus the length of that prior sequence.
  A left type is a pair $`(j,e)`$ of kind and role. A left tag
  additionally includes the ordered coordinates of the slot.
* Each **right** slot bears a key, which determines its width and
  role function in its class. A layout uses any given key at most
  once. The key can, for instance, record the ordinal number of the
  mark on the right and its width.

Require that any two distinct layouts in one class either separate
for every allowed filling and residual choice, or admit one of
the following witnesses.

1. A common right key has aligned slots with different roles.
2. After the common prefix of the two sequences of left tags,
   both sequences still have a tag. The next two slots have
   the same kind, are aligned and have different roles.

Slots are aligned if they have identical ordered coordinates.
The witnesses compare the roles of individual words. Separation of
different words of a role will come from a code on several slots.

A **list** specifies an ordered sequence of one or more slots
by kind, and a partial code on their concatenation. Its pattern
weights are the sums of $`w_t`$ over words inducing each role
pattern. Omit zero terms. There are two uses of lists.

* For each class $`i`$ a policy $`\pi`$ chooses one list for
  every possible right key, including unused keys. Such a list
  has a distinguished entry for that key. Each other entry, a
  **companion**, specifies a left kind of depth one, possibly
  in another class. We will reserve positions for all companions.
  At each position sample a policy independently from a prescribed
  law $`\theta_{i\pi}`$ on a nonempty menu $`\Pi_i`$. Use one
  schedule of policies for an entire code.
* A local list $`b`$ specifies left kinds all at the same depth.
  It can cross classes and mix widths and prior types. Write
  $`H_b(a)`$ for its pattern weights and $`j_{bq}`$ for the kind
  of its $`q`$-th entry. Local lists can fill first slots left
  unused by requests and all subsequent left slots. The family
  of local lists may be empty.

A **term** $`p`$ is a tuple specifying a layout, a full policy for its class
and one role pattern at each used right list, giving the required
distinguished role. Use each such tuple only once. Let $`w_p`$ be the residual code weight times
the product of the pattern weights for these used lists. Let
$`P_p`$ be the path of left types in this layout. Write $`d_{pje}`$
for the number of companion entries of type $`(j,e)`$, necessarily
zero beyond depth one. Terms may be omitted, and positive lower
bounds on weights may be used throughout. We first take all
policy probabilities positive and put $`W_p=w_p\theta_{i\pi}`$.
Zero probabilities amount to deleting policies.

## The stationary transfer theorem

Use variables $`u_{je}>0`$ with the local list constraints
```math
           \sum_a H_b(a)\prod_q u_{j_{bq},a_q}\le1
                      \qquad(\text{each }b).                     \tag{1}
```
Write $`u^{d_p}=\prod_{j,e}u_{je}^{d_{pje}}`$.
For each class $`i`$ and each prefix $`P`$ in its tree of left
type sequences, compute $`V`$ recursively from the leaves.
```math
 V_{i,P}(u)=
 \sum_{\substack{p\text{ in }i\\P_p=P}} W_p u^{d_p}
 +\sum_{j\text{ next at }(i,P)}
                  \max_e\frac{V_{i,P\|(j,e)}(u)}{u_{je}}.        \tag{2}
```
Here $`P\|(j,e)`$ denotes appending the indicated type. Each next
kind in (2) corresponds to one possible next width, and the first
sum accounts for terminating the left sequence. Only roles giving
a valid extension occur in the maximum. The absence of all such
terms gives value zero.

**Theorem.** Assume the balance conditions below admit normalized
counts. This holds, for example, in the presence of a term with
no left slots or requests. Put
```math
       \mathcal R_\theta=
          \inf_{u\text{ satisfying (1)}}\max_i
                    V_{i,\varnothing}(u)^{1/n_i}.                \tag{3}
```
If $`\mathcal R_\theta>1`$, then
$`\Theta_\omega(G)\ge t\mathcal R_\theta>t`$.
The logarithm of $`\mathcal R_\theta`$ is exactly the largest
stationary count exponent in (5) below. The logarithmic form of
(3) is a convex minimization in $`\log u`$, by the sum and maximum
rules for log-convex functions. A feasible vector giving at most
one precludes a strict improvement by this counting argument
with the specified data.

### Stationary counts

Counts are frequencies per physical coordinate before adding spare
positions. Let $`y_p\ge0`$ count the uses of each term and
$`q_{ba}\ge0`$ the uses of each local list with pattern $`a`$.
Use the same counts in each group of positions, hence the term
stationary. For each type set
$`x_{je}=\sum_{p:(j,e)\in P_p}y_p`$. Let $`B_{baje}`$ be the
number of entries of type $`(j,e)`$ in local list $`b`$ with
pattern $`a`$. Require
```math
 \sum_p n_{i(p)}y_p=1,\qquad
 x_{je}=\sum_p y_p d_{pje}+\sum_{b,a}q_{ba} B_{baje}.            \tag{4}
```
Here $`i(p)`$ is the class of term $`p`$.
Thus every left slot receives its word either from another
group's request or from a local list, with the correct role.

For a nonnegative vector $`z`$ set
$`L(z)=|z|\log|z|-\sum_j z_j\log z_j`$, with $`|z|=\sum_j z_j`$
and $`0\log0=0`$. We use natural logarithms. This homogeneous
entropy is concave. Write $`y_i`$ for the vector of term counts
in class $`i`$, $`x_j=(x_{je})_e`$ and $`q_b=(q_{ba})_a`$.
The count exponent is
```math
 \Phi_\theta=
   \sum_i L(y_i)-\sum_j L(x_j)+\sum_p y_p\log W_p
   +\sum_b\left(L(q_b)+\sum_a q_{ba}\log H_b(a)\right).          \tag{5}
```
The subtraction reflects that list words already prescribe roles.
In fact, at each prefix in class $`i`$, split the counts by the
next width or termination. At a positive width split by role,
then proceed down the tree. At termination split by individual
term. The entropy chain rule gives $`L(y_i)`$ as the sum of
the entropies of all these splits. Subtracting the role splits
leaves precisely the width and terminal term entropies. Since each
is applied to a linear image of the counts, (5) is concave.

### Duality

The counts in (4) form a compact polytope. The normalization bounds
all term counts and the balance equations bound all local list
counts, since each list has positive length. Write $`P_*`$ for
the maximum of (5). Remove the balance equations and let $`b_{je}`$
denote right side minus left side in each removed equation. Then
```math
             P_*=\inf_\lambda\sup(\Phi_\theta+\lambda\cdot b),
```
where the supremum retains nonnegativity and normalization.
Indeed the hypograph of achievable pairs $`(b,z)`$ with
$`z\le\Phi_\theta`$ is convex by concavity. It is closed because
bounded discrepancies $`b`$ still bound the list counts. For
each $`\epsilon>0`$ strictly separate $`(0,P_*+\epsilon)`$
from this hypograph. The coefficient on the last coordinate
must be strictly positive since $`(0,P_*)`$ belongs to the
hypograph. Normalizing that coefficient to one bounds a penalized
supremum by $`P_*+\epsilon`$. The opposite inequality follows by
considering balanced counts.

Set $`u_{je}=\exp\lambda_{je}`$ and apply the identity
```math
 \max_{z\ge0,\ |z|=A}\left(L(z)+\sum_j z_j\log w_j\right)
                = A\log\sum_j w_j \qquad(w_j>0).
```
It follows by concavity of the logarithm and choosing proportions
$`w_j/\sum w_j`$. A local list has free total count, giving
supremum zero under (1) and infinity if its constraint fails.
Each term acquires a factor $`u^{d_p}`$, and passing through
type $`(j,e)`$ costs a divisor $`u_{je}`$. At termination
optimize the individual term proportions. At each positive
width take the best role since its entropy is absent. Then
optimize the proportions of widths and termination by the
identity. Induction up the tree gives exactly (2), with a
zero value corresponding to no positive use. Finally all
normalized mass may be placed in a class maximizing the rate
per coordinate. This proves $`P_*=\log\mathcal R_\theta`$.

All constraints on counts have rational coefficients. Approximation
by rational convex combinations of vertices and continuity of
(5) therefore give rational feasible counts with exponents
arbitrarily close to $`P_*`$.

### Realizing the count exponent

Fix rational counts. For each class write $`X_{ik}`$ for the total
frequency of terms with first width $`k`$, using $`k=0`$ for
layouts with no left slots. For every positive first type write
$`t_0=(j,e)`$ and $`d_{p,t_0}=d_{pje}`$. Build a tree of groups,
distinct from the left prefix trees, with root at depth zero,
$`B`$ children per internal group, and leaves at depth
$`d`$. Put $`N_r=B^{d-r}N`$ for the ordinary length of a group at
depth $`r`$. Take $`N`$ through multiples clearing all count
denominators. In each group use $`N_r X_{ik}`$ ordinary positions
of class $`i`$ and first width $`k`$, including zero.
Each child requests $`N_{r+1}\sum_p y_p d_{p,t_0}`$ first slots of
positive type $`t_0`$ in its parent. By balance all children
together use exactly the prescribed nonlocal first slots.

Let $`D_0`$ be an integer bounding the number of companion entries needed at one
position if a list for **every** right key of its class is used.
Let $`K`$ be the number of possible pairs of class and positive first width and
$`\nu=\sum_{ik}X_{ik}`$. At depth $`r<d`$ add $`D_0 U_{r+1}`$
spare positions for each positive pair, where the total number
of positions in one group is given by
```math
 U_d=\nu N,\qquad U_r=\nu N_r+KD_0 U_{r+1}.
```
At every nonroot group fix the class of each position and use
every ordering of first widths within each class, including the
spare counts. Which positions are spares will be determined later.
At the root use a fixed order and supply only bare first slots
of the required widths, at any fixed locations and with all remaining
coordinates free. At a leaf we must replace the requests
from children. Before assigning local lists, take the corresponding
counts of slots from each class and first width in a fixed order.
Give them the prescribed types and fixed admissible words.

Independently at each nonroot position sample a full policy
from the prescribed distribution. Fix one such
schedule for an entire code. Process a group's children in a
fixed order. Before entering a child reserve, in order from the
available positions of each required class and width, disjoint
positions for the companion entries of **all** its scheduled
right lists. Order these requests first by child position, then by
a fixed order of the keys, then by list entry. This includes all positions that could turn out to
be spares. The buffer suffices because a completed child consumes
exactly its prescribed counts and releases unused reservations.
A realized right slot and its reserved first slots are filled by
a single word of its list code. Store the companion parts at
their reserved position indices until the parent layouts determine
the actual coordinates.

To complete a group first complete its children by the same rule.
At each nonroot group, among the positions of each class and
positive width remaining, designate the prescribed number at
the end of the available order as spares. Leave them entirely
free. At the other remaining positive positions assign the
prescribed numbers of local lists deterministically from the
classes and widths. Use all assignments of the prescribed role
patterns to copies of each list and all corresponding words.
The first roles are now fixed. For each subsequent depth,
within every left type prefix use all orderings of the prescribed
next widths or termination. At that depth assign the local lists
deterministically from the kinds and in a fixed order. Use all
assignments of the prescribed role patterns to their copies and
all corresponding words. The balance equations ensure exactly
the counts required for the next depth.

Within each class and completed left path use all orders of its
terms $`p`$ with the prescribed counts. Keep only assignments
in which the entire policy at each position agrees with its
schedule. Use all corresponding right list words and residual words.
This realizes the required requests in the parent and determines
the release. The root simply leaves its unused coordinates free.

For a fixed schedule partition the choices by the locations and
width labels of all spares. We claim that within a part distinct
choices are separated. Suppose two are confusable. The root
first slots align by construction. Whenever a child is entered
with identical available positions and aligned first slots in
its parent, its reservations agree. A right witness must use
the same list with all entries aligned. Indeed its realized
companion slots cannot be spares. Different list words separate,
and identical words give identical distinguished roles. Thus
there is no right witness. The child's own first slots must agree
in presence, width index and location by the layout tests, with
spare labels already fixed.

Complete that child's children inductively. Their choices and
releases agree. Therefore the local first list assignments agree,
as do the deterministic choices at leaves. All first words and
roles agree by list separation. The same reasoning applies successively to each
later depth. Once the earlier tags agree, the next slots must
agree in presence, width index and location since a discrepancy
would rule out every left witness. Thus the lists align and their
words and roles agree. No witness remains. The layouts agree, all
realized right words agree by alignment and list separation, and
the residual choices agree. The same slots are consumed in the
parent and the same reservations released. This proves the
induction and also proves injectivity within each part.

### Counting and limits

Average the weight of all choices, counting multiplicities
across parts for now. For a fixed first width sequence one
can reveal schedules in the order visiting each group's children
before the group itself. The reservations offered to a group's children can
be computed without its own reservations in its parent.
The children can be processed without knowing the group's own
reservation locations. Once their schedules and choices have
been exposed, first roles and spare positions in the group are
known up to its local lists. The alternatives within each type
can be enumerated in order of occurrence. Their weights depend
only on the counts. Indeed first words supplied by a child are
already counted in its list weights. Each chosen term prescribes a full
policy for one position. These independent events have joint
probability equal to the product of the corresponding policy
probabilities. Spare positions impose no restrictions. After revealing the
group schedule, its reservations in the parent can be assigned,
and parent counts are again independent of the actual indices
used. This gives the claimed probability factors by successive
conditioning.

For each nonroot group the multinomial factors count respectively
the orders of first widths within classes, successive left widths or termination
within each prefix, terms within completed paths, and role patterns
among copies of each list. These are exactly the entropy terms of
$`\Phi_\theta`$ by Stirling's estimate. Adding spares increases the
number of available first width sequences, so we may use the
multinomial factors without spares as lower bounds. The remaining
factors in $`\Phi_\theta`$ count the weights of all realized words once,
including all companion entries. Only at the leaves are additional
first words needed, at a cost bounded by $`\exp(-C N_0)`$ in
total for a fixed constant $`C`$, since all their weights are
positive. Thus for fixed $`B,d`$, as $`N`$ grows the expected
weight is at least
```math
              \exp\big(d N_0\Phi_\theta-CN_0-o(N_0)\big).
```

At fixed $`d`$ the ratios $`U_r/N_r`$ remain bounded as $`B`$
grows. The spare count per $`N_0`$ is therefore
$`\sum_{r<d} KD_0 U_{r+1}/N_r=O_d(1/B)`$. The logarithm of the
number of parts is $`O_d(N_0\log B/B)`$, by choosing that many
locations among $`O_d(N_0)`$ and one of finitely many labels per
spare. Some schedule attains at least the average, and some part
retains at least the reciprocal of that many parts of its weight.
Its length is $`(d+1+O_d(1/B))N_0`$, since all class lengths
are bounded. Take first $`N`$, then $`B`$, then $`d`$ arbitrarily
large. The resulting partial codes have limiting lower log weight
per coordinate at least $`\Phi_\theta`$.

For $`t'\ge t`$ a partial word of length $`m`$ retains at least
$`(t/t')^m`$ times its weight. Thus for any
$`t<t'<t\exp(P_*)`$, rational counts with $`\Phi_\theta>\log(t'/t)`$
give a finite partial code of weight greater than one at $`t'`$.
The weighted filling lemma proves the theorem.

## The seven-cycle certificate

Here is how the optimization captures the strict improvement
on $`C_7`$. We use unit weights and the test value from the
[numerical construction](../paper/paper.pdf). Equations
(7)–(13) and their symbols below refer to that manuscript.

Use classes $`A,B`$ of length 300, respectively the anchors and
targets there. Take each expanded product in (7) as one layout,
with its unmarked factors giving the residual code. The
[mark comparisons](../paper/paper.pdf)
give the layout witnesses. We use the role $`Q`$ for a word
separated from $`N^{(k)}`$ and $`P`$ otherwise. This restriction
of the possible $`P`$ fillings is allowed. The anchor class has
no right slots. Each target right key specifies the mark's
ordinal number and width. Use independent choices with
probabilities $`p_{bj}`$ at each key, with all companions
in $`A`$. At first left slots use local lists only in $`B`$.

In both classes a second left kind $`j`$ has a single local list,
with four entries of that kind. If $`U_e`$ is the terminal weight
at its role $`e`$ in (2), its contribution satisfies
```math
 \max_{e}\frac{U_e}{u_{je}}
       \ \ge\ \left(\sum_a H_{(h,h,h,h)}(a)
                               \prod_{\ell=1}^4 U_{a_\ell}\right)^{1/4}
```
by (1), with $`h`$ the width index. Use $`U_e=0`$ for a missing
role. Thus the fourth roots in both the anchor computation and
(11) arise from the same constraint.

Write $`a_s,b_s`$ for an arbitrary feasible pair of first-slot
vectors $`u_{je}`$ in $`A,B`$. Write $`L_A,L_B`$ for their class
values at the empty prefix in (2), before taking the 300th root.
By the fourth-root estimate the anchor values after first type
$`s`$ are bounded below by $`c_s`$, and the term with no left
slot has weight $`u=c_0`$. Put
$`g_k=\max_{s=(k,e)}c_s/a_s`$. Thus
```math
 L_A\ge u+\sum_k g_k,\qquad a_s\ge c_s/g_k\quad(s=(k,e)).
```
In $`B`$, summing the policy probabilities in (2) gives
a factor for each used right key as in (10), with $`a_{s_i}`$
in place of $`c_{s_i}/\gamma_{k_i}`$. This uses independence
and the fact that unused keys are unrestricted. The resulting
values are nondecreasing in the anchor variables. Evaluate them
at $`a_s=c_s/g_k`$, using the
lower weights of (10)–(11). To do this for all $`g>0`$, freeze
each numerical rounding at the certificate input $`\gamma`$
as a multiplicative discount. For example each positive rounded
summand in (10) is divided by its exact value there to give a
factor at most one. For a root use $`r/w^{1/4}`$ as the discount.
Dropped terms remain zero. The resulting functions, denoted
$`E_s(g),F_b(g)`$, are lower bounds at every $`g`$, and their
values at $`\gamma`$ equal the computed weights.

Let $`h_k=\max_{s=(k,e)} E_s(g)/b_s`$. Since the local list
constraint on $`b`$ holds, we have
```math
 L_B\ge E_0(g)+\sum_k h_k,\qquad
 \prod_{j=1}^{|b|}h_{k_j}\ge F_b(g).
```
In this display a subscript $`b`$ on $`F`$ denotes a list,
whereas $`b_s`$ is a dual variable. The logarithms of
$`E_0(g)`$ and $`F_b(g)`$ are convex functions of $`\log g`$.
Indeed the operations are sums, products and positive powers
on log-convex functions. By their product and sum rules, their
gradients at $`\log\gamma`$ are the negatives of the exact means
used in (13). The fourth-root term divides the contribution to
a logarithmic derivative by four, as required.

Put
```math
 \Delta=z_0\log\frac{|E_0|}{z_0}
        +\sum_b\beta_b\log\frac{|F_b|}{\prod_j z_{k_j}}>0.
```
The strict inequality follows from (12). The weighted arithmetic
and geometric mean inequality with weights $`z_0,z_k`$, followed
by the supporting-plane inequalities at $`\log\gamma`$, gives
```math
 \log L_B\ge z_0\log\frac{E_0(g)}{z_0}
          +\sum_b\beta_b\log\frac{F_b(g)}{\prod_j z_{k_j}}
 \ge \Delta+\sum_k A_k\log\frac{\gamma_k}{g_k}.
```
Applying the same mean inequality at the anchors with weights
$`u,A_k/K`$ gives $`K\log L_A\ge\sum_k A_k\log(Kg_k/A_k)`$.
Consequently
```math
 300(1+K)\log\mathcal R_\theta
 \ge \Delta+\sum_k A_k\log\frac{K\gamma_k}{A_k}>0.
```
This is uniform over the dual variables, so no attainment
assumption is needed. The stationary transfer theorem proves the
strict lower bound.

## Optimizing the policy law

Correlations among a position's right keys can improve the count.
In fact there is also a formula requiring no choice of policy
probabilities. For each kind $`j`$ take a positive probability
vector $`(a_{je})_e`$ on its roles. Then
```math
 \sup_\theta \mathcal R_\theta =
 \sup_a\ \inf_{u\text{ satisfying (1)}}\ \max_{i,\pi}
 \left(
    \sum_{p\text{ of }i,\pi}w_p u^{d_p}
             \prod_{(j,e)\in P_p}\frac{a_{je}}{u_{je}}
 \right)^{1/n_i}.                                               \tag{6}
```
In addition, an optimal choice uses at most $`D+1`$ active pairs
of class and policy and local lists **combined**, where $`D`$
is the number of left types. Activity means positive count in a
maximizing stationary calculation.

Indeed let $`z_{i\pi}`$ count all terms with policy $`\pi`$ in
class $`i`$, and $`Y_{i\pi}`$ be the vector of those term counts.
For fixed counts, optimizing the policy contribution gives
```math
  \sup_{\theta_i}\sum_\pi z_{i\pi}\log\theta_{i\pi}
                       =-L((z_{i\pi})_\pi).
```
The observed proportions attain the maximum when zero probabilities
are allowed. By the entropy chain rule, adding this last quantity
to $`L(y_i)`$ gives $`\sum_\pi L(Y_{i\pi})`$. All that remains
of the entropy subtraction in (5) is $`-\sum_j L(x_j)`$, which
equals $`\sup_a\sum_{je}x_{je}\log a_{je}`$ by the same identity.
The suprema may be taken in either order.

At fixed $`a`$ the remaining count objective is concave. Dualize
the balances as before. This time one sums the term weights at
each fixed class and policy with factors $`a_{je}/u_{je}`$ along
the path. Taking the best class and policy per coordinate gives
(6). After optimizing the policy probabilities, the count objective
is continuous up to the boundary. In particular, any strict
improvement can also be obtained using rational counts and rational
policy laws.

To bound the support, take maximizing counts and fix the conditional
proportions within each active $`Y_{i\pi}`$ and each active $`q_b`$.
Keep inactive counts zero. The remaining variables are the total
masses of these vectors, subject to nonnegativity, normalization
and the $`D`$ balance equations. The objective after eliminating
policy probabilities is now linear except for the subtracted role
entropies, which are convex after negation. On this compact polytope
a maximum is therefore attained at a vertex. The columns of the
equality system corresponding to strictly positive variables there
are linearly independent, proving the bound. Policies of a class
with zero total count can be chosen arbitrarily.

### The price of independent choices

Suppose every combination of right lists is allowed, with all terms
included, and weights depending only on the lists used. For the same
finite data let $`R`$ be the optimized stationary rate with arbitrary
policy laws and $`R_{\rm prod}`$ the optimum restricted to product
laws on the keys of each class. Let $`q_i`$ be the maximum number
of right slots in a single layout of class $`i`$. With $`D`$ positive
left types as above,
```math
 1\le \frac{R}{R_{\rm prod}}\le
    (D+1)^{\max_i (q_i-1)_+/n_i}.
```
This compares two stationary count formulas. The final codes
still use a single fixed schedule.

**Proof.** Choose maximizing balanced counts and policy laws with
the support bound. The law $`\theta_i`$ is the distribution of the
full policy label among the individual terms of class $`i`$ whenever
that class has positive count. Let $`Y_i`$ be its total count.
Replace $`\theta_i`$ by the product of its key marginals.

For a realized term erase choices at unused keys, and let $`E`$
be the event that a policy agrees on its used keys. Keeping the
count of this erased term fixed, optimize the proportions among
its full labels. The homogeneous entropy identity shows that the
schedule contribution per occurrence is $`\log\theta_i(E)`$.
Indeed all corresponding labels have identical paths, weights
and requests, so this optimization affects no balance equation.
It applies before and after the replacement. If the term uses
$`a>0`$ keys, each required marginal is at least $`\theta_i(E)`$.
Consequently the loss in exponent per such term is at most
$`(a-1)(-\log\theta_i(E))`$, and the loss for no keys is zero.
For any original policy label $`\sigma`$ of the term,
$`\theta_i(E)\ge\theta_i(\sigma)`$. Summing the bound over the
original counts thus gives total loss at most
```math
 \sum_i Y_i(q_i-1)_+ H(\theta_i)
 \le \max_i \frac{(q_i-1)_+}{n_i}\log(D+1),
 \qquad \sum_i n_iY_i=1.
```
Here $`H`$ denotes the ordinary entropy of a probability law.
The first bound also applies with the actual entropy of any
optimizing policy laws. This proves the inequality.

### Equality for every number of types and keys

Fix $`D\ge1`$, $`q\ge2`$, and any unweighted graph with two
nonadjacent vertices, in particular any odd cycle of length at
least five. Work at $`t=1`$. Put $`m=D+1`$,
$`\ell=\lceil\log_2 m\rceil`$, $`M=m^{q-1}`$, and
$`n=D+(2q-1)\ell`$. Take $`m`$ separated words
$`c_0,\ldots,c_D`$ of length $`\ell`$ over the nonadjacent pair.
Use a class of length $`n`$ with layouts numbered $`h=0,\ldots,D`$.

* Its first $`D`$ coordinates contain one initial left slot of
  width $`h`$ if $`h>0`$, with any remaining coordinates fixed to
  a chosen letter. There is one left role per width.
* Its next $`q\ell`$ coordinates consist of $`q`$ aligned right
  keys of width $`\ell`$. Every one has role $`h`$ in layout
  $`h`$, where $`c_h`$ has role $`h`$. Thus different layouts
  always have a right witness.
* Its last $`(q-1)\ell`$ coordinates carry every concatenation
  of $`q-1`$ words from the specified code, of total weight $`M`$.

Each key offers $`m`$ singleton lists, indexed by $`a=0,\ldots,D`$,
writing $`c_a`$. At the first key only, when $`a<D`$, its list
also writes the chosen fixed letter throughout one companion
slot of width $`a+1`$. There are no local lists. For convenience
add a separate class of length
$`n`$ with a single fixed word.

Write $`p_h`$ for the probability that all $`q`$ keys choose
$`h`$, and use $`u_0=u_{D+1}=1`$. The rate to the power $`n`$
is
```math
 \inf_{u_1,\ldots,u_D>0}\max\left\{1,
     M\sum_{h=0}^D p_h\frac{u_{h+1}}{u_h}\right\}
 =\max\left\{1,Mm\left(\prod_{h=0}^D p_h\right)^{1/m}\right\}.
```
For positive $`p_h`$, equality follows by making the summands
equal in the arithmetic–geometric mean inequality. If any
$`p_h=0`$, replace each $`p_h`$ by $`p_h+\epsilon`$ for an upper
bound and pass to zero. Equivalently the balance equations force
the same count for every one of the $`m`$ layouts.

The geometric mean of the $`p_h`$ is at most $`1/m`$ under any
law, attained uniquely by the uniform law on constant policies.
For product laws it is at most $`1/m^q`$ by applying the same
inequality to each marginal, attained by independent uniform
choices. Consequently $`R^n=M`$ and $`R_{\rm prod}^n=1`$, giving
equality in the bound and also forcing $`D+1`$ policies for any
optimum.

## One norm per kind

The optimization over arbitrary finite copies of the data has a
description with no class copies or schedule probabilities. This
also gives a way to bound every finite composition at once.

Fix finitely many classes with their physical layouts, policy
menus and local lists. Use a fixed family of permitted terms
and weights for each policy, independent of where it will direct
its requests. In a composition take any finite number
of copies of each class, with at least one class present.
Left kinds belong to individual
copies. Each companion entry of each right list may be directed
to any copy of its specified class, independently of the other
entries. This destination is fixed as part of the policy, before
any list words are chosen. Local lists may likewise use arbitrary
copies at their individual entries. A class may sample any joint
law of these policies. Call a composition acyclic if the copies
can be ordered with all companion destinations earlier than their
requester. Local lists impose no such order. Use all allowed local
list copies, which can only increase the rate by (3).

Include a singleton local list for every left type, using one
fixed admissible word. Also allow a source for each original class.
This is another class with the same left kinds and role maps,
no right slots, a single deterministic policy and positive terms
realizing every left path, including termination at the empty path. Its slots may be used interchangeably
with those of copies of the original class. If the graph has two
nonconfusable letters one can use distinct binary code prefixes
for all the paths, followed by sufficient space for each path's
slots. These sources are included among the operations optimized
below. Include at least one source in each composition to ensure
balanced counts are available. Use the full prefix trees for computing
(2), assigning zero to missing terms. Require that each role of
each kind occurs on some path in the corresponding source, including
roles unused by the original class.

Let $`R_*`$ be the supremum of (3) over such compositions and
policy laws. Let $`K_j`$ be the nonnegative part of the unit
ball of an absolute monotone norm $`\|\cdot\|_j`$ on the role
vectors of kind $`j`$, indexed by the underlying kinds before
copying. Equivalently, $`K_j`$ is a compact convex subset of the
nonnegative orthant, contains a vector with all entries positive
and is closed under coordinatewise decrease there. Its gauge
$`\|x\|_j=\inf\{r>0:|x|\in r K_j\}`$, with componentwise
absolute values, is the corresponding norm by convexity and
monotonicity. We refer to the vectors $`u_j=(u_{je})_e`$ of
(1) as prices.

Require for each local list $`b`$ that
```math
        \sum_a H_b(a)\prod_q z_{q,a_q}\le1
             \qquad(z_q\in K_{j_{bq}}\text{ independently}).
```
For a class $`i`$ and deterministic physical policy $`\pi`$,
attach an independent vector $`z_c\in K_{j(c)}`$ to each
companion entry $`c`$ in the policy, where $`j(c)`$ is its
prescribed first kind. Use the same vector each time this entry
occurs across terms. Put
```math
 \begin{aligned}
 M^\pi_{i,P}(z)&=
  \sum_{\substack{p\text{ of }i,\pi\\ P_p=P}} w_p
           \prod_{c\text{ used by }p} z_{c,e_p(c)},\\
 G^\pi_{i,P}(z)&=M^\pi_{i,P}(z)+
       \sum_{j\text{ next at }(i,P)}
             \left\|\left(G^\pi_{i,P\|(j,e)}(z)\right)_e\right\|_j .
 \end{aligned}
```
Here $`e_p(c)`$ is the role of that entry in the pattern
specified by $`p`$.

**Norm formula.** With the stated closure assumptions,
```math
 R_*=\min_{(K_j)}\max_{i,\pi}\max_{z_c\in K_{j(c)}}
                     G^\pi_{i,\varnothing}(z)^{1/n_i}.
```
The minimum obeys the local list inequalities. The same supremum
$`R_*`$ is obtained over finite acyclic compositions using only
deterministic lists and deterministic choices of destinations.

### Upper bound for all compositions

Fix any admissible norms giving right side $`R`$.
Assign each copied kind $`j`$ a price vector in its own copy
of $`K_j`$. In a particular composition use these prices at
the destinations of companion entries. At each position class
average the terminal masses $`M^\pi_{i,P}`$ with its policy law,
then perform the norm recursion. By convexity and monotonicity
of the norms, the resulting value at the root is at most the
average of the policy values, hence at most $`R^{n_i}`$.
The local constraints hold for every choice of the prices.

For each $`j`$ fix a strictly positive $`v_j\in K_j`$. Perturb the
recursion by adding $`\epsilon v_j`$ to each vector of child values
before taking its norm. Record that perturbed vector divided by
its norm as the new price vector of the corresponding copy of
$`j`$. Every kind occurs at one unique prefix. This defines a
continuous self-map of the product of the copied balls. At a Brouwer
fixed point all these prices are positive. By induction (2) is
bounded by the perturbed recursion, since each child value divided
by its assigned price is at most the perturbed norm. As
$`\epsilon\downarrow0`$, the perturbed values converge uniformly
to the original values on the compact product, by continuity.
Thus even with cycles and arbitrary policy laws, (3) is at most
$`R`$.

### Extracting norms from deterministic acyclic compositions

Let $`R_{\rm ac}`$ denote the supremum over deterministic acyclic
compositions. It is finite by the upper bound using small boxes.
Build the countable family of formal expressions generated by all
sources and all deterministic operations applied to all compatible
tuples of earlier expressions. Each input place is one companion entry.
Identical subexpressions are shared. Sources and operations
with no inputs have depth zero. Every other depth is one plus
the largest input depth. For each depth include all formal
expressions up to that depth in one acyclic composition with every
permitted copy of every local list.

Call the maximum over classes in (3) for given prices the
score. Assign prices to the composition at depth $`h`$ with score at
most $`R_{\rm ac}+1/h`$. Include nonnegative auxiliary variables
$`\lambda_j`$ for the maxima in (2), one per copied kind.
Dropping copy indices, at each prefix we have
```math
 M^\pi_{i,P}(z)+\sum_{j\text{ next at }(i,P)}\lambda_j
 \le
 \begin{cases}
 (R_{\rm ac}+1/h)^{n_i},&P=\varnothing,\\
 \lambda_{j'} u_{j'e'}, &P\text{ ends with }(j',e').
 \end{cases}
```
The companion vectors here are the corresponding input prices.
All prices are bounded above by the singleton list constraints.
The auxiliary variables are bounded inductively starting at
the empty prefix. Take a diagonal subsequence over all depths.
We obtain nonnegative limiting prices and auxiliaries, with
the same inequalities at $`R_{\rm ac}`$, simultaneously for every expression
and every copied local list. The source inequalities force positive
prices in each coordinate of every source.

For each kind $`j`$ take the closed downward convex hull of its
observed price vectors. These sets $`K_j`$ have the required
properties. Every local list inequality holds for independent
choices of observed prices, since any tuple of copies, with
repetitions allowed, occurs in a finite composition. It extends
to the sets $`K_j`$ by separate linearity, monotonicity and
continuity.

Fix a deterministic physical policy and choose observed prices
for all its inputs independently. There is a formal expression using
exactly these input expressions. The limiting inequalities imply
$`G^\pi_{i,\varnothing}\le R_{\rm ac}^{n_i}`$. Indeed, if the vector of
child values is bounded by $`\lambda_j u_j`$, its norm is at
most $`\lambda_j`$ because $`u_j\in K_j`$. This proves the
claim by induction up the tree, including when some prices vanish.
Each terminal mass is separately affine in every companion
vector since a key occurs at most once per layout. The norm
recursion therefore gives a continuous, nondecreasing and
separately convex function of the inputs. The same bound extends
to arbitrary independent inputs from the balls by taking convex
combinations, decreases and limits one entry at a time.
Consequently these particular norms give value at most $`R_{\rm ac}`$,
proving all the equalities and attainment.

## Error after finitely many levels

Let $`R_h`$ be the rate (3) of the single acyclic composition of
all formal expressions of depth at most $`h`$, with all permitted
local lists. Let $`M`$ bound the individual prices from above by
the singleton constraints, and $`m>0`$ be a uniform lower bound
on all individual source prices in near-minimizing assignments.
The case with no left kinds has immediate equality at
depth zero. Otherwise both constants may be chosen explicitly. Indeed small boxes give
a common bound $`A`$, which we may increase to exceed all
$`R_h`$. A source term of positive weight $`W`$ whose path of
length $`l\ge1`$ passes through type $`(j,e)`$ forces
$`u_{je}\ge W/(A^{n_i}M^{l-1})`$. Use the minimum such bound.
Let $`L_i`$ be the largest left depth of a class. Then
```math
        R_h\le R_*\le R_h (M/m)^{\max_i (L_i/n_i)/h}
                      \qquad(h\ge1).
```

Take an assignment at score at most $`r<A`$ on this finite
composition and form $`K_{j,t}`$ by taking the downward convex
hull of the prices observed for kind $`j`$ at depths up to $`t`$.
The preceding induction gives, for $`0\le t<h`$, the bound
$`r^{n_i}`$ on each norm recursion with companion entries from
the balls $`K_{j,t}`$ and **all** child norms computed using
$`K_{j,t+1}`$. Indeed any tuple of input expressions of depth at most
$`t`$ admits the operation at depth at most $`t+1`$.

Use the new balls
```math
 K_j=\{z\ge0:z\le(x_0\cdots x_{h-1})^{1/h},
                        \ x_t\in K_{j,t}\},
```
where products and inequalities are componentwise.
They are compact, downward closed and contain a positive vector.
They are convex by Hölder's inequality, or concavity of the
geometric mean. By the arithmetic–geometric mean inequality
and nesting they are contained in the balls at depth $`h`$
and obey every local constraint. If $`y_t\ge0`$ are arbitrary
vectors of kind $`j`$, then
```math
 \left\|\left(\prod_{t\lt h}y_t\right)^{1/h}\right\|_{K_j}
 \le (M/m)^{1/h}
                  \left(\prod_{t\lt h}\|y_t\|_{K_{j,t+1}}\right)^{1/h}.
```
After normalizing the vectors on the right, this just replaces
the factor in $`K_{j,h}`$ by the all-$`m`$ vector in $`K_{j,0}`$.
A zero vector makes the inequality automatic.

Represent each companion price in $`K_j`$ by its defining
componentwise upper bound. For the individual inputs at time
$`t`$ use the indicated recursion with norms at time $`t+1`$.
Hölder bounds each terminal mass at the geometric mean input
by the geometric mean of the terminal masses. At any left prefix
apply the last norm inequality to the child vectors, followed by
Hölder for the sum over kinds and termination. Thus the value of
the new recursion is at most the geometric mean of the individual
recursions times $`(M/m)^{1/h}`$ for each remaining level.
At the empty prefix this is at most
$`r^{n_i}(M/m)^{L_i/h}`$. The norm formula and $`r\downarrow R_h`$
prove the estimate.

### The order of the finite-depth error is sharp

Take the edgeless graph on two vertices $`0,1`$, unit weights
and $`t=1`$. Use a single first kind of width one with a constant
role function. Its only local list writes a zero in one such slot,
so its price $`y`$ satisfies $`0<y\le1`$. A source has two
layouts $`000`$ and $`1L0`$, where $`L`$ is the left slot.
The only other class has layouts $`000`$ and $`1LR`$, where
$`R`$ is a right slot of width one, also with constant role.
Its only right list uses $`\{00,11\}`$ on this slot and one
companion. All comparisons of different layouts use their
first coordinate.

The cubes of the two class values in the maximum of (3) are
$`1+1/y`$ and $`1+2x/y`$ respectively, where $`x`$ is the
price of the companion's kind in its destination. Price one
everywhere gives $`R_*\le3^{1/3}`$, with equality by directing
the second class's companion to itself.

At depth $`h`$ the formal expressions form a chain. To achieve
cubed score $`1+\lambda`$ the prices must satisfy
$`y_0\ge1/\lambda`$, $`y_j\ge2y_{j-1}/\lambda`$ and $`y_h\le1`$.
Equality at each step gives feasible prices and the optimum
```math
 R_h=(1+2^{h/(h+1)})^{1/3},\qquad
 \log R_*-\log R_h\sim\frac{2\log2}{9(h+1)}.
```
Removing the local singleton list shows the need for some
boundary assumption. With no upper bounds on prices, finite
acyclic systems have rate one by taking prices successively
large in order from the sources. The loop still gives
$`3^{1/3}`$.
