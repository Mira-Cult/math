# A polynomial window radius for one ordinary monotone input

For [positive-fragment membership](../README.md#positive-fragment-membership) we sharpen the
[one-sided separation theorem](simultaneous-one.md).
Use the same finite words over $`\Sigma=2^P`$, order, successor
and their structural complements, two variable names and positivity
in the predicates from $`P`$.

**Theorem.** Let $`X,Y`$ be given by nondeterministic finite automata
with $`n_X,n_Y\ge1`$ states. Suppose $`X`$ is upward closed and ordinary
two-variable definable on [windows](successor-membership.md#window-encoding)
of radius $`r\ge1`$ by an order-only sentence, of arbitrary rank.
There is a computable

```math
\rho=(|\Sigma|+1)^{O(r)}(n_X n_Y)^{O(1)}
```

such that positive successor separation of $`X`$ from $`Y`$ is equivalent
to positive order-only separation of $`D_\rho(X)`$ from $`D_\rho(Y)`$.
The same statement holds if $`Y`$ is downward closed and has the
stated ordinary definition, by the duality in the one-sided theorem.
If either side qualifies but the side is unspecified, take the larger
of the two bounds. Smaller windows are projections of larger ones.

For fixed $`P,r`$ the separation decision under this promise is in
deterministic exponential space, and when a separator exists its
rank can be bounded by a double exponential in the input size.
The radius and the algorithm need no bound on the rank of the
ordinary definition. In particular this applies with one fixed
ordinary monotone input in the stated orientation.

## Separating the choices at every crossing

We use the [repeated sites and guard notation](simultaneous-one.md#the-test-and-the-repeated-sites)
of the one-sided proof. The issue there was how long a chain of
successive constraints on large-window alphabets could be.
We can separate the choices **at every link**. The essential
observation is that the lower row can activate the short switches
twice in the very same repeated band. This supplies the ordinary
passes to justify a substitution entirely within that band.

Keep the finite expression, the interval layout and the addition
of an upper interval at a lower free end. Thus every lower
suspension has an incident upper neighbor on either side, even
in the circular case on its periodic unrolling. At a crossing
between a lower $`i`$ and an upper $`j`$ use two different upper
suspensions in succession, in the direction from $`i`$ toward $`j`$.

1. The short suspension is entirely in the upper guard band at
   this crossing. Its alphabet is chosen together with the
   lower alphabet at $`i`$.
2. The main suspension uses the original upper $`H_j`$, extended
   into its bands. Its alphabet is chosen together with the
   other guard of $`j`$, independently of both lower neighbors.

After the short suspension and before the main one let the lower
path follow the upper one. The common stretch supplies the two
guards whose alphabets were chosen independently. At each of
the two switches we need compatibility only with its own upper
alphabet.

We give the new products, the estimates for pumping and the
detailed operation at a link. These replace the
[Ramsey selection](simultaneous-one.md#selecting-upper-intervals-for-a-reset)
through the [reset](simultaneous-one.md#a-reset-through-the-upper-path)
of the one-sided proof. We verify the remaining induction below.

## Choices before the test

Use $`\Gamma`$ for the alphabet of $`D_r`$ labels and
$`\mathcal V=\Sigma^{2r}`$ for the vertices of its unpadded walk
graph. Use the [twin-cut bound](simultaneous-flat.md#making-short-transitions-available)
$`L=(4r+1)(|\Sigma|^{8r}+3)+10r`$. Put

```math
\begin{split}
 W &=|\mathcal V|^3 n_Y^2,\qquad D=d(W),\\
 B &= 1+10^4(1+|\Gamma|)(1+r+L)
       \big(1+(1+|\mathcal V| n_X n_Y W^{12})^2\big),\\
 R &= D+100B+11,\qquad \rho=R+r ,
 \end{split}
```

where $`d`$ is the polynomial of the
[projected factors lemma](simultaneous-transfer.md#projected-factors-of-walks).
One can use just $`(|\Sigma|+1)^{2r+1}`$ possibilities for $`\Gamma`$.
These choices have the asserted size.

The test in the proof uses $`D_R(D_r(\cdot))`$. Each such label
is obtained from the corresponding $`D_\rho`$ label by a monotone
letter map. Indeed the padding pattern is fixed within comparable
labels and all entries used by the two shifts lie within the
available window. A bit of the output is expressible by a positive
test of the input bits, taking the disjunction of the conjunctions
of bits present in each valid label giving that output bit.
Consequently a positive separator in the nested test gives one
in the stated test. In the other direction a separator on $`D_\rho`$
always gives a positive successor separator by fixed shifts. It
remains to show that failure in the nested test rules out every
positive successor separator.

Include chosen accepting runs of **both** input automata in the
[finite expression](simultaneous.md#a-finite-expression-of-powers)
for that failure, updating on actual centers. Silent moves of
the input automata can be removed by silent reachability first.
Returning powers now preserve both run states. Upper decorations
as in [the two versions of the upper alphabet](simultaneous-one.md#two-versions-of-the-upper-alphabet)
use the chosen run on the returning turn. They record both
endpoint states of each edge. Determinism is unnecessary.

As before, $`T_i`$ is a nonpadded radius-$`R`$ observation alphabet
and $`A_i`$ its set of central $`\Gamma`$ edges. Each $`T_i`$ is
strongly connected in the overlap graph and consists of walks
over $`A_i`$, by the full passes in the repeated turns. Write
$`T_j^-,T_j^+`$ for the decorated upper alphabets at the left
and right bands of an upper interval $`j`$. Both project to $`T_j`$.

## Two products

Use only the following two kinds of products from the
[mutual case of the product lemma](simultaneous-transfer.md#several-simultaneous-comparisons).
All comparisons refer to the undecorated edges.
As in the [one-sided proof](simultaneous-one.md#bounds-and-products),
restrict each coordinate graph to its original center-edge support,
retaining the run decorations on upper coordinates.

* For each lower $`i`$, with upper neighbors $`j`$ on the left
  and $`\ell`$ on the right, take the three coordinates

```math
T_j^+,\qquad T_i,\qquad T_\ell^- .
```

  Require the middle coordinate to be below each of the others.
  Mutual coverage holds by the crossing condition and the
  projections of the decorated alphabets. At target radius $`h`$
  denote the resulting alphabet on the lower coordinate by
  $`\Lambda_i`$, and the decorated short-suspension alphabets
  on the other two by $`S_j^+,S_\ell^-`$.
* For each upper $`j`$ take a **separate** product on
  $`T_j^-,T_j^+`$ with equality of the plain edges. Mutual
  coverage follows from the identical projections. Denote the
  resulting decorated main alphabets by $`M_j^-,M_j^+`$ and
  their common projection by $`M_j`$.

Here a superscript always refers to the side of the upper
interval. The symbol $`\overline S`$ will mean projection of a
short-suspension alphabet. A free upper end has no short
suspension and just uses its main alphabet. In the circular
case take enough copies to distinguish the two neighbors of
each lower interval.

Each product has at most $`W`$ vertices. Every compatible
original pair at a link extends to the first product. An upper
observation at that link can independently be extended to the
second product. In either case the trimmed middle of the tuple
extends in both directions in the chosen product subgraph,
with trimming at most $`D`$ at either end. In particular we can
work with either alphabet at will in separate parts of the
repeated upper site.

## The operation on a single link

Consider $`i`$ lower followed by $`j`$ upper. We describe the
modifications in the exposed lower band $`J_i`$ just after $`H_i`$
and upper band $`I_j`$ just before $`H_j`$. Read the construction
in the other direction when $`j`$ precedes $`i`$. Directions of
inclusion are unchanged.

Take the [short switch pairs](simultaneous-flat.md#making-short-transitions-available)
covering $`A_i,A_j`$ and their twin cuts. Let $`K`$ be
$`A_i\cup A_j`$ together with the interfaces in both directions
of switching at those contexts. An activation uses isolated
occurrences of the lower observations of these pairs. Raise the
letters toward the corresponding upper observations between
left twins, between right twins and across the center, in
separate copies. Together with untouched passes these upward
changes exhibit all of $`K`$, including the entire interfaces.
Use two groups of $`k`$ complete activations on the lower row,
where $`k\ge1`$ is any rank testing $`X`$ on $`D_r`$. This rank
only governs the number of copies used in the proof.

Fix a target radius $`h\ge L+r+1`$ and rank $`m\ge1`$ for the new
comparison. In order on the respective actual bands reserve the
following positions and stretches, with many whole turns to spare
between them and at their ends.

* On $`J_i`$ reserve the right guard of $`H_i`$ on $`\Lambda_i`$, the
  first group of activations, two cuts $`q_1,q_2`$ in separate
  marker occurrences and the second group of activations.
* On $`I_j`$ reserve a left guard on $`\overline S_j^-`$, a cut
  $`a`$, a marker cut $`p_1`$, a right guard on $`\overline S_j^-`$,
  a long untouched stretch of full turns, a left guard on $`M_j`$
  and a marker cut $`p_2`$.

All guards have $`m`$ full passes. For the two splice pairs
$`(q_1,p_1),(q_2,p_2)`$ take fresh occurrences of one of the
original comparing pairs at a corresponding twin context.
Use the true decorations at the upper occurrences.

After pumping, activation and guard insertion we will substitute
the upper path from $`p_1`$ to $`p_2`$ for the lower one from $`q_1`$
to $`q_2`$. The desired schedule is as follows.

| Lower row | Upper row |
| --- | --- |
| Suspend on $`\Lambda_i`$ through $`H_i`$ | Expose up to $`a`$ |
| Expose $`J_i`$ up to $`q_1`$ | Suspend on $`\overline S_j^-`$ from $`a`$ to $`p_1`$ |
| Follow the upper path | Expose from $`p_1`$ to $`p_2`$ |
| Expose the remainder of $`J_i`$ and continue | Suspend on $`M_j`$ from $`p_2`$ into $`H_j`$ |

In particular, only the first upper guard must compare with
$`\Lambda_i`$. The main upper guard compares directly on the common
path. Only one of the two lower activation groups is exposed
against the short suspension.

### Pumping requirements

Use the [physical preparation](simultaneous-one.md#preparing-the-paths)
with the following requirements. On each pair of successive raw
chunks, each of length in $`[B,2B)`$, take one suitable original
observation at a center of each indicated kind met by the pair.
The two chunks together have length below $`4B`$, so the trimmed
observation covers both. Use the corresponding extended tuple in
the specified product.

* Lower $`H_i`$ and both attached bands through the lower guards
  use the coordinate $`T_i`$ in the three-coordinate product.
  Upper portions exposed against this lower suspension use a
  comparing member of $`T_i`$ in that product. In particular in
  $`I_j`$ before $`a`$ one can use the actual decorated member of
  $`T_j^-`$ and the corresponding lower coordinate.
* Use the actual decorated $`T_j^-`$ in the three-coordinate
  product through both short guards and the whole short
  suspension. For the main guard and from there through the
  inward end of $`I_j`$ use the same actual decorated alphabet
  in the two-coordinate product. In $`H_j`$ use any lift of the
  true plain observation to $`T_j^-`$ in that product. Keep the
  actual run separately. The other band uses the reversed rule.
* For the lower exposure up to $`q_1`$ use a comparing original
  upper observation with its decoration in the three-coordinate
  product. For the exposure from $`q_2`$ onward use a comparing
  original upper observation in the two-coordinate product.
  On the two chunks meeting an activation marker, use its
  prescribed partner in that product for the corresponding
  group. The second group needs **only** the upper lift in
  the two-coordinate product. Its lower positions have no
  $`\Lambda_i`$ requirement.
* At a splice marker synchronize the two actual rows on the pair
  of chunks meeting the marker, using the actual upper member in
  the applicable product. Use the three-coordinate product at
  entry and the two-coordinate product at exit. At a sample
  prescribe the indicated original comparison at the very center.
  No activation, sample or splice shares prescribed chunks with
  another such operation.

The stretch between the right short guard and the left main guard
can be kept untouched well inside the common portion. Leave at
least two further expanded chunks beyond each required guard
before ceasing the corresponding pumping. An unchanged stretch
can have buffers of arbitrary length, in particular longer than
$`2h+2r`$ on both sides of a chosen common cut.

### Simultaneous cuts and run states

Use the same spacing as in the
[simultaneous cut estimate](simultaneous-flat.md#simultaneous-cuts).
Place the prescribed chunks of length $`B`$ on either side of each
marker, pumping in the half away from the marker. At every cut
record the actual radius-$`r`$ vertex and **the state of the
original accepting run**, on either row. Include the product
vertices of the requirements on both neighboring chunk pairs.
Twelve product vertices per chunk still suffice. At a pair there are at most two
own bands or intervals, at most two exposure requirements and
room for a further plain lift in a main upper interval. The
marker prescriptions specify the choices for those requirements.

Take both records for synchronized chunks. The displayed bound
on $`B`$ is the cut estimate with these record sizes. Keep each
repetition inside one region of the schedule and avoid padding.
Since all the internal reservations can have arbitrarily many
spare copies, these boundaries impose no further spacing cost.
Repeat at two equal records to $`10(h+r+1)`$ copies in total.
A recorded walk still has two-sided extension after repeating a
piece between equal product vertices. Thus every required radius-$`h`$
observation, covered by an expanded adjacent pair, has the specified
membership or comparison.

On the upper band install all the indicated passes by
[decorated closed walk insertion](simultaneous-one.md#preparing-the-paths)
at actual decorated observations in the appropriate alphabets.
On the lower band use the
[ordinary insertion](simultaneous-flat.md#installing-full-lists)
with $`k`$ surrounding full $`A_i`$ passes for the lower guard.
The inserted labels have the required comparisons by mutual
coverage in the three-coordinate product or by the common path
in the two cases where an upper guard lies on that path.

### Justification at the link

The two groups of activations preserve the comparisons against
their respective upper suspensions. Every altered observation lies
within the expanded marker pair where the change was toward the
recorded upper trajectory. All changes of radius-$`r`$ edges are
within the protected central neighborhoods. Both groups therefore
supply $`k`$ full passes over the same $`K`$.

Use the substitution of the underlying path specified in the
schedule. The original intervening lower edges are over $`A_i`$,
and the new common path uses $`A_j`$ away from the switches.
All radius-$`r`$ edges meeting the switches belong to $`K`$ by the
choice of the twin contexts. The substitution, including the
$`r`$ affected centers on each side, is inside the lower band
between the two groups of $`k`$ full $`K`$ passes. It preserves
membership by the [ordinary middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence).

At $`q_1,p_1`$ the two trajectories compare before the switch and
agree after it over the supports of all observations seeing the
switch. This uses the two jointly expanded marker chunks,
including the $`r`$ underlying margins. Consequently altered lower observations just before the switch
are below members of $`\overline S_j^-`$ on the upper marker
trajectory, and the directly compared observations just after
the switch compare. At $`q_2,p_2`$ the reversed argument uses
$`M_j`$. All other comparisons in the schedule follow from the
pumping and insertions.

The lower interval with its guards remains on $`\Lambda_i`$. The
short upper suspension with its two guards stays on
$`\overline S_j^-`$. All actual upper observations from the main
left guard through the main right guard lie in $`M_j`$, by the
equality product. These are the precise conditions needed to
justify the corresponding changes in the formal lists by the
rank-$`m`$ middle-factor lemma. Distinct links operate on disjoint
bands. This completes the construction at every crossing.

## Terminals, periods and actual membership

Use the [free upper guard construction](simultaneous-one.md#a-free-upper-guard)
on the corresponding main alphabet whenever a main upper guard
has no crossing. Its decorated input is just $`T_j^-`$ or $`T_j^+`$
in the two-coordinate product. Its two lower preparations and
its switches use only comparisons to one upper alphabet at a
time. Its required product records are covered by the displayed
cut bound. As there, use higher target radii only for auxiliary
calls at smaller power depth.

The [circular induction](simultaneous-one.md#circular-induction-and-joining)
applies with the following details.

* Literal cuts and cuts in untouched smaller solutions work as
  before. In a circular chain of crossings choose **any** link
  and take the paired common cut in the untouched original upper
  turns between its short and main guards in the common portion.
  For joining a shoulder to that solution use the same turn,
  phase and run state, with buffers longer than twice the larger
  target radius plus $`2r`$. The two products on opposite sides of
  the cut are independent. At different target radii they require
  no agreement at the cut. The two activations use the same
  original twin contexts and edge sets. Thus the lower ordinary
  argument is valid across the cut.
* Use independent actual stopping cuts as there. In a chain
  of crossings choose spare chunk boundaries in original turns
  near the ends of the bands, outside the two groups, ordinary
  insertions and all witnesses. The corresponding original phase
  is available on both rows independently. The upper run state
  agrees across the stop. The lower substitution straddling a
  common cut is kept with its entire pair of witnessing groups
  when stopping on the lower row.
* The upper path uses its original edge support, and every mixed
  interface on a link has the original twin witnesses and occurs
  in both directions on the lower row by activation. For the
  [samples](simultaneous-one.md#interfaces-and-samples) every
  deleted lower position is in the single repeated band, so has
  an untouched representative in another full pass. In $`J_i`$
  one may take a sample before the first activation against the
  short upper suspension. In $`I_j`$ use spare original passes
  before $`a`$ against the lower suspension. An upper edge in the
  main interval has the same representatives, or a sample from
  a terminal at a free end. The remaining exposed portions are
  kept in full. Use the prescribed original comparison for the
  two sample chunks, whose partner occurs in the appropriate
  full passes, as in the cited argument.

We spell out why the original run record suffices on the lower
row even at nested terminals. First choose the whole finite
unrolling, including enough original turns through the later of
each pair of independent stops. Graph repetitions return to the
same chosen states of both original runs. **Before any ordinary
substitution or upward change**, perform all chunk repetitions
on these original paths. Each takes a piece between two equal
states of the corresponding original run, preserving acceptance.
The choices can be made in advance for the entire construction.

Indeed the repetitions used to prepare each link lie on original
chunks. On a terminal the inner solved periods have their own
such choices up to the stops, by induction. The fresh pumpings
for the second preparation and inward exposures begin on original
turns beyond the respective stops. The first preparation on solved
copies only changes underlying letters at samples. The operation
between the preparations is an ordinary substitution. Neither
requires another pumping of a previously changed chunk. At a
join inside a link the untouched original upper turns separate
the two sets of pumping choices. At an unchanged chunk boundary
used to stop, retain the same radius-$`r`$ vertex. Thus the required
chunk repetitions occupy disjoint parts of the original unfolding,
including any repetitions in material later removed.

Now perform the insertions, upward changes and ordinary substitutions
with the same order of witnesses as in the
[one-sided proof](simultaneous-one.md#completion-of-the-decision-procedure),
using both groups of each link for its lower substitution. These
operations preserve lower membership in context and the continuing
upper run. Their witnesses and switches are unchanged by having
performed the pure repetitions in advance, since joins are at
unchanged vertices and no ordinary witness is cut short at a stop.
The formal comparison follows by the schedules of the links and
terminals. As in that proof, on retained copies perform the nested
formal changes after the changes for which those copies supply
passes. This gives the required rank-$`m`$ equivalences and comparable
lists at every target radius. The radius claim follows.

## Decision space and separator rank

Here are details of the quantitative consequences. Use explicit
finite automata. For fixed $`P,r`$ write $`n`$ for the total input
size. The radius $`\rho`$ is polynomial in $`n`$. Let $`s`$ be the full
alphabet size on its window predicates, including formal labels.
Then $`s\le 2^{\mathrm{poly}(n)}`$. The window image automata also
have at most that many states, since a window can be checked for
the correct overlap and padding by remembering the previous window
and its position relative to the two ends, with the original
automaton reading the centers.

In the [order-only decision graph](separation.md#one-finite-graph-for-all-thresholds)
use counters indexed by row and recursion depth, reusing a counter
after its check finishes. This works because the recursion in
$`H_{q,A}`$ strictly decreases $`|A|`$, and distinct checks at the
same depth on a row occupy disjoint intervals. There are $`O(s)`$
counters. Each graph vertex has a representation of size
$`\mathrm{poly}(s+n)`$, keeping a stack of at most $`s+1`$ levels
per row. A level needs only the current alphabet, the choice of
alternative and position within its pass or concatenation, and
the current control choices. The run states, active flags and
split actions fit within the same bound. Edges can be tested
in this space from the recursion and the automata.

Hence for the number $`N`$ of vertices and $`c`$ counters,
$`\log N+c`$ is polynomial in $`s+n`$. The
[simultaneous pumping threshold](separation.md#pumping-all-checks-at-once)

```math
q=2(2+N2^c)^{3(3c+1)}
```

therefore has polynomial bit length in $`s+n`$. A computable upper
bound on $`N`$ from the representation size suffices. A vertex
with all counters capped at $`q`$ still has polynomial size in
$`s+n`$. Reachability is decidable deterministically in space
polynomial in that size. For configurations of $`b`$ bits test paths
of length at most $`2^b`$ by recursively halving the length bound
and enumerating the middle configuration. This uses $`O(b)`$
levels storing $`O(b)`$ bits each besides edge tests. Thus the
decision is in deterministic exponential space in $`n`$.

If the separation test succeeds, there is no path satisfying the
counter checks at $`q`$. By the [rank estimate](separation.md#approximating-ordinary-rank-equivalence)
the ordinary rank-$`f_s(q)`$ closures of the two window languages
have no comparable pair, where

```math
f_s(q)=q s(s+1)+s .
```

Writing $`f=f_s(q)`$, the [order-only product and cover bounds](order.md)
give a positive order-only separator of rank at most

```math
1+\left(\sum_{i=0}^{\min(f,s)}
       2^i\binom fi\binom si-1\right)^2
            \le 1+(1+2f)^{2s}.
```

This has bit length polynomial in $`s+n`$. The fixed-shift pullback
adds at most $`\rho`$ to the rank. Thus the original positive
separator rank is at most $`2^{2^{\mathrm{poly}(n)}}`$, as claimed.
$`\square`$
