# Ending a periodic comparison at a prescribed guard

This is the induction step for a terminal of an alternating chain in
[positive-fragment membership](../README.md#positive-fragment-membership). The [main proof](simultaneous.md)
supplies the periodic input to this step at smaller induction depth.
We use the [walk and rank conventions](simultaneous-flat.md#words-walks-and-comparisons)
and the [short switches](simultaneous-flat.md#making-short-transitions-available)
of the alternating chain proof.

The difficulty is that a guard needed on one row can itself contain
many changes in both rows. We can solve the repeating interior at
a larger observation radius. Its actual paths may then contain new
edge types. We must switch to a prescribed guard for the next
suspension without importing these extra types into it. The two
sides of a common actual path will use the same ordinary edge set,
but will realize it using different long observations.

## The requested guard

Start with a long repetition of a pair of original actual paths,
each a closed walk of radius-$`R`$ observations. Write $`T,U`$ for
their observation alphabets and $`A,B_0`$ for the corresponding
center edge alphabets at radius $`r`$. Here $`B_0`$ denotes an alphabet,
and $`B`$ continues to denote the chunk length bound of the
[parameter choice](simultaneous-flat.md#parameters-and-simultaneous-alphabets).
Assume the observation alphabets cover one another. The two periods
may have different actual lengths.

We give the construction toward the right, for a desired suspension
of $`X`$ on the lower row. Reverse the order of reading for the left
version, using the reversed presentation of the path graph.
For a desired suspension of $`Y`$, interchange the roles of the
rows and reverse every comparison.

Fix a radius $`h`$ and rank $`m`$. Let $`\Lambda`$ be the alphabet
of $`h`$-observations given by the [product construction](simultaneous-transfer.md#several-simultaneous-comparisons)
for a bounded component with $`T`$ as one of its coordinates. In
particular $`\Lambda`$ is strongly connected, consists of walks over
$`A`$, and each original $`T`$ observation has its central part on a
two-sided product walk, with the trimming bound used in the chain
proof. We want $`m`$ full passes of $`\Lambda`$ on the left of an
$`X`$ suspension and only letters of $`\Lambda`$ from those passes
through its inward edge. The remainder of that suspension and
the right guard belong to the enclosing chain.

On the inward side of this operation the physical $`X`$ path continues
on the original $`T`$ trajectory with the product pumping. On $`Y`$
expose the original path, likewise pumped. Within this repeating
segment each original $`Y`$ observation in $`U`$ has a $`T`$ comparison.
If a second guard is required farther to the right, on $`Y`$ within
the same repeated segment, give it the usual construction against
the already suspended $`X`$. The corresponding transfer requirement
is included when choosing $`\Lambda`$.

## Periodic input to the step

Suppose we can first realize as many copies as needed of a solved
period for a target radius

```math
H>10(h+L+r+1)
```

and rank $`m`$, where $`L`$ is the fixed neighborhood for twin cuts.
Such a period may use several complete turns of the original paths.
Write $`C,D`$ for its two actual circular $`\Gamma`$ walks. Read
observations across period boundaries on their repetitions.

We state exactly what is needed of this solution.

* There is a paired **common cut** in its actual and formal paths.
  Starting there, the two formal periods compare. On each row the
  formal list is obtained from the actual $`H`$ observations by
  changes between $`m`$ full passes of the corresponding alphabets,
  possibly nested. The common cut is outside these changes and
  their guards. Thus copies can be concatenated. It is possible
  to enter these copies from the outer part of the construction
  with the matching neighborhoods at this cut.

* On each actual row separately there is an **ordinary stopping cut**.
  After arbitrarily many repetitions one can stop applying the
  ordinary operations there and continue on the original periodic
  path, at the corresponding original phase and the same radius-$`r`$
  vertex. All the ordinary operations performed so far still have
  their full witnesses. The two stops need not correspond to one
  another or to the common cut. No formal comparison beyond either
  stop is assumed.
* The edge supports of $`C,D`$ contain $`A,B_0`$ respectively and both
  lie in $`A\cup B_0\cup J`$. Here $`J`$ consists of mixed interfaces
  occurring on both actual walks. Each has a witness consisting of
  a comparing pair $`a\in T,b\in U`$ and twin cuts in their central
  $`L`$ neighborhood. Both directions of switching at this context
  are included.
* For every edge of $`A`$ and every edge of $`B_0`$ there is a **sample**.
  This is a pair of actual radius-$`H`$ observations of $`C,D`$ comparing
  pointwise, with the given edge at its center on the prescribed row.
  Throughout the central $`L`$ neighborhood the pair agrees with a
  comparing original pair $`a\in T,b\in U`$. These positions need
  not be paired in the formal comparison. They may be in different
  copies.

The common cut is for joining the comparisons. The two stopping cuts
are for preserving membership of the actual paths. The distinction
allows the two rows to stop at different times, once a suspension
absorbs the change of placement.

**Terminal lemma.** Under these hypotheses the requested guard can
be provided. Membership of the physical words is preserved, and the
construction gives the indicated comparisons and formal rank-$`m`$
preservation at radius $`h`$. The resulting construction retains all
the samples at the projected radius $`h`$. Any additional edge outside
$`A\cup B_0\cup J`$ belongs to an interface of the stated kind present
on both rows.

## Two preparations of the same ordinary alphabet

**Proof.** Let $`M_X,M_Y`$ be the sets of radius-$`h`$ observations of
the periodic walks $`C,D`$. They cover each other. Indeed the formal
periods at radius $`H`$ use exactly the same alphabets as the
corresponding actual ones, by their guards or by rank one. Now
project to radius $`h`$. Projection preserves every indicated formal
change, since the image of a full pass under a letter map is a full
pass on the image. Long untouched groups of periods supply as
many full passes on $`M_X,M_Y`$ as needed.

At each sample select twin cuts on either side of its center as in
the chain proof. The bound defining $`L`$ leaves their contexts within
the unchanged neighborhood of the original pair. Let $`J'`$ comprise
both directions of these interfaces and put

```math
K=A\cup B_0\cup J\cup J'.
```


### On the solved periods

Make isolated upward changes on $`C`$ toward the $`D`$ observations
at the samples. Use three separate occurrences per sample, with
the short excursions between twin cuts on either side and a longer
one exhibiting the central $`D`$ edge. Keep whole untouched copies
between changes. These supply $`A,J`$, and the excursions add
$`B_0,J'`$ without any edge outside $`K`$. On $`D`$ use the reverse
downward changes. This also gives all of $`K`$.

Every altered radius-$`h`$ observation on $`C`$ is below one from
$`M_Y`$. Use the $`D`$ sample shifted by the same offset. The margin
in $`H`$ includes the whole support of any observation meeting the
change, with the extra $`r`$ letters at either end. On $`D`$ the altered
observations are likewise above members of $`M_X`$. The untouched
ones use mutual coverage. We can place all changes farther than
$`2h+2r`$ from the ends of a group, leaving unmodified copies.

### On the original upper periods

We can also produce precisely $`K`$ on the original $`Y`$ periods
with the fresh product pumping for $`\Lambda`$. Use the following
choices.

1. Keep unmodified copies to supply $`B_0`$.
2. For each sample with original witness $`a,b`$ make the same
   three downward excursions on occurrences of $`b`$ toward $`a`$.
   This gives $`A`$ and $`J'`$.
3. For each remaining interface in $`J`$ perform the short excursion
   between the twin cuts of its original witness. Both directions
   occur. One witnessing pair per paired context type suffices.

On the two chunks meeting a prescribed $`b`$ marker use the indicated
$`a`$ as the $`T`$ comparison. Extend this observation to the product
as in [simultaneous pumping](simultaneous-flat.md#pumping-the-two-paths).
Repeat at cuts away from the central $`L`$ neighborhood. Every altered
$`h`$-observation is above a member of $`\Lambda`$, since the product
walk on those expanded chunks supplies a lift over the entire support.
The other $`Y`$ observations use arbitrary $`T`$ comparisons for the
original $`U`$ windows. Separate all the prescriptions by sufficiently
many copies. They are placed well after the ordinary stopping cut
of $`Y`$, so that the original observations are available in full.

The two preparations use the same short interfaces. Their repetitions
can be chosen independently. In particular no pump cuts from the
larger-radius solution are imposed on the product at the present level.

## Order of the operations

We now arrange the two preparations on the physical paths. The order
in the display is the order in the new formal comparison. A change
of exposure can advance the two actual rows by different lengths.
The parts labeled ordinary copies in this display are untouched
copies of the solved period with their own formal comparisons.

| Portion | Lower row | Upper row |
| --- | --- | --- |
| Outer copies | Ordinary copies | Ordinary copies |
| First alterations | Expose altered $`C`$ | Suspend on $`M_Y`$ |
| Intermediate copies | Ordinary copies | Ordinary copies |
| First upper $`K`$ passes | Suspend on $`M_X`$ | Expose altered $`D`$ |
| Common portion | Follow $`C`$, then the original $`X`$ trajectory and the new guard | Follow the same path |
| Second upper $`K`$ passes | Begin the requested $`\Lambda`$ suspension | Expose altered original $`Y`$ periods |

**First alterations.** Start with untouched solved periods, then
expose a group of altered $`C`$ copies while $`Y`$ is suspended, and
resume untouched solved periods. Use the common cuts and unaltered
copies near both ends. On the upper path the actual $`D`$ copies have
not changed. Its suspension uses $`M_Y`$, with $`m`$ full passes on either
side. The upper formal labels exist by the first preparation. During
this exposure use the actual altered $`C`$ trajectory on $`X`$, omitting
the earlier internal formal changes there.

**Enter the common portion.** Now expose a group of altered $`D`$
copies with at least $`k`$ full $`K`$ passes, while $`X`$ is suspended on
$`M_X`$. Start at a common cut. Use extra copies beyond the $`k`$ passes
for the next switch. At a sample change the $`Y`$ trajectory from $`D`$
to its matching $`C`$ trajectory at one of the chosen twin cuts.

The actual $`X`$ trajectory ends its suspension at the chosen $`C`$
sample position, with sufficiently many complete $`C`$ copies on the
left. From there the two actual paths follow that same $`C`$ trajectory.
Keep enough untouched common copies to supply the $`m`$ full $`M_X`$
passes on the right, with more than $`2h+2r`$ clearance. This is
before stopping the ordinary operations on $`X`$.

At centers seeing the switch the two trajectories compare in the
direction $`C\le D`$ before it and agree thereafter, throughout the
required neighborhood. Thus the exposed $`D`$ labels just before
the switch have their lower labels in $`M_X`$, using the corresponding
$`C`$ sample. From the switch onward compare actual labels.

**Install the requested guard.** While the rows are following the same
path, stop the ordinary operations on $`X`$ at its own stopping cut
and continue $`X`$ in its original cycle with the $`\Lambda`$ product
pumping. Prescribe the same trajectory on $`Y`$. The join needs to
match at the radius-$`r`$ vertex. The $`h`$-labels at the join agree
between the two paths because its entire neighborhood is common.

Continue for enough original periods to reach the part whose
observations lie in $`\Lambda`$. There insert $`m`$ complete passes over
$`\Lambda`$ in the $`X`$ trajectory, with $`k`$ ordinary $`A`$ passes on
either side, by the [closed walk insertion](simultaneous-flat.md#installing-full-lists).
Follow this same entire trajectory on $`Y`$.

**Leave the common portion.** Farther along use a fresh pair of
original markers $`a,b`$ from one sample. Start the desired $`X`$
suspension at a chosen twin cut. The $`X`$ path continues on its $`a`$
trajectory and the $`Y`$ path switches there from $`a`$ to $`b`$. The two
expanded marker pairs have been pumped jointly on $`a,b`$ and on
the product with coordinate $`a`$, with their centers left unchanged.
This uses no more records than a [reset](simultaneous-flat.md#a-reset).
Thus actual $`h`$-labels compare on the common side of the switch,
and on its other side the altered $`Y`$ labels have their lower
labels along $`a`$ in $`\Lambda`$. All labels on $`X`$ starting at the
new passes are on the intended $`\Lambda`$ trajectory. This includes
the whole guard and its inward edge.

Expose the second group of $`k`$ full $`K`$ passes in the original
upper periods. These and the remaining exposed upper path in the
repetition are supported by the $`\Lambda`$ suspension on $`X`$.

## Why the changes are permitted

Choose a sufficiently long original repetition on both rows,
retaining the same original unfolding through the later of the two
ordinary stops. All switches, groups and unused portions fit by taking
enough original turns. The original paths may continue independently
after their two stops. In particular use an untouched initial portion
of the original upper periods after stopping, before the second
preparation. Separate the actual matches of markers from the stops
and from all other edits by whole spare copies.

On $`Y`$, before prescribing the common path, use the solved copies up
to their own stopping cut, then the original periods with the
product-preserving pumping. Apply the downward changes in the two
groups of $`K`$ passes. Everything between the groups belongs to $`K`$,
including the join at the original vertex. Replace the portion
between the two switches by the common path, including the altered
radius-$`r`$ edges at the switches. This is a valid walk with unchanged
end vertices, all over $`K`$, between $`k`$ full $`K`$ passes on either
side. Thus the ordinary middle-factor lemma preserves membership.
On $`X`$ membership was preserved by the ordinary operations up to
its own stop, the upward changes, and the insertion over $`A`$.

For the formal comparison, make the new $`M_X,M_Y`$ replacements before
the internal changes in the surrounding untouched periods. The new
guards are then physical passes. The smaller changes still have their
own unchanged guards and are performed only in retained copies.
The requested $`\Lambda`$ passes are physically present on the inward
side. They can be used for the enclosing replacement, which is
disjoint from these earlier changes.

All original samples are kept in untouched solved copies. The only
additional edges outside $`A\cup B_0\cup J`$ are interfaces in $`J'`$,
which occur in full on both rows by the separate groups of excursions.
The common portion uses only $`K`$. This proves the terminal lemma.
$`\square`$

When two requests point in opposite directions, use a common middle
stretch of untouched solved periods and apply the two mirrored
operations outward. When they point the same way, supply the second
guard farther inward against the first suspension as described at
the start. In both cases one can keep arbitrarily many spare copies
in the untouched or original portions.
