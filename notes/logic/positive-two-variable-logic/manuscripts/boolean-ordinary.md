# Boolean separation with two ordinary inputs

In the [Boolean separation reduction](boolean-hardness.md)
for [positive-fragment membership](../README.md#positive-fragment-membership) one can instead require
both languages to be ordinary two-variable definable with
order and successor. The recursively enumerable completeness,
one predicate, one fixed language, disjointness and the gap
between positive separability and failure of Boolean separation
all persist. This variant omits the two monotonicity promises.

The issue is that opposite phase increments across arbitrarily
long gaps are hard to check locally while still providing the
same window witnesses in both rows. We give ordinary gap letters
two possible phase records. Near a packet both rows can display
the same pair of records. Farther away each row can display
only its own record, using a letter comparable with every
two-record gap in the required direction.

## Local format

Make the following changes in the two uncoded languages.

* Use header phases modulo six. Require phase zero at the first
  packet of every normal stage. The phase advances by $`+1`$ in
  $`X`$ and by $`-1`$ in $`Y`$. Record the phase throughout the packet.
* Decorate each packet by the run of a fixed finite automaton
  checking its prescribed format, including the parity bit in
  upper packets. Use common decorations in the two rows. This
  check does not include the initial configuration requirement.
  For example, put the transition on every letter of the packet
  and use a deterministic automaton, restarted at each header.
* Require at least one gap letter before, between and after
  packets. On such letters store the phase of the **next**
  packet. For the trailing gap use the phase that would come
  next. Require this final value to be $`5`$ in $`X`$ and $`1`$ in
  $`Y`$. Allow a special gap $`s`$ only at value $`3`$.
* An ordinary gap $`e`$ either has a shared label $`e_{p,t}`$ for
  a pair of values modulo six, or a private label $`e_p^X`$ in
  $`X`$ or $`e_t^Y`$ in $`Y`$. Use the first coordinate in $`X`$ and
  the second in $`Y`$, with no constraint on the unused coordinate.
  Give the special gap one shared label of value $`3`$ in both
  rows. All stage indices and upper parity bits are still stored.

The stage starts with gap value zero and ends with the specified
different value. The value is constant within each gap and is
updated only by a packet. Hence each stage has $`5`$ modulo six
packets, in particular at least five. A special gap has at least
three headers earlier and at least two later, as required.

All conditions so far are checked by first and last letters and
adjacent pairs. Indeed switches specify both incident stage
kinds and residues. Consecutive letters within a stage agree on
its data. The packet transitions form an accepting path from
initial to final state, with their phase compared to the incoming
gap and the updated phase to the outgoing gap. These are ordinary
two-variable successor tests. Finally, at every lower header in
$`X`$ with no earlier rising switch, require the fixed payload $`c_0`$
by reading its symbols at fixed offsets, including the end
symbol. This is an ordinary two-variable test by repeated unary
shifts and is the only requirement varying with the input.

## The order and the halting direction

Within the same stage kind and data, put every shared ordinary
gap below every private ordinary gap in a lower stage and above
every private ordinary gap in an upper stage. Make no further
same-level strict comparisons. In the comparisons between levels
ignore gap records and packet decorations, retaining phase equality
at matched headers. The switch rules still use the special gap.
The resulting order is transitive. The added same-level comparisons
concern only ordinary gaps, whose comparisons between levels are
unchanged by their records. Again encode each symbol by its
principal downset.

The [halting argument](boolean-hardness.md#halting-implies-positive-separation)
now applies directly. At equal levels the extra comparisons
concern only ordinary gaps. Headers are still matched exactly
in phase and projected colors still agree. The progression
increments are distinct modulo six and the special-gap condition
still holds. The argument excluding pointwise comparison on
physical words is unchanged.

## Providing the witnesses in both rows

In the [nonhalting construction](boolean-hardness.md#nonhalting-rules-out-boolean-separation)
keep the same payloads, transitions, clock adjustment, dummies
and stage cuts. In each normal stage use arbitrarily many cycles
of six packets in the required order from phase zero, with a
special gap after packet three of each cycle. Finish with five
more packets. For a packet of phase $`a`$, use a long constant
run of shared ordinary gaps

```math
e_{a,a}\quad\text{before},\qquad
          e_{a+1,a-1}\quad\text{after}.
```

Use shared gaps $`e_{3,3}`$ on either side of each special gap.
Between these runs at consecutive items use a long constant
run of the private ordinary gap with the required active value.
Use private runs also at the two ends of the stage. All the
runs here have length at least $`10r+10`$ for target radius $`r`$.
The format is valid since consecutive packets advance according
to the active record and the special gap always has active value
three. Each central cut between full cycles supports the alphabet
of windows of the periodic repetition in its own row, provided
there are enough cycles on either side.

These two alphabets for a given stage can differ. We check that
the windows between consecutive cuts still have all the bounds
of [test 3](mutual.md#the-three-kinds-of-factors), or its dual,
using the opposite row's alphabet.

* A window meeting a switch is bounded by the special-gap
  patterns with shared neighbors $`e_{3,3}`$, or by constant
  dummy windows where applicable. The actual ordinary gaps
  around the switch are private, hence above every shared gap
  on the lower side and below every shared gap on the upper side.
* Away from switches, a packet window has an identical match
  in the other row's repetition of that stage, since every
  phase occurs and the same packet decoration and neighboring
  shared runs are used at that phase. The same holds for a
  special gap. A window of ordinary gaps meets at most one
  shared run. Extend its shared symbol constantly across the
  private part, or choose any shared run in the periodic stage
  if the window is entirely private. The resulting window is
  available in the other row and compares correctly within
  that level.
* For the opposite-level match, every comparison sees the same
  undecorated packet and gap patterns as before, with all six
  phases available. In particular the clock adjustment at the
  last rise is tested after ignoring packet decorations.

Thus all the required lower and upper bounds hold. The same
insertions give mutual preservation at arbitrary radius and
rank, ruling out a Boolean separator.

Finally apply the same binary code and omit the closure operations.
The code preserves the reduction and disjointness. An ordinary
two-variable sentence can check a complete parse by the
[block validity conditions](graph-promises.md#keeping-the-promises-in-the-binary-reduction)
and test the decoded language at block starts by fixed shifts.
Both binary inputs are therefore ordinary two-variable languages
with successor.
