# The 161-arm 34-state, 5-symbol beeper: blank-start theorem

The chart uses a single two-way infinite tape initially filled with 0,
starts in state 0 at position 0, and moves left or right at every paid step.
A transition with PRE0 emits the number zero **before** moving; an absent
transition is undefined. In particular, an absent transition is neither a
silent self-loop nor a paid halt.

**Theorem.** From blank, the chart always has a defined moving transition,
and for every natural number k it emits a (k+1)-st event, whose value is zero.

| Paid arms | Sole marked transition (read → write, move, next) | Exact Lean endpoint | Extra startup arms |
| ---: | --- | --- | --- |
| 161 | (31,0) → 0 R 30 | [Z2CrownFive161Final.recurrenceAndPaid](../lean-9x10/src/Z2CrownFive161Final.lean) | 0 |

The statement is `PRE0Recurs V ∧ ∀ n, Paid target (V.run n)`.
[Paid and PRE0Recurs](../lean-9x10/src/TMLib/Sparse.lean) refer to actual events and
actual defined keys of the stated machine. There are no outstanding growth,
scheduler or recurrence hypotheses in the final theorem. This is
an ambient Lean theorem about a deterministic, **cap-one** clock. It does
**not** derive internal unprovability in Z₂, implement arbitrary game replies,
or prove that these sizes are minimal.

## Proof

**1. A descent to the next output.** At height h start from the designated
restart matrix. Consider the walk expanding by one at each live pivot. Above
width two, an expansion is a strict change by
[NearOneStrict](../lean-9x10/src/NearOneStrict.lean). The bridge sends a tracked expansion
to a strict descent in the generated-matrix relation. Induction on
accessibility in Goucher's well-order therefore reaches width at most two
in finitely many steps; otherwise another related smaller array would
always exist. See [NearCapOneTermination.allNear](../lean-9x10/src/NearCapOneTermination.lean)
and [NearFirstFence](../lean-9x10/src/NearFirstFence.lean). Only the matrix well-order
slice is imported from the external development.

**2. Every logical step is implemented.** A graph cut records the ordered
column positions, the encoded matrix and the head at the live boundary.
Group together a finite run of terminal drops. If it ends above width two
at a live pivot, the growth lemma must produce a nonempty silent segment
ending at the cut for the one-copy expansion. The proof locates the actual
last live column and its predecessor, then
[the source schedule](../lean-9x10/src/Z2SourceScheduledProducer.lean) supplies the donor
word. [Ingress](../lean-9x10/src/Z2DirectStockIngress.lean) consumes the stock,
[the schedule](../lean-9x10/src/Z2DirectStockSchedule.lean) executes copies and credits,
and the final commit restores a canonical cut.
[CompleteGrow.grow](../lean-9x10/src/Z2DirectStockCompleteGrow.lean) proves the new
matrix encoding, boundary and all intervening moves, rather than assuming
a high-level operation takes place. This discharges the `Grow` premise of
[the epoch argument](../lean-9x10/src/Z2DirectStockConditionalEpoch.lean).

At the two-column fence the register segment emits exactly one zero and
establishes the restart for h+1. Induction on the distance to the first
fence proves a silent trace to that fence; induction on the requested
number of further epochs concatenates these traces and register segments.
Each epoch contains at least one move, so the resulting defined prefixes
are arbitrarily long. Compose with the checked logical startup. This proves
both recurrence and absence of an undefined logical step.

**3. Why the 161-arm chart can skip a round trip.** Here state numbers are
logical roles, not the physical row numbers in the table. The end cell E carries a reservation 9. A direct way to distinguish
refund from burn would be to write 10 temporarily at E, return to pivot p,
change 7 there to 8, cross the stock eastward again and clear the
reservation. That would cost 1 + 2(E−p) silent moves.

Instead split the leftward scans by **control**. Burn uses the freed role
112 on the stock interior and turns on 7 by writing 2; refund uses role
10 and can turn on 7 or 6 without changing either. Now the pivot already
has the right form for refund. On 9, role 13 clears E and goes left to
17 in one step. If the underlying tape t has t(E)=0 and t(p)=7,
clearing the overlay at E restores t exactly, which is also t with 7
written at p. This is [redeemSafe](../lean-9x10/src/Z2DirectStockStock.lean).
[The stock caller](../lean-9x10/src/Z2DirectStockStockCaller.lean) proves these
conditions for actual cuts after all burns; [refund](../lean-9x10/src/Z2DirectStockRefundCaller.lean)
and the ensuing pivot turn accept the new representation. The warm leg
still has its original 8. The shorter silent program has a 29-module logical proof.

**4. Why five inks suffice.** A painted tape need not translate one
logical letter to the same ink everywhere. In this example *zero* can
stand for either a genuine blank or a live boundary. To avoid ambiguity,
each role specifies a logical state, a physical state, an orientation,
and two ray types. The front ray starts at the head; the opposite ray
starts one cell away. A type is a vertex in a graph whose edges carry
pairs (logical letter, physical ink). Acceptance means there is a path
for **every** offset of that ray extending to infinity. Neither machine
consults the types while running.

The [grammar and placement](../lean-9x10/src/Z2CrownFive161Bridge.lean) have 46
types and 83 oriented roles. These are the useful distinctions:

* **Stock.** The ordinary left ray (0) has no 4. Type 43 records a
  crown of 3s and 4s. An interior 4 writes ink 2 in this encoding;
  a bottom 4 writes 0 and returns to type 0. A bottom 7 writes 1 and
  likewise returns to type 0. This separates the end of the run from
  an ordinary 4 without a sixth ink.
* **Pending 6.** Types 10, 11 and 13 omit the letter 6.
  Type 33 can continue on a 6 painted 3 or cross a distinguished 6
  painted 0 into type 10. Type 34 runs back to an 8. Types 35–38
  re-use the structure of a copy but turn through that distinguished
  6 instead of going straight to the 8. These are local grammar
  conditions; no test looks ahead to guess which occurrence is last.
* **Credit.** Types 20–23 retain the unpaid 16 and omit 2.
  Types 39–42 instead permit 2 with two tail choices: continue the
  paid strip, or cross into the unpaid class. The same rewind need
  not distinguish an old 2, a pending 16 and a boundary 8 at once.
  Types 30–32 are credit-only copies of 10, 11 and 9 that omit 6
  and 12. At the logical 3/8 turn (physical 8/4), the exposed type
  30 has to be admitted at 10. This need not be literal edge inclusion.
  The map P sends (30,31,32) to (10,11,9) respectively and fixes
  every other type. `creditLaw` checks that every edge (x,y,t)
  from i gives (x,y,P(t)) from P(i). Applying P to the whole infinite
  sequence of types proves acceptance of the very same paired ray
  after erasing credit annotations. See [erase](../lean-9x10/src/Z2RibbonProjection.lean).
* **Suffix.** A divider in type 8 must be painted 2 and immediately
  followed by an X painted 4, never an unrelated LAST. This holds at
  every offset by [dividerThenX](../lean-9x10/src/Z2CrownFive161Suffix.lean).
  The distinction matters because elsewhere LAST can also be painted 4.

**5. Ruling out silent rightward escapes.** A local rule table must
not discard a case simply because one long run didn't visit it. Here
the *source* has already been proved to run forever and to produce
arbitrarily many events, independently of the coloring. That lets us
exclude a regular set of right rays. The list of (logical state, type)
is

```
(5,44) (14,8) (8,8) (5,7)
(7,45) (5,33) (8,33) (14,33) (9,33)
```

Type 44 starts with (5,2) and exposes type 8. Type 45 starts with
(2,4) or (3,3) and exposes type 33. For each listed pair, inspect
**every** first edge from its type. Either the source instruction is
absent, or it is silent, moves right and enters another listed pair
that accepts the exposed tail. This is `sealedTraps`. In the second
case, the modified tape cell is strictly behind the head. A witness on
the remaining ray survives unchanged. An absent instruction cannot
occur along the independently proved paid source run.

If the source ever had such a ray, induction would keep it inside the
list forever with constant emitted prefix. Taking the next event beyond
that prefix contradicts source recurrence. This is
[excludes](../lean-9x10/src/Z2RibbonTrap.lean); [safeOrigin](../lean-9x10/src/Z2CrownFive161Final.lean)
transports a hypothetical witness through the one-cell translation.
The argument does **not** assume recurrence of the physical machine.
It would be unsound for a general program known only to run forever
without any guarantee of further output.

There are 342 enabled role/edge cases before this exclusion. Exactly
four are set aside: roles 50 and 51 on logical 5 exposing type 8,
and role 64 on logical 2 or 3 exposing type 33 (zero-based roles).
Every other case has a physical action with the same direction and
event. For a forward move expose the front tail; for a turn expose the
back ray. The written pair is pushed onto the new back ray. The finite
`closure` check and [guardedForward](../lean-9x10/src/Z2RibbonTrap.lean) prove the
infinite invariant is preserved. All 161 physical keys have a
checked non-retired logical owner (`owners`); this need not imply
that every key occurs on the blank run.

**6. Blank startup costs no additional keys.** The 12 silent physical
steps from q0 on all zeros use exactly the following state/read keys
in order. They are already included in the continuing chart:

```
(0,0) (23,0) (26,1) (10,0) (33,0) (19,3)
(12,0) (6,2) (15,4) (15,3) (15,0) (32,2)
```

Only (15,1), (17,1), (19,1), (20,4), (24,1), (25,1), (30,2),
(32,1), (32,3) are absent in the entire 34-by-5 rectangle. There is no bootstrap instruction in a missing slot,
prepared input or extra exterior marker.

At logical tick 83 the silent prefix ends in state 111 at cell 1.
At physical tick 12 it ends in q22 at cell 0. Translate the logical
head and tape one cell left:

| Original logical cell | −1 | 0 | 1 | 2 |
| --- | ---: | ---: | ---: | ---: |
| Physical cell | −2 | −1 | 0 | 1 |
| Logical letter | 7 | 7 | 1 | 9 |
| Physical ink | 0 | 0 | 4 | 2 |

Every other cell is zero on both tapes. In particular the two live
7s now look like blank cells. Type 0 looking left admits (1,4),
(7,0), (7,0) and then (0,0) forever; type 2 to the right admits
(9,2) and continues in the blank type 1. These two infinite witnesses
prove [seam](../lean-9x10/src/Z2CrownFive161Final.lean).

**7. All later outputs.** Induction now gives
[shared and aligned](../lean-9x10/src/Z2CrownFive161Final.lean): for every n, the two
event words at logical time 83+n and physical time 12+n agree and
the physical head is exactly one cell left of the logical head. All
logical outputs are after the silent prefix. Each has a corresponding
physical output, with a one-time offset of 71 ticks. Arbitrarily long
physical prefixes end in a running state, so no earlier missing
instruction or halt is possible. This proves both conclusions.

## Repricing the previous five-ink assignment

The logical rows, 83 oriented roles, 46 grammar types, first-edge
language, projection and nine trap clauses are unchanged. The search
changes the emitted state assignment and the physical ink on grammar
edges together. Each of the 338 retained typed cases requires a
specific write, direction, successor and event. Two owners may share
a physical (state, read) key only when all four effects agree.

Compare the two partitions of the same 338 cases by paid key. The
common refinement has 200 nonempty blocks. Splitting the old 165
blocks to that refinement costs 35, then coalescing saves 39, leaving
161. These are counts of unit changes, not claims that the compiler
performs them greedily. For example, four cases at the previous
(18,3) and four at (33,3) now all issue (24,4) → 1 R 24 without an
event. They cover suffix X in both the unrestricted and required-X
roles. No startup key or trap was newly removed. This was a bounded
search, not a global lower bound.

## Verification from source

Use [apgoucher/z2_eq_bm4 at 9bd7bb0](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c)
with its checked-in `lean-toolchain`, Lake manifest and mathlib package
cache. Toolchain: Lean 4.33.0-rc1 (62eed1db4d67), Lake 5.0.0-src+62eed1d,
mathlib eba3d887fc52c98627f4b81507c0efc3096e91b9. An example setup with
Git, elan, Bash and GNU coreutils:

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git /path/to/z2_eq_bm4
git -C /path/to/z2_eq_bm4 checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd /path/to/z2_eq_bm4 && lake exe cache get)
bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 161
```

Run the last line from this directory. Set `LEAN_RC1` for an explicit
Lean executable. The verifier checks source digests, starts in a fresh
output directory, uses external package artifacts only from that
checkout's `.lake/packages`, and rebuilds the 23 upstream BM4 modules
and 158 local modules from source. No prior machine or BM4 objects are
used. It uses `--trust=0 -DwarningAsError=true`; three weak tactic-style
linter options are disabled only on the units in `legacy-style.order`.
The final theorems report only `propext`, `Classical.choice`, and
`Quot.sound`. The Wire module serializes the actual Lean table, and the verifier
checks the resulting raw bytes against the expected digest.

The order file is an explicit import closure: 123 common local units,
29 direct-stock units and six chart/transport units. External BM4 and mathlib
source is not vendored. The shared matrix bridge is the stated
well-order slice, not an assertion that this build checks the entire
external ordinal comparison or every ancillary development.

For an optional independent finite replay, set `CHECK_NATIVE=1` when
running `check.sh` with Racket available. This extra check executes the
two tables serialized from Lean, not a separate model. In 5,317,668
physical steps it exercises 155 of the 161 paid keys and all 196
logical keys including the two startups. The unobserved keys (9,4),
(11,2), (11,3), (19,2), (20,1), (27,1) remain charged. The physical marks
at 14 and 1282 correspond to logical marks at 85 and 1353. Negative
controls delete each startup instruction at its first use, insert a
spurious early mark while leaving the seam unchanged, repaint the
apparently blank boundary at −2, and suppress the real mark while
preserving motion. The checked replay accepts only the complete
5,317,668-step horizon, not zero or a partial run. The finite checks
are not a substitute for the unbounded proof.
