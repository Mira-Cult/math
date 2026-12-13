# Direct stock: one-step redemption (9 states, 10 symbols, 83 arms)

This is a different logical program, **not just a relabeling** of the previous
9+10 images. The source has a shorter silent stock phase. The paid chart is
an ordinary two-way, one-dimensional, blank-start machine, head 0 in state 0.
Its only event is PRE0 on (6,7) → (7,R,8). There is no halt arm. Seven input
pairs are undefined, not implicit transitions:
(0,2), (0,3), (1,6), (1,7), (1,9), (2,9), (5,7).

## Why the scan disappears

Write q for a *logical* role in this section, not a physical row.
After all burns, q13 reads the right-hand reservation 9 at E. The old
program lent it ink 10, turned west toward pivot p, changed 7 there
to 8, returned east and finally erased the loan. This took
1 + 2(E−p) silent steps. The sole reason for the round trip was to
let the left-moving refund scan distinguish its pivot from a burn turn.

Instead distinguish the **scanners**, using the now-free return role:

* q13 on 12 writes 4 and moves left to q112, the burn-only scan.
  It crosses only the stock body. On 7, it writes 2 and turns right to q4.
* q10 now handles refund (and the existing copy contexts). On 7 or 6
  it leaves the delimiter alone and turns right to q15. It needs no 8.
* q13 on 9 clears the reservation and moves left to q17 immediately.
  The pivot already holds 7. The later q6 pivot turn accepts 7;
  the warm path keeps its old 8.

The new redemption has exactly **one** step, preserving the other cells.
This is not an arbitrary prepared-tape optimization. The stock-entry and
burn induction establish the pivot and body, then the refund proof and
its caller use the changed pivot representation. A full logical rebuild
is necessary: the previous all-time timing equation is not being reused.

## From the program to the paid machine

The authored changes are the control split, pivot representation,
two-stack regular grammar and paints. `redeem83.rkt` applies them to the
existing typed source obtained from the pinned 9+10/87 lineage. The stored
66 state assignments are the selected fixed-ribbon plan, not transition
rows. The generic lowerer must reconstruct 276 enabled cases agreeing on
82 hot slots. The seed solver redoes the paid blank-start search to
tick 75 with at most one extra arm. That arm is (8,5) → (6,R,0), silent.
The hot program alone is undefined at tick 2; the full program uses this
slot exactly once. `palette83.raw` and `palette83.rktd` are comparison
outputs, never inputs to assignment or startup synthesis.

`direct.py` changes the corresponding logical source and proofs in
the generated 10+10/98 Lean family, with explicit text and digest guards.
There are 29 rebuilt units. The 196 logical rows include a finite
83-step shadow prefix; the active 113 logical rows are compared against
all active source rows in Racket. Shadow states are not paid controls.
The suffix proof and the regular two-stack bridge above this family
are checked again for this exact image.

* The stock module proves `burnSafe` and `redeemSafe`; stock and
  refund callers and graph ingress compose into the rebuilt schedule.
* `Z2Redeem83Bridge` verifies the paid chart and closure;
  `Z2Redeem83Suffix` proves the divider-then-X invariant at all offsets.
* `Z2Redeem83Final` proves the cold and shared cuts, `aligned`
  (new logical tick 83+n versus paid tick 75+n), `exactNursery`
  and `recurrenceAndPaid`. These are claims about the exact blank start,
  not all prepared inputs, not a new ordinal calibration and not minimality.

Native checks include whole-tape seams (all other cells zero):

| Paid tick, state, head, word starting at −1 | Logical tick, state, head, word starting at −1 |
| --- | --- |
| 75, 2, 1, 7739 | 83, 111, 1, 7719 |
| 127, 1, 9, 7732273322 | 135, 11, 9, 7713371133 |

The 5,317,668-step check exercises all 83 physical arms, all 113 active
logical arms, and observes PRE0 at paid ticks 77 and 1345 (head −1).
It compares marked events and head motion throughout the aligned suffix.
Two startup controls (including a wrong event with the same final tape),
five divider/LAST dispatch controls and four one-edit stock controls
distinguish the stated obligations. The unbounded conclusion uses the
strict Lean proof, not extrapolation of those finite observations.
