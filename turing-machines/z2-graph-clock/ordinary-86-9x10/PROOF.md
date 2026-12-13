# A stock-row repaint: 9 states + 10 symbols, 86 defined arms

This is a sibling of the 87-arm paired-divider machine. Both have
single-head L/R moves on an ordinary bi-infinite tape, all cells blank
(0), start q0 at position 0. The score stays 19, with one fewer arm.
There is no Halt and no default behavior. The four omitted keys are
(1,7), (5,2), (5,3), (7,9); the proof excludes them throughout the
blank-start run. Only **(6,7) → (7,R,1)** emits PRE0. The paid
initializer **(8,0) → (7,R,2)** is silent and runs at ticks 1 and 9 only.

* `palette86.raw` SHA-256:
  `480475cf227ab3eb2dd1d405e82cba38b0ff0a11979166507589b3dae23074a4`.
* `palette86.rktd` SHA-256:
  `5834b8aa547b10ea31d70486eed1b18cfcf0b54080523c68d2c65e29b576a8f6`.

## What changed

In the old 30-type grammar, swap paints 3 and 7 on the stock ray
(type 2) only. Its logical 9 now uses ink 7, and logical 12 uses ink
3. This is **not** a global renaming. The changed read/write collisions
permit a different partition of the 66 roles among 9 physical states.
The 278 enabled cases over 114 logical source arms now lower to 85
hot slots instead of 86. The same one-arm cold search limit and the
same 19-step bound still suffice.

The companion Beaver `ribbon-repaint` test regenerates this result by
trying each pair of present nonzero paints in one grammar row, then
solving for control colors without an input assignment. Of 149 swaps,
67 fail the regular-ribbon structural checks. Two yield a state-minimal
plan with at most 85 hot arms. The 2↔3 stock variant has 48 minimizing
assignments and none boots within those bounds; the 3↔7 variant has 72
and includes this winner. These are counts in a local search. Other
grammars, paints, role types, non-minimizing hot plans, and seam
choices are not ruled out. In particular, 86 is not a lower bound.

To keep this proof independent of the optimizer, `swap86.rkt` records
the resulting 66-color certificate and its single grammar edit. It
takes the prior logical source and role **types**; it does not use the
old role assignment or any physical target as input to the lowerer.
The unchanged compiler re-derives all hot actions and synthesizes
the blank-start prefix. Neither a warm start nor an off-tape seed
is part of the machine.

## What is checked

* `Z2Divide86Bridge.chart` checks sizes, holes, ordinary moves and the
  unique mark. `closure` checks the complete two-ray simulation on
  enabled cases, including physical writes, movements, marks,
  successor roles, preserved half-tape languages and disjointness
  from the extra initializer.
* `Z2Divide86Suffix.dividerThenX` proves the all-offset suffix guard.
  Every divider there is painted 8 and followed by X painted 1. No
  unrelated LAST (logical 5, potentially the same physical color
  as X) is admitted there. No such condition is imposed on the body.
* `Z2Divide86Final.coldA`, `coldB`, `seam` establish reachability
  of the true typed cut. Logical tick 83, q111, head 1, word 7719 at
  −1..2 corresponds to paid tick 19, q2, head 1, word 7737. The
  exterior is all zero on both tapes and neither has emitted a mark.
* `shared` and `aligned` prove matching heads and emitted words at
  every subsequent 83+n / 19+n. `exactNursery` proves the iff for
  the initializer. `recurrenceAndPaid` inherits the previous logical
  recurrence, proving infinitely many PRE0 events and a defined action
  at every blank-start tick. It is not a new ordinal calibration or
  proof of nonderivability in any named object theory.

The independent native replay checks 5,317,668 moves, both whole-tape
seals (19→83 and 71→135), all 86 physical and all 114 active logical
slots, and visible PRE0 events at ticks 21 and 1479 in q6 at −1. Two
cold and five divider/dispatch negative controls check missing and
audible nursery, invalid suffix options, a spurious LAST, and missing
or incorrect paired readers. Finite replay is not used to infer
recurrence.

