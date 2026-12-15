# Compact beepers for full second-order arithmetic

**Mira Cult**

The charts below start from blank tape. Each row is a different
machine shape; none is claimed minimal. The arm counts include every
defined transition, including paid startup. Blank counts as a symbol.

| States | Symbols | Arms | Tape | Exact chart | Proof status |
|---:|---:|---:|---|---|---|
| 9 | 10 | 82 | Ordinary line | [9×10](ordinary-9x10/README.md) | Lean: recurrence and defined execution |
| 10 | 9 | 83 | Ordinary line | [10×9](ordinary-10x9/README.md) | Lean: recurrence and defined execution |
| 10 | 10 | 81 | Ordinary line | [10×10](ordinary-10x10/README.md) | Lean: recurrence and defined execution |
| 12 | 8 | 92 | Ordinary line | [12×8](ordinary-12x8/README.md) | Lean: recurrence and defined execution |
| 15 | 7 | 100 | Ordinary line | [15×7](ordinary-15x7/README.md) | Lean: recurrence and defined execution |
| 14 | 7 | 95 | Ordinary line | [14×7](ordinary-14x7/README.md) | Lean: recurrence and defined execution |
| 20 | 6 | 116 | Ordinary line | [20×6](ordinary-20x6/README.md) | Lean: recurrence and defined execution |
| 19 | 6 | 107 | Ordinary line | [19×6](ordinary-19x6/README.md) | Lean: recurrence and defined execution |
| 34 | 5 | 161 | Ordinary line | [34×5](ordinary-34x5/README.md) | Lean: recurrence and defined execution |
| 51 | 3 | 152 | Ordinary line | [51×3](ordinary-51x3/README.md) | Lean: recurrence and defined execution |
| 41 | 4 | 162 | Ordinary line | [41×4](ordinary-41x4/README.md) | Lean: recurrence and defined execution |
| 50 | 3 | 149 | Ordinary line | [50×3](ordinary-50x3/README.md) | Lean: recurrence and defined execution |
| 38 | 4 | 148 | Ordinary line | [38×4](ordinary-38x4/README.md) | Lean: recurrence and defined execution |
| 99 | 2 | 197 | Ordinary line | [99×2](ordinary-99x2/README.md) | Lean: recurrence and defined execution |
| 100 | 2 | 198 | Ordinary line | [100×2](ordinary-100x2/README.md) | Lean: recurrence and defined execution |
| 101 | 2 | 200 | Ordinary line | [101×2](ordinary-101x2/README.md) | Lean: recurrence and defined execution |
| 120 | 2 | 238 | Ordinary line | [120×2](ordinary-120x2/README.md) | Lean: recurrence and defined execution |
| 126 | 2 | 250 | Ordinary line | [126×2](ordinary-126x2/README.md) | Lean: recurrence and defined execution |
| 129 | 2 | 257 | Ordinary line | [129×2](ordinary-129x2/README.md) | Lean: recurrence and defined execution |
| 138 | 2 | 275 | Ordinary line | [138×2](ordinary-138x2/README.md) | Lean: recurrence and defined execution |
| 18 | 12 | 94 | Ordinary line | [94-arm table](machines/z2-prelude-ink-share94-12.raw) | Written: Z₂ separation and Z₃ upper bound |
| 23 | 7 | 114 | Ordinary line | [23×7](ordinary-114/README.md) | Lean: recurrence and defined execution |
| 18 | 13 | 93 | Ordinary line | [93-arm table](machines/z2-prelude-ink-share93-13.raw) | Written: Z₂ separation and Z₃ upper bound |
| 32 | 6 | 139 | Wrapped two-lane tape | [32×6](wrapped-six-symbol/README.md) | Written refinement and finite replay |

The written Z₂ separation below applies to the exact 93- and 94-arm
charts. Do not read it as a Lean nonprovability proof for the compact
variants: their exact Z₂ nonprovability remains open.

## Original ordinary-tape charts: 93 and 94 arms

An ordinary deterministic, one-tape machine with **93 defined arms,
18 working states, and 13 tape symbols** emits infinitely many marked
transition events from a blank tape. A companion uses **94 arms, 18
states, and 12 symbols**. The written proof compares both machines with
the same deterministic BM4 clock. Full second-order arithmetic without
Choice, Z₂, does not prove the recurrence; standard-model soundness
rules out a proof of its negation. The written upper bound is full
third-order arithmetic Z₃.

| Defined arms | Working states | Tape symbols | Product | Exact table |
|---:|---:|---:|---:|---|
| **93** | 18 | 13 | 234 | [93-arm table](machines/z2-prelude-ink-share93-13.raw) |
| 94 | 18 | **12** | 216 | [94-arm table](machines/z2-prelude-ink-share94-12.raw) |

These are checked size tradeoffs, not minima. Blank is included among the
tape symbols. The tape is an ordinary unbounded line in both directions.
There is no prepared tape, wrapped geometry, free ROM, or state-entry
beep. This is a recurrence assertion, not ordinary nonhalting
independence or a claim about all legal plays of an unrestricted game.

[![Standard transition atlas preview for the 93-arm Z₂ beeper](../atlas/z2-clock93-13-preview.svg)](../atlas/z2-clock93-13.svg)

[![Standard transition atlas preview for the 94-arm Z₂ beeper](../atlas/z2-clock94-12-preview.svg)](../atlas/z2-clock94-12.svg)

The figures use the repository's [standard renderer](../scripts/render_atlas.py).
State rows and tape-symbol columns use consecutive display numbers.
Display state **0** is the start and **1** carries the marked transition,
in both the preview and full table. The footer maps display numbers back
to literal source IDs. Gray dashes are undefined
entries, not extra instructions. In the exact files the start is **q22**,
head **0**, blank symbol **0**. The only marked transition is **q25 on
raw symbol 6**: preserve 6, move right, enter q0, and emit PRE0. The first
two paid marks are at steps **172** and **1634** (pre-move times **171**
and **1633**).

- [Research writeup and proof map](RESEARCH.md)
- [Literal source format, provenance and exact replay](VERIFY.md)
- [93-arm caller proof](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-caller-refinement-pra.md)
- [94-arm transport](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-to94-pra-transport.md)

**Verification scope.** The machine-to-clock and theory separations
are written proofs. The stock near-seed route, the first-width-two
source rule, and selected exact physical legs have also been checked
in Lean; the full compact table theorem and theory separation are not
claimed as a single Lean certificate. Finite machine replays check
implementation and would not on their own prove recurrence.


## Ordinary tape: nine states and ten symbols

The [82-arm beeper](ordinary-9x10/README.md) has nine working states
and ten tape symbols. Lean checks its exact blank-start recurrence and
proves that every executed instruction is defined. Its exact Z₂
nonprovability proof is in progress.

[Written proof and Lean build](lean-9x10/README.md)

[![Standard atlas preview for the 82-arm beeper](../atlas/z2-clock9x10-preview.svg)](../atlas/z2-clock9x10.svg)

## Ordinary tape: ten states and ten symbols

The [81-arm ordinary beeper](ordinary-10x10/README.md) has 10 working
states and 10 symbols. Its blank-start recurrence and paid execution pass
Lean kernel checking. The package includes a written refinement, exact
tables, and the standard atlas. Z₂ nonprovability for this exact chart
is a separate open formalization, not a claim of this release.

[![Standard transition atlas preview for the 10-state beeper](../atlas/z2-clock10x10-preview.svg)](../atlas/z2-clock10x10.svg)

## Ordinary tape: ten states and nine symbols

The [83-arm beeper](ordinary-10x9/README.md) trades arms for one fewer tape symbol. Lean checks the exact blank-start recurrence and defined execution. It pays for its entire 17-step startup, including three startup-only transitions.

[![Standard atlas preview for the nine-symbol beeper](../atlas/z2-clock10x9-preview.svg)](../atlas/z2-clock10x9.svg)

## Ordinary tape: twelve states and eight symbols

The [92-arm beeper](ordinary-12x8/README.md) keeps only eight symbols. Lean checks the exact blank-start recurrence and proves the two leftover startup cells are permanently out of reach.

[![Standard atlas preview for the eight-symbol beeper](../atlas/z2-clock12x8-preview.svg)](../atlas/z2-clock12x8.svg)

## Ordinary tape: seven symbols

The [95-arm 14×7 beeper](ordinary-14x7/README.md) improves both state and arm count at seven symbols. Its 64 paid startup moves include one arm not used by the continuing clock. Lean checks recurrence and defined execution; exact Z₂ nonprovability remains open.

[![Standard transition table preview](../atlas/z2-clock14x7-preview.svg)](../atlas/z2-clock14x7.svg)

The [100-arm 15×7 variant](ordinary-15x7/README.md) uses only 15 states. The first 23 steps use only arms shared with the ongoing clock. Lean checks its exact recurrence and defined execution; Z₂ nonprovability for this chart remains open.

[![Standard transition table preview](../atlas/z2-clock15x7-preview.svg)](../atlas/z2-clock15x7.svg)

The [114-arm ordinary beeper](ordinary-114/README.md) has 23 working states and seven symbols. The package includes the exact table, standard rendering, and a written proof of the machine refinement. Lean checks blank-start recurrence and paid execution; the exact chart's Lean proof of Z₂ nonprovability remains open.

## Ordinary tape: six symbols

The [107-arm 19×6 chart](ordinary-19x6/README.md) reduces the six-symbol ordinary-tape construction by one state and nine arms. Lean checks its exact blank-start recurrence and defined execution.

[![Standard transition table preview](../atlas/z2-clock19x6-preview.svg)](../atlas/z2-clock19x6.svg)

The [116-arm 20×6 chart](ordinary-20x6/README.md) keeps one ordinary, unwrapped tape. Lean checks its exact blank-start recurrence and defined execution; Z₂ nonprovability remains open.

[![Standard transition table preview](../atlas/z2-clock20x6-preview.svg)](../atlas/z2-clock20x6.svg)

## Wrapped tape: six symbols

The [32-state wrapped beeper](wrapped-six-symbol/README.md) has **139 defined arms and six tape symbols** on an infinite two-lane tape. It starts blank and marks one transition. The package includes the exact table, a standard rendering, a written transport argument and reproducible replays. It is a separate geometry, not a replacement for the ordinary-tape charts above.

The [161-arm 34×5 chart](ordinary-34x5/README.md) trades more states for a five-symbol alphabet. Lean checks recurrence and defined execution; the result does not claim minimality or exact Z₂ nonprovability.

The two-cell compiler gives [41×4](ordinary-41x4/README.md), [51×3](ordinary-51x3/README.md), [138×2](ordinary-138x2/README.md), and [129×2](ordinary-129x2/README.md) variants. A direct four-cell lowering yields [126×2](ordinary-126x2/README.md) without relying on an intermediate chart. Retiming those blocks yields [120×2](ordinary-120x2/README.md). A direct three-bit lowering of the 12×8 source gives [101×2](ordinary-101x2/README.md) and [100×2](ordinary-100x2/README.md), with 200 and 198 arms, respectively. The [99×2](ordinary-99x2/README.md) chart adds a decoder revisit before completing two prefixes, bringing the total to 197 arms and one fewer state. They use less tape alphabet, without a claim of fewer states than the higher-alphabet charts.
