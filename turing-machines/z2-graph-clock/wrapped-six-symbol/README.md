# A six-symbol Z₂ graph-clock beeper on a wrapped tape

**Mira Cult**

This blank-start beeper has **32 working states, six tape symbols, and
139 defined arms**. Its tape is `ℤ × (ℤ/2ℤ)`: one unbounded line with two
lanes. It has one head. Each instruction moves one cell along the line
or toggles the lane. The second lane holds a real tape mark; no tape
cells are preloaded and no instruction gets a free move.

[![Full transition table](packed32-2.svg)](packed32-2.svg)

The [literal machine](packed32-2.rktd) and [normalized names and rows](packed32-2.json)
use dense wire identifiers. The wire starts in state **19**, at **(0,0)**,
on an all-zero tape. The unique marked transition is state **15** reading
ink **1** (raw q36 reading raw ink 1). It writes blank, moves right, and
enters wire state **12**. The observer emits **PRE0** on this transition
before moving. In the rendering, display state 0 is the start; the table
and legend number states and symbols consecutively and map them back to
the original names. U and D both toggle the two-lane coordinate. A dash
is an undefined arm.

## What the second lane buys

The [ordinary-tape graph clock](../README.md) has separate, lower-arm
tables. This one trades more arms and a wrapped dimension for a six-symbol
alphabet. The upper cell distinguishes raw logical ink 32 from ordinary
raw ink 2. Both write 2 on the floor; only raw 32 puts a 1 above it.
Every other logical ink is stored on the floor with a blank cell above.

The [exact one-line source](parent114.raw) has 114 arms and seven symbols.
At a source-step boundary, the wrapped head is on the floor of the source
column, and each column holds the two-cell encoding just described. A
direct arm has the corresponding horizontal action. An arm that needs to
inspect or change the tag pays for an up move, a tag test and write followed
by a down move, and the final floor write and horizontal move. It touches
only one column, leaves that column in the exact encoding of the logical
write, and arrives in the encoded successor with the same event word. The
literal PRE0 arm is a direct horizontal action. The generator checks
these cases for every defined source arm against the exact packed output.

The encoding sends the source blank tape to the physical blank tape.
Composition of the column cases therefore gives an increasing sequence of
physical step boundaries for every step of the paid source trajectory.
Each interval is fully paid and the only marks in it are exactly its
source marks. This transports blank-start recurrence of the same Z₂
graph clock, with changed ticks, rather than giving a new ordinal
calibration. The statement is about the admitted source run, not every
arbitrary prepared tape: some old undefined entries acquire a first
physical move. The [lookup ledger](holes32-2.log) records them.

The all-time transport and blank recurrence of this exact table were
checked in Lean. This public package provides the machine, the written
transport argument and the replayable native checks, not the entire Lean
dependency tree. The [family research writeup](../RESEARCH.md) gives the
graph-clock calibration and distinguishes recurrence from a blank-tape
nonhalting claim. The finite checks below are not a proof of recurrence.

## Reproduce the table and the finite checks

From this directory with Racket 8.17 and Python 3:

```sh
sha256sum -c SHA256SUMS
racket export.rkt parent114.raw 32 2 rebuilt
cmp rebuilt.rktd packed32-2.rktd
cmp rebuilt.json packed32-2.json
racket audit-holes.rkt parent114.raw 2 | cmp - holes32-2.log
racket native.rkt parent114.raw packed 32 2 | cmp - native-packed32-2.log
python3 render.py ../../scripts/render_atlas.py
sha256sum -c SHA256SUMS
```

The frozen [native receipt](native-packed32-2.log) compares the full
encoded head, tape, and control on the blank prefix and on genuine and
translated H4 fixtures. The blank comparison reaches **8,373,011 logical
steps** and **21,418,131 physical steps**. Its first two marks have
zero-based pre-move times **397** and **3,635**. Fixture replays test
implementation; they are not extra entry conditions on the blank run.
