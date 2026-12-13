# Proof outline for the 82-arm beeper

## The source clock

The machine implements the deterministic fixed-copy-one BM4 near-seed clock
described in the [family research writeup](../RESEARCH.md). Each graph move
preserves two protected root columns. The termination input applies up to
the first width-two cut at each positive height. When realizing that path,
the logical machine skips only parentless right-edge drops, runs a paid
silent growth block for a positive move, and installs the next height
with one mark at the fence. Its stock program uses separate burn and refund
scans, so it can erase the final reservation in one step without a return
trip. The local growth and fence proofs compose by induction on the
remaining source path. Iterating the fence construction gives arbitrarily
long marked prefixes, with a defined step everywhere on the blank run.
The exact source proofs are in the [shared Lean replay](../lean-9x10/README.md).

## How the startup arm disappears

The entire physical table is the hot program. Choosing a different start
control lets it build its own working tape without a separate nursery arm.
The state names are permuted so the blank start still uses state 0. At
physical tick 31 the machine is in state 2, head 3. Its nonzero cells,
from −2 through 4, are `7327739`. No mark has occurred. The right-hand
part `7739` represents the logical tape at logical tick 83, shifted
two cells right. The three cells at positions −2, −1, and 0 are leftover
from the real blank-start run, not a supplied seed or free tape contents.

The proof uses a finite two-ray grammar. Its control roles specify the
logical and physical states, arrival direction, and the two ray types.
After a read removes the front edge, reversing direction exchanges
the exposed and retained types. The new write prepends a valid edge
to the retained ray, and the successor's front type admits the exposed
ray. Unlike a clean-start certificate, the exterior type can relate a
logical blank to each of the three nonzero leftover inks. The paid-case
check excludes ever reading one of those disagreements. Induction from
the real seam therefore preserves the unused cells and relates every
later paid step to the matching logical step.

In Lean, `Z2Orphan82Bridge` checks the literal paid cases and the guard
against reading a dirty exterior cell. `Z2Orphan82Suffix` checks the
all-offset divider guard. In `Z2Orphan82Final`, the exact cold seam and
the forward induction establish `aligned`, `dormantCells` and
`recurrenceAndPaid`. For every suffix length, marks match those of the
logical run at the offset; the three exterior cells stay untouched.
This transfers the source recurrence and paid definedness. It is not
a claim that arbitrary prepared tapes are safe or that finite replay
establishes recurrence.

## Provability scope

The verified theorem proves actual recurrence of this literal machine.
A separate, reusable independence argument would also need a derivation
inside Z₂ taking this recurrence to the chosen reference recurrence,
and a checked nonprovability theorem for that reference. Neither follows
from agreement of the standard-model runs alone.
