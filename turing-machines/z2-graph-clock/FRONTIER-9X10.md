# Shared proof for the 9×10 beepers

The two releases use an ordinary head on an unbounded tape, with one marked
transition. They have separate literal tables and separate blank-start
certificates. The 83-arm chart is smaller on arms at the same state and
symbol counts. The 86-arm chart is retained because its logical program
has the earlier timing.

## Shared argument for recurrence

The common source is the deterministic fixed-copy-one BM4 near-seed
clock described in the [research writeup](RESEARCH.md). At each positive
height, the graph rule preserves the two protected root columns. The
near-seed termination input reaches the first width-two cut. To realize
that finite source path, skip only parentless terminal drops, then use
the paid graph growth block for each positive move. Growth retains an
exact representation of the resulting graph and emits no mark. At the
width-two cut the checked stock block emits one mark and installs the
next height. Induction on the remaining source moves reaches each fence;
induction on the number of fences gives arbitrarily many marks in paid
finite prefixes. The refinement also accounts for every transition of
the infinite blank run. It does not assert all-play termination for an
arbitrary infinitely branching scheduler.

Both charts use the same finite ribbon proof rule. A role names a logical
control, a physical control, arrival direction and the grammar types on
both sides of the head. After a read, remove its front edge; reversal
exchanges the exposed and retained ray types. The new write must prepend
a valid edge to the retained ray, and the exposed ray must be admitted
by the successor's front type. This preserves the tape relation even
outside a tested prefix. In each chart the hot closure and the exact
blank-to-typed seam are proved separately. Induction from the seam gives
agreement on all emitted marks for that chart's matching logical
program, not equality of ticks between the 83- and 86-arm machines.

The 83-arm program changes the stock proof before applying that rule.
Its burn-only and refund-only scans distinguish operations that previously
shared a pivot marker. The reservation can therefore be erased directly;
the new graph-to-physical proofs establish that doing so returns to the
same canonical source boundary. See the [83-arm proof](ordinary-83-9x10/PROOF.md)
and the [86-arm proof](ordinary-86-9x10/PROOF.md).

## Separate object-theory claim

The checked theorems here establish literal recurrence in Lean. They do
not assert that the recurrence sentence is unprovable in Z₂. A reusable
proof of the latter would combine one reference nonprovability theorem
with a derivation, checked inside Z₂ for each exact table, that recurrence
for the table implies recurrence for the reference. The two statements
cannot be interchanged merely because Lean proves matching finite traces
or matching marks in the standard model.
