# Written proof of recurrence for the 97-arm table

## Statement and conventions

Let (M) be the exact [paid table](palette97.raw), with initial state,
head and blank ink 0. Let (L) be the exact [logical reference table](logical-reference.raw),
also started at logical state, head and blank 0. A step reads the
current ink, uses a defined table entry, writes, emits its optional
mark, and moves by one cell. A prefix of length (t) counts events
on transitions at times strictly less than (t).
We show that every step of (M) is paid and that for each (m) a finite
prefix contains at least (m) marks.

## The inherited graph-clock result

The numerical rule and first-width-two termination input are the same
[fixed-copy-one BM4 near-seed clock](../RESEARCH.md), not unrestricted
Fan & Replay. At height (H>0), the restart begins at
((0^H,1^H,(2, 0, …, 0))). The two left columns are kept.
The first width-two cut, when it is reached by the deterministic source
rule, contains the protected pair ((0^H,1^H)). The written numerical
termination argument is in the family [research writeup](../RESEARCH.md).
Only this finite fence, not executing the final stock tail, is needed.

Here are the inherited paid logical refinement obligations, with their
checked instantiations for this exact (L). They are not assumptions
about how arbitrary prepared tapes run.

| Input cut | Paid logical path | Output cut and observer |
| --- | --- | --- |
| Blank | The fixed boot/warm path installs the first stock | Canonical restart at height 2, with exactly one mark |
| Canonical cut above the fence, after parentless drops | Locate the actual last live donor, count and authenticate the owners, perform the copy, then clear temporary paint | Canonical encoding of the exact next BM4 matrix, no mark |
| First width-two source cut | Find its last live rod and owning root header, clean the tail, emit the mark and install the next stock | Canonical restart at height (H+1), exactly one mark |

The numerical cut relation retains the represented matrix and its initial
roots; a tape word by itself is not taken to determine the pivot.
In the non-warm block, the ingress identifies the last live rod,
the finite donor schedule copies from the retained predecessor, and its
credit invariant pays for every temporary rod and header write.
Commit restores the left data and right boundary; removed trailing Xs
are absent parents, not dropped interior cells. In the fence block
the cleanup, warm turn and stock install compose to
(2r^2+21r+s+54) paid moves on the admitted tape with (r) rods and tail
length (s), with output word ([0]). The stock is on the same tape.
These are the specialized logical instances of the family's
[local physical argument](../RESEARCH.md#2-what-the-table-pays-for).
The two additional scan owners distinguish cleanup from refund and
stock redemption from restoration. The restoration turn leaves the
header unchanged and restores the following first stamp directly;
the boundary and marked word, not the old intermediate ticks, are carried
over. The exact inherited proofs are the independently checked
`Z2Split20CompleteGrow.growAll`,
`Z2Split20Restart.fenceToNext`, and
`Z2Split20ConditionalFinal.traces`.

For clarity, the logical induction is as follows. Use strong induction
on the remaining finite source steps to the first fence. Split at the
first cut: either parentless drops already expose the fence, or they are
followed by one positive, silent growth block. In the latter case the
resulting canonical cut has strictly fewer source steps remaining.
At a fence, take the checked one-mark registration block and restart
one height higher. Induction on the number of epochs now constructs
an arbitrarily long finite word of PRE0s, all on paid running prefixes.
This is the inherited `exactPrefix` theorem for (L); the proof also
checks that every time on its blank run is paid.

## The finite representation certificate

The [profile](profile.rktd) contains the 114 recurring logical rows,
12 grammar types (74 edges), the 35 control roles, and the expected
96-arm hot output. Each role is a tuple (($q,Q,d,F,B$)): logical control
(q), issued control (Q), direction (d), and two grammar types. The
front ray starts at the head in direction (d); the back ray starts
one cell away in the opposite direction. An edge ((a,A,K)) relates the
next logical and physical symbols and selects the suffix type (K).
A pair of infinite rays is related when each has a path through its
grammar. This is a relation on the entire tapes. It is not a prefix
agreement assumption.

Consider a related configuration with front edge ((a,A,K)) and paid
logical arm ((q,a) → (w,d',q',p)). Pop the front edge. If the
machine keeps moving in direction (d), the exposed and retained
types are (K,B); if it reverses, they are (B,K). The old head cell
becomes the first cell of the new back ray. To prove the next pair
related, it is sufficient to find a role for (q') arriving in direction
(d') whose front type includes every edge of the exposed type, and
whose back type has a write edge ((w,W,	ext{retained})). Then the
logical and physical front paths continue unchanged, and the new back
path is obtained by prepending that write edge. The corresponding
issued action must be ((Q,A) → (W,d',Q',p)).

The finite [projection verifier](verify-profile.rkt) enumerates each
of the 193 cases of this rule. It checks that the resulting physical
action is unique, that roles sharing a physical read agree on write,
signed move, successor and mark, and that all 114 recurring logical
rows are covered. Their union has 96 arms, with no default for an
undefined read. This check is a finite proof certificate for the local
rule above. It does not infer liveness from finite visitation. The
all-time source result supplies a defined logical step on every
actual related configuration. The Lean checks of this argument are
`Z2RegularTransport.forward` and
`Z2Split20x97Bridge.closure`.

## Blank entry and induction

Literal replay proves both pre-seam words are empty. At logical tick 83,
(L) is in role 111 at position 1, with symbols ([7,7,1,9]) in cells
(-1,0,1,2), blank elsewhere. At physical tick 27, (M) is in state 1,
also at position 1, with ([9,9,6,2]) in those cells, blank elsewhere.
The declared role is ((111,1,L,0,7)), where (L) in this tuple denotes
leftward arrival. Reading front in the order (1,0,-1,-2,ldots) gives
the paired symbols ((1,6),(7,9),(7,9),(0,0),ldots), all allowed in
type 0 with suffix type 0. On the back, ((9,2)) leads from type 7 into
the blank self-loop at type 8. Thus the two actual configurations are
related. The single additional arm, ((3,0) → (4,L,0)), is used at
tick 7. It is silent, and never used after the seam, since it is absent
from every hot physical action required by the invariant. A false mark
on this row can preserve the seam tape while changing the observed word;
the verifier does not collapse those runs.

Induct on (n). The above local rule applied to each paid step of (L)
keeps configurations related at times (83+n) and (27+n), keeps the
heads equal, and appends the identical event to both complete prefixes.
The start of the induction is the exact silent seam, so no events are
lost or gained at entry. This is the written proof of
`Z2Split20x97Final.shared` and `aligned`. Since (L) has finite running
prefixes with arbitrarily many marks, the corresponding (M) prefixes
do too. Every (M) step is either before the checked seam or is one of
the defined steps given by induction. This proves recurrence and
paid execution from blank.

The argument uses a checked inherited logical recurrence, not an
inference from the machine's first two marks. It is a proof of the
truth of the machine's recurrence. It does not itself certify a
derivation about recurrence *within* Z₂, or show that Z₂ fails to
prove the arithmetic sentence for this specific table.
