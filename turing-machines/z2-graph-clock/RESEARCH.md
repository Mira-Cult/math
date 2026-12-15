# Research writeup: a paid near-seed clock in 93 defined arms

The point is to make the machine implement a small rewrite system rather
than enumerate derivations. Its arithmetic sentence $\operatorname{Rec}(M)$
says that for every $k$ some finite prefix of the blank run contains
at least $k$ occurrences of the marked transition. The mark announces
successful completion of the current scheduled height; it is not input
and does not affect the mathematical interpretation of silence.

## 1. Stock matrix dynamics and the near seeds

Use the exact [BM4 reference rules](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/Foundation/BMS/Reference.lean)
and always choose copy count one. Height $H$ starts at
$(0^H,1^H,(2,0,\ldots,0))$, written `##XR^H#XRX` in the parent-gap
encoding. The initial three-column graph is *sparse*. At $H=2$
the first successor is `##XRR#XXRR`; the dense seed instead gives
`##XRR#XRXR`. No identity of dense and sparse trajectories is used.

The first width-two matrix is exactly the protected pair
$(0^H,1^H)$. A parentless pop removes one column and a copy step
cannot cross the fence from above. The two surviving columns have a
known $H+2$-step ordinary tail, so the machine never needs to execute
that tail. The actual marked transition follows the silent physical
graph cut; it grows the stock for height $H+1$. Stocks are not
separate counters on a free tape.

## 2. What the table pays for

At a graph cut the head is at the first blank in q19. The tape records
headings, X positions, and R multiplicities. Right-trailing Xs excluded
from the physical encoding are put back only at readback. They encode
absence of a parent; they never justify removing an interior gap.
Raw tape reads alone do not uniquely identify the numeric matrix, so
the relation retains the reachable numeric witness and protects its
first two columns.

A non-warm leg erases a suffix, counts the stock, chooses the pivot,
copies the filtered donor, and repays every temporary annotation.
Its source interpretation is zero or more parentless pops followed by
one actual copy, not necessarily a single source instruction. The
proof of [caller closure](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-caller-refinement-pra.md)
explains the strict-donor credit count and why an omitted insertion
affects only the implicit right tail. The six local proofs expand that
argument into bounded scans and exact returns:
[warm](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-warm-pra.md),
[counted stock](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-counted-stock-pra.md),
[suppression refund](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-q6-refund-pra.md),
[donor copies](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-q23-donor-pra.md),
[header and cleanup](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-header-wave-pra.md),
and [the caller composition](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-caller-refinement-pra.md).
Each uses finite positional invariants and elementary bounds; the stage
does not assume its own termination. The chronological order matters:
a completed archive preselection removes an owner of one tape symbol,
allowing two uses of a color whose live intervals are disjoint. See
[archive preselection](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/z2-preselected-archive-family.md),
[ink sharing](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/z2-prelude-ink-share.md), and
[the 94-arm transport](proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175/physical-pra/z2-prelude93-to94-pra-transport.md).

Cold startup pays 35 transitions to the first graph cut, the first
successor of the height-one near seed. It emits nothing during those
35 transitions. The warm path emits one PRE0, installs the next
height, and agrees with its true first successor. This gives the
written finite-trace transfer over a weak arithmetic base. It does
not claim all-play termination with arbitrary live replies.

## 3. The separation

**Nonprovability in ordinary Z₂.** If Z₂ proved the machine
recurs, the finite-trace transfer and protected-stock
[ghost projection](proof/enriched-copy-one-alternative/z2-cap1-near-bank-ghost-projection.md)
would give totality for the dense capped scheduler. Its
[cap-one/cap-two bridge](proof/enriched-copy-one-alternative/z2-bm4-enriched-cap1-stage-transfer.md)
gives fixed-copy-two termination on the ordinary two-column seeds.
Now define a search for the first terminating fixed-two length and
return that length plus one. A hypothetical totality proof supplies a
pure System F numerical representer. This is an external proof-to-program
step, using Girard, Lafont, and Taylor,
[*Proofs and Types*, §15.2](https://www.paultaylor.eu/stable/prot.pdf#page=131),
not a reflection schema added to the object theory.

The [cap-two proof stack](proof/fixed-copy-bm4-alternative/z2-bm4-cap2-proof-stack.md)
puts that single fixed typed program on boards large enough for its
binary numerals. The [capped bootstrap and exposure](proof/fixed-copy-bm4-alternative/z2-bm4-capped-bootstrap-and-exposure.md),
[sequential batch](proof/fixed-copy-bm4-alternative/z2-native-p-cap-two-sequential-batch.md),
and [paid Tick readback](proof/fixed-copy-bm4-alternative/z2-native-p-tick-readback.md)
bound its represented result by the target trace's length itself:
each count is tied to a distinct paid position in a finite replay, and
larger fixed-two prefix waits dominate the capped micro-choices.
The result cannot be both at most that length and exactly its successor.
The supporting [geometry](proof/references/z2-native-p-bridge-geometry-20261211.md),
[compiler](proof/references/z2-native-p-bridge-compiler-20261211.md),
and [readback](proof/references/z2-native-p-bridge-readback-20261211.md)
give the local resources; the [X/R formula](proof/fixed-copy-bm4-alternative/z2-bm4-xr-proof.md)
and [cap-two prefix lemmas](proof/fixed-copy-bm4-alternative/z2-bm4-xr-cap2.md)
specify the actual stock updates.

**Truth and upper bound.** Goucher's pinned
[generated matrix well-order](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Converse/MatrixWellOrder.lean)
gives external truth after registering each sparse near seed in the
generated domain. The written full Z₃ proof uses an internal
[rank construction](proof/enriched-copy-one-alternative/z2-bm4-211-z3-direct-paper-upper.md)
with the [near initialization](proof/enriched-copy-one-alternative/z2-cap1-one-bank-stub.md),
[uniform recognizer](proof/enriched-copy-one-alternative/z2-bm4-z3-uniform-recognizer.md),
and [least-gap argument](proof/enriched-copy-one-alternative/z2-bm4-z3-first-gap.md).
It is distinct from appealing inside Z₃ to an external equality
of order types. Truth in the standard natural numbers and standard-model
soundness of Z₂ rule out a proof of nonrecurrence. Mere syntactic
consistency is not substituted for soundness.

These arguments do not identify recurrence with an internal consistency
sentence, infer all-play termination from one strategy, or claim a threshold
for ordinary halting. The [finite-order calibration paper](../../notes/logic/arithmetic-clock-calibration/README.md)
in this release studies a different, explicitly branching observer.
