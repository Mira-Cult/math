# Rebuild the compact graph-clock beepers

## Choose a chart

The [82-arm 9×10 chart](../ordinary-9x10/README.md) and
[81-arm 10×10 chart](../ordinary-10x10/README.md) share the same verified
direct-stock clock and 152 dependency units. Choose 82 (the default) or
81 as the second argument to the build. The 81-arm chart’s exact
statement is `Z2Entry81Final.recurrenceAndPaid`; its paid startup and
proof are described in [the 81-arm writeup](../ordinary-10x10/PROOF.md).
The [83-arm 10×9 chart](../ordinary-10x9/README.md) uses those same dependencies and includes three startup-only arms. Select profile 83 to check `Z2NineInk83Final.recurrenceAndPaid`; see its [written proof](../ordinary-10x9/PROOF.md) for the exact seam.

The [92-arm 12×8 chart](../ordinary-12x8/README.md) is checked with profile 92. Lean verifies recurrence, the one startup-only arm, and that the two leftover cells are never revisited.

The rest of this document gives the 82-arm proof in detail.

The chart uses a single two-way infinite tape initially filled with 0,
starts in state 0 at position 0, and moves left or right at every paid step.
A transition with PRE0 emits the number zero **before** moving; an absent
transition is undefined. In particular, an absent transition is neither a
silent self-loop nor a paid halt.

**Theorem.** From blank, the chart always has a defined moving transition,
and for every natural number k it emits a (k+1)-st event, whose value is zero.

| Paid arms | Sole marked transition (read → write, move, next) | Exact Lean endpoint | Extra startup arms |
| ---: | --- | --- | --- |
| 82 | (0,7) → 7 R 8 | [Z2Orphan82Final.recurrenceAndPaid](src/Z2Orphan82Final.lean) | none |

The statement is `PRE0Recurs V ∧ ∀ n, Paid target (V.run n)`.
[Paid and PRE0Recurs](src/TMLib/Sparse.lean) refer to actual events and
actual defined keys of the stated machine. There are no outstanding growth,
scheduler or recurrence hypotheses in the final theorem. This is
an ambient Lean theorem about a deterministic, **cap-one** clock. It does
**not** derive internal unprovability in Z₂, implement arbitrary game replies,
or prove that these sizes are minimal.

## Proof

**1. A descent to the next output.** At height h start from the designated
restart matrix. Consider the walk expanding by one at each live pivot. Above
width two, an expansion is a strict change by
[NearOneStrict](src/NearOneStrict.lean). The bridge sends a tracked expansion
to a strict descent in the generated-matrix relation. Induction on
accessibility in Goucher's well-order therefore reaches width at most two
in finitely many steps; otherwise another related smaller array would
always exist. See [NearCapOneTermination.allNear](src/NearCapOneTermination.lean)
and [NearFirstFence](src/NearFirstFence.lean). Only the matrix well-order
slice is imported from the external development.

**2. Every logical step is implemented.** A graph cut records the ordered
column positions, the encoded matrix and the head at the live boundary.
Group together a finite run of terminal drops. If it ends above width two
at a live pivot, the growth lemma must produce a nonempty silent segment
ending at the cut for the one-copy expansion. The proof locates the actual
last live column and its predecessor, then
[the source schedule](src/Z2SourceScheduledProducer.lean) supplies the donor
word. [Ingress](src/Z2DirectStockIngress.lean) consumes the stock,
[the schedule](src/Z2DirectStockSchedule.lean) executes copies and credits,
and the final commit restores a canonical cut.
[CompleteGrow.grow](src/Z2DirectStockCompleteGrow.lean) proves the new
matrix encoding, boundary and all intervening moves, rather than assuming
a high-level operation takes place. This discharges the `Grow` premise of
[the epoch argument](src/Z2DirectStockConditionalEpoch.lean).

At the two-column fence the register segment emits exactly one zero and
establishes the restart for h+1. Induction on the distance to the first
fence proves a silent trace to that fence; induction on the requested
number of further epochs concatenates these traces and register segments.
Each epoch contains at least one move, so the resulting defined prefixes
are arbitrarily long. Compose with the checked logical startup. This proves
both recurrence and absence of an undefined logical step.

**3. Why the 82-arm chart can skip a round trip.** Here state numbers are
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
written at p. This is [redeemSafe](src/Z2DirectStockStock.lean).
[The stock caller](src/Z2DirectStockStockCaller.lean) proves these
conditions for actual cuts after all burns; [refund](src/Z2DirectStockRefundCaller.lean)
and the ensuing pivot turn accept the new representation. The warm leg
still has its original 8. The shorter silent program has a 29-module logical proof.

**4. How more logical roles fit onto nine states.** Pair the symbols of
the logical and issued tapes at each position. At the two equal heads,
read one infinite ray starting at the head in the current direction and
the opposite ray starting one cell behind. A role gives the two machine
states, a direction and a finite grammar state for each ray. Acceptance
means that *every* cell of that infinite ray follows its grammar; it is
not a finite window. For instance, inside the designated right suffix,
a divider is painted 8 and forces the next pair to be (X,1). A LAST,
even one using physical ink 1, is forbidden there. The statement holds
at every offset, not on arbitrary body tape:
[dividerThenX](src/Z2Orphan82Suffix.lean).

For each role and accepted leading pair with a defined logical arm, the
finite [closure check](src/Z2Orphan82Bridge.lean) exhibits a defined
physical arm with identical move and event, forbids the startup-only key,
and supplies the next role. A straight move pops the active ray and
pushes the written pair on the other; a reversal swaps their roles.
The grammar inclusion and push conditions suffice to re-establish
acceptance of the entire two rays. This is the generic
[forward lemma](src/Z2RegularTransport.lean). A missing logical arm
imposes no such condition; step 2 proves why this case is never used.

**5. Starting the machine without an extra arm.** The internal program
after 83 silent moves is in role 111, head 1, with 7719 on −1…2, blank
elsewhere. The physical program after **31** silent moves is in state 2,
head 3, with 7327739 on −2…4, blank elsewhere. Translating the logical
configuration by two cells aligns the heads and aligns 7719 with 7739.
But this is not whole-tape equality: physical cells −2, −1, 0 still
contain 732.

The base-ray grammar alone accepts the three extra pairs (0,7), (0,3)
and (0,2). This is safe because every logical role reading from the base
ray has **no paid arm on zero**. In fact
[zeroCheck and noDirtyRead](src/Z2Orphan82Bridge.lean) prove the stronger
local statement: any paid logical read of zero in a matched pair must
see physical zero. The three pairs therefore can occur behind the active
region but cannot be read. To see this inductively, if position x
contains a logical zero and a physical nonzero, the heads cannot be at x.
Both steps then write elsewhere, preserving the disagreement. This
proves [isolated and dormantCells](src/Z2Orphan82Final.lean) for all
later times. Because the head starts at 3 at the seam and moves at most
one cell per step, it stays **strictly positive** thereafter. This is
`rightOfPadding`. The argument makes no assumption about the first 31
positions of the running head, and does not discard tape by fiat.

**6. Transfer of all outputs.** The exact `seam` and the generic forward
lemma inductively match each logical tick 83+n with physical tick 31+n.
Both full event words agree at those cuts, and the physical head is
exactly two cells to the right of the logical head. The silent prefix
cannot contain an output, so every logical event is transported. The
initial silent run ends live, and every matched pair remains live:
for this moving semantics an earlier halt or undefined step could never
have recovered a live state. This proves the stated recurrence and
paidness. All 82 transitions are part of the regular program, including
those used for the blank startup.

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
bash check.sh /path/to/z2_eq_bm4 82  # or 81, 83, or 92
```

Run the last line from this directory. Set `LEAN_RC1` for an explicit
Lean executable. The verifier checks source digests, starts in a fresh
output directory, uses external package artifacts only from that
checkout's `.lake/packages`, and rebuilds the 23 upstream BM4 modules
and 156 local modules from source. No prior machine or BM4 objects are
used. It uses `--trust=0 -DwarningAsError=true`; three weak tactic-style
linter options are disabled only on the units in `legacy-style.order`.
The final theorems report only `propext`, `Classical.choice`, and
`Quot.sound`. The Wire module serializes the actual Lean table, and the verifier
checks the resulting raw bytes against the expected digest.

The order file is an explicit import closure: 123 common local units,
29 direct-stock units and four chart/transport units. External BM4 and mathlib
source is not vendored. The shared matrix bridge is the stated
well-order slice, not an assertion that this build checks the entire
external ordinal comparison or every ancillary development.

For an optional independent finite replay, set `CHECK_NATIVE=1` when
running `check.sh` with Racket available. This extra check executes the
two tables serialized from Lean, not a separate model. In 5,317,668
physical steps it exercises all 82 paid rows and all 196 internal rows
(including the internal startup), with PRE0 at physical ticks 33 and
1301. It compares against an erased-padding twin after the seam. Four
negative controls alter an active cell, reverse the marked move into
padding, suppress the event without changing the tape, or remove the
initial paid arm. None of these finite comparisons replaces the proof.

### 100-arm, seven-symbol chart

Use `bash check.sh /path/to/z2_eq_bm4 100` (optionally `CHECK_NATIVE=1`). See the [written proof](../ordinary-15x7/PROOF.md) for its 23-move startup and all-time transport.

### 95-arm, seven-symbol chart

Use `bash check.sh /path/to/z2_eq_bm4 95` (optionally `CHECK_NATIVE=1`). See the [written proof](../ordinary-14x7/PROOF.md) for its exact startup and all-time transport.

### 116-arm, six-symbol chart

Use `bash check.sh /path/to/z2_eq_bm4 116` (optionally `CHECK_NATIVE=1`). The [written proof](../ordinary-20x6/PROOF.md) explains the clean startup and the credit-only ray projection.

### 107-arm, six-symbol chart

Use `bash check.sh /path/to/z2_eq_bm4 107` (optionally `CHECK_NATIVE=1`). The [written proof](../ordinary-19x6/PROOF.md) explains the startup and credit-ray projection.

### 161-arm, five-symbol chart

Run `bash check.sh /path/to/z2_eq_bm4 161` (optionally `CHECK_NATIVE=1`). The [written proof](../ordinary-34x5/PROOF.md) explains the guarded transport, blank seam, and excluded silent rays.

### Two-cell lowering to two, three and four symbols

Select profile 152 for [51×3](../ordinary-51x3/PROOF.md), 162 for [41×4](../ordinary-41x4/PROOF.md), or 275 for [138×2](../ordinary-138x2/PROOF.md). They share the machine-independent two-cell transport proof in [Z2TwoCells](src/Z2TwoCells.lean). Profile 275 applies it twice. With `CHECK_NATIVE=1`, each profile checks the exact source and output wires locally and replays from blank.

Additional compact layouts use profile 149 for [50×3](../ordinary-50x3/PROOF.md), profile 148 for [38×4](../ordinary-38x4/PROOF.md). The same local checks verify every defined source arm, including the entire blank startup. These are distinct dimensions, not replacements.

Select profile 257 for the [129×2 chart](../ordinary-129x2/PROOF.md). Its intermediate [51×3/150](src/Z2Pair51x3_150.lean) is distinct from the 152-arm source of profile 275. The chained theorem relates both complete tape encodings to the 83-arm clock. This profile checks all three serialized tables.

Select profile 250 for the [126×2 chart](../ordinary-126x2/PROOF.md).
This proof aligns the four-bit update directly to the 10×9/83 source.
[ClearCross](src/Z2ClearCross.lean) checks that every step outside the
current block preserves both possible digits and has identical silent
control flow. The earlier binary profiles 257 and 275 remain separate.

Select profile 238 for the [120×2 chart](../ordinary-120x2/PROOF.md).
It reuses the 250 profile's [four-digit frame](src/Z2ClearCross.lean)
but checks a different chart and new macro durations directly from the
10×9/83 theorem. Profiles 250, 257 and 275 remain independent options.

### Direct three-bit binary clocks

Select profile 200-101 for the [101×2 clock](../ordinary-101x2/PROOF.md),
198 for the [100×2 clock](../ordinary-100x2/PROOF.md), or
197 for the [99×2 clock](../ordinary-99x2/PROOF.md).
The three clocks have 200, 198 and 197 paid keys, respectively.
Each profile imports the 12×8/92 source recurrence directly and
uses [Z2BinaryBlock](src/Z2BinaryBlock.lean) to preserve every step on
a width-three block. Neither profile assumes an intermediate machine
or the other binary chart. The earlier binary shapes stay separate.
