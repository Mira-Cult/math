# A 59-state Buchholz Hydra beeper

**Mira Cult**

This binary Turing machine beeps infinitely often from a blank tape.
The arithmetic sentence expressing that fact is independent of
Π¹₁-CA + BI (Π¹₁ comprehension plus bar induction), in the explicit
[second-order calculus](../../lean/l2-logic/L2Logic/Spec.lean#L178) formalized
here. Lean checks both the truth of the sentence and its two-sided independence
for the literal 59-state table.

[Exact 59-state table](machines/paired-detour59.tm) ·
[What Lean proves](#what-lean-proves) ·
[Build and verify](#build-and-verify) ·
[Shared Lean libraries](../../lean/README.md)

[Multicolor Buchholz extensions](extensions/README.md)

## The machine

The tape is two-way infinite and initially all zero. The head starts at cell 0
in state `q0`. A beep is **only** the transition taken when `q3` reads `0`:
it writes `1`, moves left, and enters `q7`. The other arm in `q3` is silent.
The table has 59 working states and a transition for every state and read
symbol. The machine never halts. The first two beeps occur at times 2 and 308,
with time 0 denoting the initial configuration and each event timed just before
its transition.

[![Preview of the literal 59-state table, highlighting the sole marked transition](../atlas/buchholz59-preview.svg)](../atlas/buchholz59.svg)

The [60-state reference table](machines/paired-context60.tm) is also verified.
It is the paired-context machine used in the simulation proof, not a claim
that either table is smallest. [Full 60-state atlas](../atlas/buchholz60.svg).

## What Lean proves

All the declarations in this list refer to the **same** literal table,
blank initialization and marked arm.

| Lean declaration | Statement |
| --- | --- |
| [`parse_pairedDetour59`](lean/BuchholzBeeper/Main.lean#L56) and [`m59_numStates`](lean/BuchholzBeeper/Main.lean#L52) | Parsing gives the named 59-state machine, start state 0, and mark `(3, false)` (read 0). |
| [`buchholz59_beeps_infinitely_often`](lean/BuchholzBeeper/Main.lean#L80) | For every natural-number time cutoff, a marked transition fires at or after that cutoff in the actual blank-tape run. |
| [`infiniteBeepingSentence59_exact`](lean/BuchholzBeeper/Main.lean#L127) | The specified arithmetic sentence has exactly that meaning in the standard natural numbers. |
| [`buchholz59_pi11_cabi_independent_infinitely_often`](lean/BuchholzBeeper/Main.lean#L250) | The formal calculus derives neither that arithmetic sentence nor its negation. |

The [endpoint module](lean/BuchholzBeeper/Main.lean) also checks formulations
using unbounded event counts and failure of eventual silence, and gives the
corresponding unprovability corollaries for PA. Independence concerns what the
object theory can derive. It is not a claim that Lean cannot prove the statement.

## Why it works

The tape encodes a finite ordered hydra. A complete battle decreases an
accessible ordinal term until the tape reaches renewal. The machine then
beeps and initializes the next battle with a taller seed. The
[simulation](lean/BuchholzBeeper/Machine59/Simulates.lean) connects those
abstract battles to every stage of the actual binary run. It handles the
conditional bare case and the three short tape detours that remove a state
from the reference table, rather than assuming that the shorter table is a
static relabeling.

A hypothetical Π¹₁-CA + BI proof of infinite beeping would give an upper
bound on how long the run must wait for a beep past any cutoff. The
[proof-theoretic engine](../../lean/buchholz-ordinals/BuchholzOrdinals/Engine.lean#L87)
extracts such a bound from the derivation. Sufficiently late hydra battles
force the actual run to exceed it. Soundness for the standard model rules out
a derivation of eventual silence. This adapts the proof method of
[Wilfried Buchholz, *An independence result for (Π¹₁-CA) + BI* (1987)](https://epub.ub.uni-muenchen.de/3842/1/buchholz_wilfried_3842.pdf)
to the exact modified dynamics encoded by the machine.

## Build and verify

From the repository root, with Lean and Lake 4.33.1, Python 3, and
`sha256sum` on the path:

```sh
sh turing-machines/buchholz-hydra-beeper/lean/build.sh
```

The build uses `lake build --wfail`, extracts both literal tables from Lean,
compares their complete bytes to the public files, and checks the axiom lists
of the endpoint theorems. The allowed axioms are `propext`,
`Classical.choice`, and `Quot.sound`. See the [source and verification
record](VERIFICATION.md) for the release audit and exact hashes.
