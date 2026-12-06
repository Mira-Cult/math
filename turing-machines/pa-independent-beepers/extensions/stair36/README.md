# Stair-36

[![Stair-36 transition atlas. Only state 1 reading blank beeps.](atlas.svg)](atlas.svg)

A one-dimensional, blank-start PA-independent beeper with **36 defined
transition arms**, **11 working states**, and **five tape symbols**. The
large restart is a single unary height rather than a literal staircase.
As a result, the cut words and beep times are not those of
[Stair-38](../stair38/) or [the original binary Stair-26](../../machines/M26/).
The checked proof is an equivalence of the **recurrence statements in PA**.

- [machine.tm](machine.tm) is the literal table. Read slots are
  `0,1,2,3,4` = `G,X,U,O,P`; `G` is blank.
  For example, `4R1` writes 4, moves right, and enters state 1. An entry
  `---` is undefined.
- [events.tsv](events.tsv) marks the one transition (state 1, read 0).
  Initially the tape is two-sided and entirely blank; both state and
  head position are 0. Event times count moves before firing the arm.
- [PROOF.md](PROOF.md) gives the all-width cut proof and arithmetic
  calibration. It is handwritten, not a new Lean certification.

The machine marks infinitely often. PA does not prove this, and if PA
is Σ⁰₂-sound it does not prove that the mark occurs only finitely often.
This is an independence result about marked recurrence, not about
ordinary nonhalting. It is not a minimality claim or a new binary bound.

## Reproduce

Run from this directory with Python 3 (standard library only):

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py
```

The default reads the supplied literal table and event file, checks them
against the readable author, and independently runs the literal table.
It needs no Internet connection, older table, or proof assistant. To
regenerate the table and event file:

```sh
python3 -B replay.py --emit > generated.tm 2> generated.events.tsv
cmp machine.tm generated.tm
cmp events.tsv generated.events.tsv
```

The optional `--match37 OLD_MACHINE OLD_EVENTS` runs the primitive-step
comparison with the exact 37-arm predecessor, if you independently have
its pinned files. Those files are not distributed here, and neither the
proof nor the default replay requires them.
