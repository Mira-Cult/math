# PA on the same physical clock

Start with the [graded machine](../core/src/ApertureGraded.lean). On a positive
Build allowance its five residue classes are Pick, Bind, Feed, Seal,
and Replay. **Change only the last two to a deliberately missing Pick.**
They consume the current digit and stop. Allowance zero, the launch
reply, calls, guards, the external question, its numeral and the
iterator are unchanged.

This is a restriction **below** grade zero. With Seal and Replay
still enabled the two-sort endpoint is different; see the
[grade-zero comparison](../core/src/ApertureBasalResult.lean),
`Aperture.Levels.Zero.two` and `Aperture.Levels.Zero.sameMeasure`.
This four-file check imports the machine but not the basal proof.

## What is proved where?

* [Rule and history checks](ApertureArrow.lean), Lean:
  `shadow` gives a genuine full-board play at the same digits
  of each legal restricted play, including its last failing digit.
  The final states agree unless the restriction blocks.
  `reachable` excludes openings, wire frames, operator constructors
  and nonidentity links throughout the reachable state, including
  captured pools. It does not replace physical histories by a
  quotient.
* [Finite safety argument](ApertureArrowSafe.lean), Lean:
  `launch` proves every predicate closed backwards under all actual
  transitions and containing both kinds of terminal state holds at
  the start. `stops` specializes this to inductive termination,
  for arbitrary d. Only the finite predicate columns through d+1
  are used. This file imports neither the unrestricted termination
  result nor an ordinal library.
* [Calibration](CALIBRATION.md), **paper mathematics**: for strict
  linear PR comparisons on all naturals with one first-order PA(P)
  proof of transfinite induction in a fresh predicate P, the
  supremum of order types is ε₀. The same ε₀ is the supremum of the
  restricted physical ranks, of the prompt ranks, and of the
  physical history orders. For a proof with c cut-depth sweeps in
  §4 the guard c+6 suffices. Over all guards the rootless sum of
  the history orders is one concrete ε₀ separator between this
  schematic PA convention and Z₂. This is not the assertion that
  first-order PA has a sentence quantifying over all sets.
* The paper's upper uses a finite proof scan, then a lazy external
  proof transformer and an increasing recoding of answers. No
  claim that normalization is an instruction of the board, that
  the recoding is the identity, or that the entire board has the
  numerical tree of a given proof is needed.

The Lean result in this directory is **not** the ε₀ identification, an internal PA
proof checker, a verified proof-to-clock compiler, or a stock
two-sort certificate for the guard sum. The formalized and paper
statements are intentionally separate. An [independent optional comparison](../pa-e0-compat/)
checks the cofinal lower on standard Cantor codes and a Goodstein client.
It is not needed for this four-file safety check.

The paper’s finite-tower notation starts at T₀=1, while the optional
public Cantor adapter starts at τ₀=0. Thus Tᵢ=τᵢ₊₁. Its ordered lower
comparison uses a direct delayed ground gate rather than the paper’s
suspended translation. Neither changes the board.

## Reproduce the Lean part

With Lean 4.36.0 on PATH, run in this directory:

```sh
sh check.sh
```

Alternatively supply the absolute path to that binary as `LEAN`.
The script checks the inherited machine's SHA-256, copies just four
Lean files to a fresh temporary directory, and compiles serially
at trust zero with warnings as errors. The [audit](ApertureArrowAudit.lean)
prints the dependencies of the named checks. In particular it checks
the missing-digit boundary, zero-allowance selection and an actual
Ask whose receiver can return the oldest dot for **every** numeral;
the same attempted call with zero guard blocks. These examples
exercise the literal stack. They do not establish the ordinal bound.
