# Lean verification

The final theorem `Z2Redeem83Final.recurrenceAndPaid` proves exact
blank-start recurrence and a defined transition at every step.
Lean 4.33.0-rc1 checked it with trust zero and warnings as errors.
Its printed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Use the [shared public Lean replay](../../lean-9x10/README.md) to build
from source. It does not need math-wip or previously built machine objects.
For this chart, run `bash check.sh /path/to/z2_eq_bm4 83` in that
shared directory after following its prerequisite setup.
The direct-stock source modules are in the shared bundle, rather than
duplicated here.

The older ancestry-based Racket/Lean generation recipe
(`../rebuild83.sh`) remains available for provenance; it is not needed
for the public proof replay.

The separate claim that Z₂ cannot prove this recurrence remains open
for this exact chart.
