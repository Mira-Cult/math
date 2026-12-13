# Lean verification

`Z2Redeem83Final.recurrenceAndPaid` is the exact blank-start recurrence and
definedness theorem for this chart. The verified Lean and Racket builds
compared both the emitted paid table and every active logical source
row. Lean 4.33.0-rc1 was run with trust zero and warnings as errors.
The printed axioms for the final theorem are `propext`,
`Classical.choice`, and `Quot.sound`.

The public folder contains the 29 direct-stock source modules and the bridge, suffix, and final modules, with native
reproduction code at the package root. A full rebuild additionally
uses Z2RegularTransport and the pinned 10×10/98 proof ancestry below the rebuilt Z2DirectStock modules. The source recipe below describes those
prerequisites explicitly; the current public folder is not a
standalone Lean project.

From the package root, use Racket, Lean 4.33.0-rc1 and the checked
dependency environment (`LEAN_RC1`, `PRIOR_LEAN_PATH`). Use the 98-arm
10×10 source family, not the public 97-arm sibling:

```sh
PARENT_OUT="$SCORE20_BUILD/out" sh rebuild83.sh \
  "$SCORE20_98" "$SCORE21" "$SCORE24" "$CHECKED_98_RKTD" "$SCORE19_87"
```

The scored source directories are sibling checkpoints in the same proof
lineage. The fourth argument is the exact 98-arm 17-state readback;
the fifth is the predecessor 87-arm 9×10 source directory. No such
dependencies are needed to run the package's finite Python replay.
No claim of Z₂ nonprovability for this table is made by this certificate.
