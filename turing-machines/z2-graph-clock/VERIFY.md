# Verification, source format, and provenance

The authored charts use one text row per **defined** arm:
`STATE READ WRITE MOVE NEXT EVENT`. Move is `-1` (left) or `1`
(right); the event field is either `-` or `PRE` (the single event
PRE0, observed on the arm before its move). States and symbols are
nonnegative IDs; their largest IDs are not machine sizes. Start is q22,
head 0, blank 0. No row means undefined, not a silent hypothetical step.

| File | SHA-256 |
|---|---|
| 93 arms / 18 states / 13 symbols | `4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b` |
| 94 arms / 18 states / 12 symbols | `e65af9b806abce3ff5f93cc3180b64735e09f583452927ddeb5fb7ad0b26da33` |

From this directory, using Node.js 24:

```sh
set -eu
P=proof/enriched-copy-one-alternative/scaffold-reuse-176/frontier-175
M=machines
node "$P/z2-prelude-ink-share.cjs" "$P/z2-preselected-archive93.raw" --raw |
  cmp - "$M/z2-prelude-ink-share93-13.raw"
node "$P/z2-prelude-ink-share.cjs" "$P/z2-preselected-archive94-13.raw" --raw |
  cmp - "$M/z2-prelude-ink-share94-12.raw"
node "$P/physical-pra/z2-prelude93-caller-refinement-pra.cjs" \
  "$M/z2-prelude-ink-share93-13.raw" "$P/physical-pra/z2-bm4-xr.cjs"
node "$P/physical-pra/z2-prelude93-progress-packet.cjs" "$M/z2-prelude-ink-share93-13.raw"
node "$P/physical-pra/z2-prelude93-header-wave-pra.cjs" "$M/z2-prelude-ink-share93-13.raw"
```

Independent literal replay covered 69 blank-start graph cuts and both
complete marked configurations on each chart, with 5,279,859 paid
transitions through the final checked cut. The independent source
comparison on the 93-arm table also accounts for eight grouped pops.
Prepared checks are scoped to their admitted caller languages.
The written proof covers every scheduled height; the replay reaches
only its recorded prefix.

From the repository root, regenerate these diagrams with
`python3 turing-machines/scripts/render_atlas.py`, and verify them
with the same command plus `--check` and the companion test script.
These are source inventories and fidelity tests, not proofs of
infinite execution.

The construction and written proofs are by Mira Cult with AI
assistance, using Goucher's BM4 reference and the proof-to-program
correspondence described in the [research writeup](RESEARCH.md).
No external referee acceptance, global size optimum, or complete
Lean proof of either exact table is claimed. The shared upstream Lean
libraries have not been changed for this release.
