# Share the retired archive ink with the prelude's suppressed-R marker

Inputs unchanged: `z2-preselected-archive93.raw` SHA `903244da9849831d04b8dea0316823ce036a640b90d90193d4efc4becfe4b087`; `z2-preselected-archive94-13.raw` SHA `27be14b5a5e2ada96c84da8cb976e09a4d3288e5735bd4ca3e01d1f38cfe66d5`. Outputs:

* `z2-prelude-ink-share93-13.raw`: **93 arms / 18 states / 13 inks**, product234, SHA `4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b`.
* `z2-prelude-ink-share94-12.raw`: **94 arms / 18 states / 12 inks**, product216, SHA `e65af9b806abce3ff5f93cc3180b64735e09f583452927ddeb5fb7ad0b26da33`.

Exact same blank q22/head0, PRE0 q25/read6/head−1, complete graph cuts and paid times. This reduces the palette, not absolute 93-arm count. No Git changes.

## Ownership and whole-image certificate

Archive preselection removed old archive q1/16 use, leaving exactly two mentions of ink16 in either paid chart: q15/0 writes it as the temporary EOF, and q15/16 erases it. Map 16→31 and fix every other ink including blank0. Literally the changed row instructions (the row key changes on the second line) are

```
(q15,0) : write 16, L, q1   →  write 31, L, q1
(q15,16): write  0, L, q6   →  (q15,31): write 0, L, q6
```

No other old source action, direction, destination or event is changed. There was no old q15/31 row. The checker maps every paid source row and verifies coherent target actions. This gives exact forward transition conjugacy by induction on every defined parent history, preserving state and head with pointwise tape map. No arbitrary start definedness equivalence: e.g. deliberately put raw31 under q15 outside its scope, and the old chart has a hole but the new one erases it. Parent graph/stage proof supplies admitted definedness, not an assumption proven by finite observations.

The following phase proof identifies every added q15/31 visit, independently of the arm tally:

1. **Sentinel owner.** q15/0 installs one 16 on actual virgin EOF only after forward counting has reached the end of the active LAST row. Immediately move left into q1. The earlier q1/16 archive refund no longer exists. The pivot has not yet been chosen; there cannot yet be a new suppressed R. The induced prelude shape has positive counted stock with its first 5 in the current final row.
2. **Exact redemption.** q1 runs left from the after-write coordinate and never reads the sentinel. It selects the pivot through q1/6, stamps the held pivot ink (27 or 7), and right via q0 reaches the first counted5. q0/5 enters q15 one cell to the right. Only current LAST payload and the exact issued EOF lie ahead; by the completed tally all X there are counted5. q15 scans those and R3, then its 16 arm erases the single loan and launches q6. Thus physical new q15/31 has the single authorization of that actual EOF visit.
3. **Later suppression, genuinely different owner.** q6 may now issue a pending R17 and request a pivot suppression. Real suppressed31 is painted only by q8/3 on the held *pivot payload*, left of actual LAST and before the marked stock region. The q8 reply leaves the newly painted 31 behind, heads right through q0, and q0/5 reaches q15 in LAST again. For an ordinary suppression reply the pending R17 still lies there and q15/17 refunds it before any physical EOF. In particular q15 neither reads real31 nor installs another prelude sentinel while suppressed31 is live. Real31 can occur more than once in a pivot, and retained 31 is consumed only by q23/31 in the filtered pivot copy before resuming the graph end. No canonical mark or graph cut carries either debt.
4. **Other entries.** The initial real cutoff q25/P lands in right payload before normal q15 tally; this is before suppression of the new pivot. The sole founder q15/1 transfers directly to q0 and is not a visit to the active stock sweep. All q15 self loops stay within their paid phase. These are the same caller exclusions on both palette lineages.

## Replay and other-ink test

`node z2-prelude-ink-share.cjs PARENT.raw [--raw]` (sibling `z2-cutoff-loan94.cjs`) checks per-action exact projection, physical loan birth/retirement coordinates, actual old writer/reader, no simultaneous sentinel and real31, and whole tapes at every canonical cut/mark. All arms exercised. Each cold fixture: 66 installs/refunds, 26 genuine31 paints, peak2 concurrent genuine31 cells. H4/N4: 30/37 installs and 41/81 true paints (peak3); latent and mixed 1 each, zero true paints. Cold final5,279,859/head5155/tape5156, paid PRE172/1634 (Beaver indices171/1633). Independent Beaver replays match both old/new full tapes at all five cut endpoints, both PRE checkpoints, and live sentinel issuance t57, just-before-redemption t70, and genuine suppression t392.

After this change we tried every mandatory nonblank ink-pair under **defined-domain fixed-control quotient**, closing its forced written-ink equalities until saturation. The least relation for each initial pair rejects on direction/destination/mark incompatibility: 66 pairs on the 13-ink output, 55 on 12-ink output, zero successes. Any further proper such quotient contains a first pair and would contain its least forced relation, so the result includes simultaneous many-ink merges with unchanged controls. It is neither strict-hole work nor a lower bound under retiming, per-phase owner tags, or altered control.
