# Modern namespaced object-PRA trace library

Public baseline: `Mira-Cult/math` at `758959da46ae9e6a96e8f4905ddf12b66160e561`, Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).

The three modules are part of the existing `original-seed-recoder` package, beside `PRAHistory`, with independently importable Lake roots. These sources import `PRALogic.Completeness` and `OriginalSeedRecoder.Arithmetic.PRAHistory`; TraceReduction additionally imports the other two new files. They reuse the published PR coding, order comparator, object arithmetic and model proof library. No legacy native-descent archive is required.

- `Aperture.PRA.AppendWords.literal` proves literal object-PRA decrease for one actual reverse-list cons and stored-length successor in the recovered forward history comparison.
- `Aperture.PRA.GeneratedWords.descent` proves literal decrease for a PR digit enumeration with arbitrary PR initial prefix length (not machine legality).
- `Aperture.PRA.TraceReduction.Protocol.byAppend` is the Article 7 Proposition 1 proof in the specified numerical history representation. Its premises are literal object-PRA derivations of initial invariant+legality, guarded legal transition and invariant preservation, and the equations for one append. The output is the actual PR configuration iterator and literal proof of strict original history comparison plus current legality and chosen transition check. No extra premise of external well-foundedness, prefix scan correctness, or history-projection agreement is required.
- `Protocol.byProofs` and `Protocol.byGeneratedWords` provide optional explicit alternative input formats (local scan or generated-word agreement).

Verification: 84 transitive public namespaced source modules were fetched at the stated pin and their git blob IDs verified. An independently replayed Article 2 dependency set was then compared against every blob: 84/84 byte-identical and every corresponding dependency olean present. The three new modules compiled with `-j1 -M1800 -DElab.async=false -DwarningAsError=true` against that isolated import root. All nine output axiom reports contain standard Lean axioms only: `goodAll` uses propext; every other endpoint uses exactly propext, Classical.choice and Quot.sound. No sorryAx. A separate fresh replay of all 87 modules (84 dependency modules and the three namespaced trace modules) subsequently completed with warnings as errors and only standard axioms. The sibling script reproduces that closure without a reused cache.

The manifest `TRACE-GIT-BLOBS` identifies the exact 84 input modules. The companion `trace-replay.py` accepts a checkout of the public repository as an argument and replays only this closure plus the three modules. No imports of methodology Article 1 are needed.
