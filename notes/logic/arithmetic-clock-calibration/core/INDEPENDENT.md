# Independent kernel replay of the headline results

This is a second check of **declarations**, not a second elaboration of
the Lean source. The Rust checker [Nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.17
checked the proof terms of
all 14 named theorems in [Calibration.lean](src/Calibration.lean) and the
dependencies selected by `leanexport`. It did not replay every unused
declaration in the 552 source modules, compare against an external
statement of the problem, or verify other packages in this repository.

## Reproduce

From this directory, on Linux x86-64 with Python 3.10+ and the official
Lean 4.36.0 distribution (not a shim):

```sh
set -eu
export LEAN_BIN="$(lean --print-prefix)/bin/lean"
WORK=$(mktemp -d)
sh check.sh --out-dir "$WORK/build"
python3 -B verify-independent.py --core . --build "$WORK/build" \
  --lean "$LEAN_BIN" --out-dir "$WORK/replay"
```

Use new output directories. The first command creates an isolated
`.olean` build by checking the pinned sources; use its successful output,
not an unrelated cache. The second checks the manifest, copied source
files, root names, and binary hashes, then runs `leanexport Calibration --`
followed by exactly the names below. The [exporter](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport/Basic.lean#L437-L450)
follows those declarations through their types and bodies, grouping
inductive families and including the quotient package. It writes one
NDJSON stream. Nanoda consumes the stream, not the object files. The wrapper requires a theorem record and a printed
signature for every root, an exact declaration count, and an error-free
verdict. It allows only `propext`, `Quot.sound`, and `Classical.choice`,
with hard errors for any other axiom. The Nat and String extensions are
enabled. There is no permission for `sorryAx` or `Lean.trustCompiler`.

## Checked roots

```text
Aperture.Tier.Source.Target.delivered
Aperture.Tier.Source.Target.wellFounded
Aperture.Tier.Native.Ask.Static.gradeLimit
Aperture.Levels.Zero.sameMeasure
Aperture.Calibration.finite
Aperture.Calibration.rooted
Aperture.Levels.Zero.strictGrowth
Aperture.Levels.Omega.prefixSharp
Aperture.Calibration.omegaLimit
Aperture.Graded.Wide.exactLiteral
Aperture.Graded.Wide.escapes
Aperture.PositivePort.Interval.allFiniteRanks
Aperture.PositivePort.Interval.unionRanks
Aperture.PositivePort.Interval.unionCertificates
```

## Receipt

- Core `sources.sha256` digest: `105fd61eeaa3aecdee8b592605022c85a379cd0556fadb3318527f57a25c829c`.
- Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; export format 3.1.0.
- Object manifest SHA-256: `bc13467c77384a62b16851dc17a2ad20f159deed3e57115dd2cd9c9dd854e33e`.
- Export: 103,491,153 bytes, 1,984,015 records; SHA-256 `cb6cf6b4d87fc30575b5a86a513c0ac9f04b22d86c1bb7c1b1574eb1ac821372`.
- Nanoda: **13,508 declarations checked with no errors**. This counts 7,555 theorems, 4,494 definitions, 2 opaque constants, 373 inductive types, 701 constructors, 376 recursors, 4 quotient declarations and 3 axioms.
- Nanoda configuration SHA-256 `cae647cb1b214a51b1e958d4fd8795a9db7eba9be48d5619571788de3d16f6ae`; stdout SHA-256 `25f98d5d3926a46234ad85178f97d6b21c63ac7d5aeb0e914c2b1d40b7baabc4`.

These hashes identify the recorded run, not a claim of byte-identical
builds on other systems. The script pins the executable and Lean shared-library
files listed in `PINS`. It writes the export, object manifest, inventory,
configuration, signatures, logs, and receipt locally under `$WORK/replay`;
they are not needed as repository inputs.
