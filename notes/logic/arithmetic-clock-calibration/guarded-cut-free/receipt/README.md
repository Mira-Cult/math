Independent kernel receipt: executable stock-to-guarded-cut-free compiler
=======================================================================

The accompanying SOURCE.sha256 is the 54-file frozen source manifest, SHA-256
2cb5874af477bc3f3f8b44595d3ff378410a4a0343d06b327c9c97f990241add.
The two dependency roots are RichGentzen.Stock.correct and
RichGentzen.Stock.succeeds. lean4export 3.1.0, format 3.1.0, Lean 4.36.0
(commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). The exact tool binaries
are pinned by BINARIES.sha256. Only propext, Classical.choice, and Quot.sound
occur in the dependency export; 2,181 theorem records. Export SHA-256
3ef5cfd846360b5861563cf2f168520836c97394f92410ccd23c50c7ca5e9ed0.
Lean4Lean accepted 4,289 declarations, Nanoda 4,887, and Con-Ron --verified
4,288 (tool counting conventions differ). The export is intentionally omitted.

Replay with the exact historical binaries, including the three alternate
checkers, from the package directory:

```sh
python3 -B check-stock.py --receipt receipt --src src \
  --out ./stock-historical-build --kernels --bin /absolute/path/to/pinned/bin
```

The output directory must not already exist. For an ordinary fresh Lean
replay without the historical binaries, omit `--kernels` and `--bin`.
Historical results are recorded above; the two runs are distinct.

The audit is of the exact judged translation, not literal elimination within
the unchanged stock calculus, and imposes no normalization time bound.
