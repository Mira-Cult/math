# Original-seed primitive recursive descent and calibrated recoder

The principal declaration is [**`StockSponsor.PRA.Recode.descent`**](StockSponsorPRARecodeFinal.lean). Its type is an actual object-level
`Aperture.PRA.Object.Derives plain []` proof of the numerical matrix

```text
provesPR(p) = 1 →
  Wide.literal(image(certifiedPR(p,n+1)), image(certifiedPR(p,n))) = 1
```

Here `p` is the bare original Stock proof code (the checker for the empty antecedent and contradictory succedent (0=S0)); `n` is the numerical stage. The formula binds the two free numerical variables through the universal valuation convention of the object calculus. There is no additional object axiom or context and no semantic well-foundedness assumption on its proof. The `image` map is primitive recursive. This statement verifies strict numerical descent in a calibrated graph-comparison order, not well-foundedness of that order in PRA.

## Source guide

| File | Principal declarations and scope |
|---|---|
| [StockSponsorPRARecodeFinal.lean](StockSponsorPRARecodeFinal.lean) | `StockSponsor.PRA.Recode.descent`, `imageOrder`, `descentModel`: actual object-PRA derivation, exact transfer of comparator along the certified trajectory, arbitrary-PRA-model realization. |
| [StockSponsorPRAUnconditional.lean](StockSponsorPRAUnconditional.lean) | `StockSponsor.PRA.Object.descent`, `orderEmbedding`, `nonExhaustion`: earlier original seed-indexed comparator, distinct from `Wide.literal`. |
| [StockSponsorPRARecodeImage.lean](StockSponsorPRARecodeImage.lean) | `StockSponsor.PRA.Recode.image : PR 1`, `imageValid`, `imageEq`: the single PR map, total admission on all words and exact agreement on accepted seed trajectories. |
| [StockSponsorPRARecodeFibre.lean](StockSponsorPRARecodeFibre.lean) | `StockSponsor.PRA.Recode.fibreOrder`, `preserves`: reflection and preservation for admitted pairs with a common accepted contradiction seed, including nonzero residual debt. No cross-seed reflection or cofinality claim. |
| [StockSponsorPRARecodeLocation.lean](StockSponsorPRARecodeLocation.lean) | `StockSponsor.PRA.Recode.location`, `locationNat`: actual grade, width and history admission. |
| [StockSponsorPRARecodeAccepted.lean](StockSponsorPRARecodeAccepted.lean) | Arbitrary-model checker transfer for actual recoded source proofs, retaining the source acceptance predicate; the program handles all 29 source proof tags, including child context shifts at eigenvariable cases. |
| [StockSponsorWithdrawPR.lean](StockSponsorWithdrawPR.lean) | `StockSponsor.Number.withdrawPR`, `next_exact`, `withdraw_exact`: primitive recursive bounded evaluator and exact correspondence for the original Bill transition. |
| [StockSponsorOriginalRawProof.lean](StockSponsorOriginalRawProof.lean) | Original contradiction proof-code checker and numerical acceptance predicate. |
| [StockSponsorPRARecodeAudit.lean](StockSponsorPRARecodeAudit.lean) | Exact formula check and kernel-declaration dependency audit for the two principal statements. |

These browseable files are copies of the corresponding exact sources in the full import closure below; they are not standalone compilation units in this directory. The recovered historical import closure includes the separate single-query Motor reductions as well. The Motor route does **not** supply an unconditional loader/reply witness and is not a premise of the recoder theorem.

## Reproduce the complete source-only development

Archive: [original-seed-pra-recoder-source.tar.gz](original-seed-pra-recoder-source.tar.gz)

- Archive size: 4,004,363 bytes
- SHA-256: `4abc1f455064ac6452b8bb5a8b406d38b2df22ca9ad7627b62c18112fa63cd6d`
- 3,297 project Lean modules (16,611,372 source bytes), plus the replay driver, toolchain pin and [source manifest](sources.sha256). These are the historical transitive import closure, not 3,297 independent theorems or Mathlib modules. The principal final module reaches 3,268 of them; retaining the full historical roster preserves that exact replay.
- Source manifest SHA-256: `9a00c49da47bad2ffd21c3d4fc74a033f33ee873e7680ff14c3ed633bf119c4d`
- Principal endpoint SHA-256: `e1b09537c30657babcb8eb052275d5e57fc255f8a0918deddace0e2b5e991595`.

Use Python 3.10+ and official Lean **4.36.0** (Lean git revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). With Lean installed and available on PATH, extract:

```sh
sha256sum original-seed-pra-recoder-source.tar.gz
tar -xzf original-seed-pra-recoder-source.tar.gz
cd original-seed-pra-recoder
python3 replay.py --list-only
python3 replay.py --jobs 2
```

The list-only command verifies the full historical source manifest and its exact transitive root closure without compiling. The [portable replay driver](replay.py) compiles the ten historical roots and dependencies in topological order in a fresh temporary Lean path, using `--trust=0 -j1 -s524288 -DElab.async=false -M12000 -DwarningAsError=true`. It checks printed axiom reports in the original audit scope. No Git store or compiled cache is required. A complete run may take substantial time and memory; adjust `--jobs` to available memory.

The historical clean strict replay of this exact 3,297-module manifest passed, with 1,236 axiom reports in audited files, including all 127 reports in 37 new recoder/audit files. The recoder's principal reports used only `propext`, `Classical.choice`, and `Quot.sound`. The source recovery for this release was separately checked by two readers: every source byte was verified, the manifest matched that historical replay digest, and no dependencies were missing or orphaned. The portable list-only check was rerun. **A new complete kernel compilation was not performed during source packaging.** Thus the historical proof replay and the fresh exact-source archive verification are distinct evidence.

No source from an external third-party code package is redistributed; Lean and its standard distribution are obtained separately according to their own licensing. Original project attribution is preserved.
