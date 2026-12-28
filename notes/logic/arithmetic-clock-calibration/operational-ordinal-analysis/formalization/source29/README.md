# Exact numerical coverage of the original 29 source rules

This supporting source package belongs to *An Operational Ordinal Analysis of Finite-Order Arithmetic*. Its source-rule group contains five exact original theorem roots in three source modules. It establishes packet coverage and numerical prefix agreement for the original source proof machine, not by itself the complete ordinal-analysis theorem.

## Theorem roots

| Module (browsable source) | Exact Lean declarations |
|--|--|
| [StockSponsorLiveAtlasAllStock29NumericCoverage](roots/StockSponsorLiveAtlasAllStock29NumericCoverage.lean) | `StockSponsor.Live.AtlasLocal.AllStock29Numeric.threeWayDomain`; `StockSponsor.Live.AtlasLocal.AllStock29Numeric.allStockPacketExact` |
| [StockSponsorLiveGateBarePfAllStock29Prefix](roots/StockSponsorLiveGateBarePfAllStock29Prefix.lean) | `StockSponsor.Live.Gate.Numeric.barePfAllStock29PrefixExact`; `StockSponsor.Live.Gate.Numeric.barePfAllStock29Refuses` |
| [StockSponsorLiveGateRecoveredAllStock29Prefix](roots/StockSponsorLiveGateRecoveredAllStock29Prefix.lean) | `StockSponsor.Live.Gate.Numeric.recoveredAllStock29PrefixExact` |

The first module proves exact coverage of all original proof constructors by actual numerical packets. The prefix results compare the numerical program against the historical `Machine.compute` execution at every finite prefix for each fixed primitive-recursive reply stream. The accepted canonical bare proof result assumes `uniformCheck p = some q`; the refused canonical ill-typed proof result assumes `uniformCheck p = none`. The recovered original-root result assumes that the original inference succeeds with the stated width condition. It does not assume a supplied body, visited-domain certificate, reached work, or future trace. Arbitrary malformed natural-number words are outside the canonical bare-proof statements.

## Reproducible source and scope

* [Source-only archive](source29-sources.tar.gz): 1,609 original Lean modules forming the exact transitive source import closure of the three roots at the frozen paper source revision, plus the verification script and receipt. No prebuilt objects.
* [Source SHA-256 manifest](sources.sha256) and [artifact checksums](SHA256SUMS). Every recovered file was checked against its expected original Git blob before proof-package assembly. The actual import closure was subsequently recomputed from source with a comment-aware header scanner.
* [Historical replay summary](historical-replay-summary.json): reports earlier strict Lean 4.36.0 replay of the 30-module new dependency slice and 25 further pinned supporting sources. All 30 replayed-module and all 25 pinned-support source hashes agree exactly with the present archive. The summary retains the historical source/olean/stdout hashes and axiom audit; only internal location prefixes were removed. It is not a replay log of the complete 1,609-module package.

The historical final source roots were reported strict-kernel checked with the standard host axioms only. The present source recovery independently checked bytes, closure, and agreement with the historical receipt; it **did not run a fresh kernel replay of the whole reconstructed closure**. The larger ordinal-analysis package has separate source groups and replay requirements. In particular, the theorem group here does not establish arbitrary-model object-PRA guard soundness or a traditional named proof-theoretic ordinal.

### Replay

Use Python 3.12 or compatible Python 3 and Lean 4.36.0, compiler commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. From this directory:

```sh
sha256sum -c SHA256SUMS
mkdir -p source29-local
tar -xzf source29-sources.tar.gz -C source29-local
cd source29-local
python3 replay.py              # source checks only; already performed
python3 replay.py --replay     # opt-in full fresh strict Lean replay; potentially long
```

The driver first verifies exact source hashes and the entire import DAG, then, with the opt-in flag, builds only that closure in dependency order in a fresh isolated directory, checks all five roots, and reports their axiom dependencies. The comment-aware header scanner avoids interpreting English lines starting with “import” in a nested Lean documentation comment as module imports. No source edits are made.
