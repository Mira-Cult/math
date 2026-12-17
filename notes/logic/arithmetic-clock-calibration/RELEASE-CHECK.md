# Release and verification record

This record separates the mathematical statement, proof evidence, and public check. An opt-in compatibility check is not a prerequisite for checking the native calibration.

| Claim | Status | Evidence and scope |
| --- | --- | --- |
| Fixed-level calibration from Z₂ and finite union through Zω | Lean formalization | Clock ranks and strict binary PR order types have the same supremum; the proved order types on ℕ form the whole interval from ω to that supremum, excluding the supremum. The source calculus, graph formula, rank relation and external order hypotheses are stated in [the proof guide](PROOF.md). |
| Sharp finite jumps and one order at the limit | Lean formalization | A specified all-width formula forces the next level; the specified limit formula has no finite-level proof. This does not classify every possible coding or subsystem. |
| PA/ε₀ anchor | Reviewed paper argument, with separate Lean checks | Restricted-machine safety and the standard ε₀ cut embedding are checked. The full PA proof-to-clock upper argument and its source-theory convention are as stated in [the PA argument](pa-arrow-floor/CALIBRATION.md); the effective label selector and the converse PA derivations are paper arguments. See also the separate [formal guard computation](pa-proof-budget/README.md) for a finite PA(P) induction certificate with arithmetic edge coverage. |
| Exact PA(P) order-type spectrum | Separate Lean formalization | [Spectrum and replay](pa-vector-interval/README.md). Exact [ω, ε₀) under fresh-predicate TI, with a comparator and literal certificate constructed from a CNF. The upper argument is classical. The 46-module, 69-report replay is separate from the higher-order core and its Nanoda check. |
| Goucher-backed route to the same Z₂ source/runtime interface | [Separate compatibility result](published-bm4-book/README.md) | Uses the published, checked [`bm4WellOrdered`](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Equality.lean). Neither the native ordinal theorem nor the public PA anchor depends on this import. |
| Goodstein example | Separate compatibility result | [Client](pa-e0-compat/README.md) imports the public `E0` order and uses its Lean well-foundedness proof. No proof of uniform Goodstein termination in PA is claimed. |

The standalone [guarded cut-free compiler](guarded-cut-free/README.md) has its own 54-module source manifest and [historical three-kernel receipt](guarded-cut-free/receipt/README.md) for the two exported theorem roots. Those checks concern the exact guarded endpoint, not a budget for the original evaluator.

## Imports and guarantees

The native exact-calibration endpoints depend on the bundled stock proof calculus, named-model completeness, primitive-recursive coding, the interpretation into the clock and its history recognizer. These are included in the Lean sources rather than taken as unproved literature assumptions. The standard Lean axioms allowed by the proof audit are `propext`, `Classical.choice` and `Quot.sound`. Reproduction, exact tested declarations, hashes and any additional checker coverage are given in [the core replay guide](core/README.md).

The public ordinal code used by the PA client is [BeeperPA.Ordinal](https://github.com/Mira-Cult/math/blob/f4a4150a2440c695573befb004601a8e47582c96/turing-machines/pa-independent-beepers/lean/BeeperPA/Ordinal.lean), a checked import pinned at that revision. Goucher's theorem and its dependency revisions are pinned separately. The historical sources linked in the overview motivate and contextualize the statements; they are not hidden assumptions in the native proof.

A public-repository release and a mathematical referee decision are separate. No external referee acceptance or weak-base reversal is claimed. Supremum equality is not a proof of completeness for arbitrary syntactic fragments, an efficient proof selector, or a comparison of every program's physical trace.

## Checks on the public source revision

An uninterrupted fresh replay of the exact bundled source manifest passed all **552 modules and 505 ordered axiom probes** in Lean 4.36.0 (x86_64 Linux, kernel revision 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). A clean downstream client using only those fresh objects imported the public facade and checked `Aperture.Calibration.finite`, `.rooted` and `.omegaLimit`. All 552 objects were byte-identical to the inputs to the independent export.

In the [independent replay](core/INDEPENDENT.md), a separately implemented Rust kernel, Nanoda 0.4.17, accepted the exported closure of those same 14 claims: 13,508 declarations, including 7,555 theorem declarations. The export is a check of the same elaborated declarations, not independent elaboration of Lean source or independent review of the mathematical statement.

The optional first-order proof-budget package was checked separately: eight new Lean modules and 17 probes, and a Lake manifest check of the 71 inputs. This was not a clean 71-module replay or a second-kernel check of the optional package.
