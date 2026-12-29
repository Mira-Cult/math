# Concrete ordinal-analysis capabilities

These **separate** packages instantiate the [theory-neutral contracts](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [comparison and proof contracts](../ordinal-analysis/OrdinalAnalysis/Spec.lean), and [rank calibration](../ordinal-analysis/OrdinalAnalysis/Calibration.lean). Build from the individual subdirectory with its own Lean 4.36.0 toolchain, using `lake build`. Do not treat the parent directory as one Lake package.

The published Lean witness table describes **published Lean evidence**, with links to the actual witnesses or directly checked sources. ✓ = checked at the named scope; ◐ = a related, weaker or conditional witness; — = not supplied by that particular representation/package. Neither ◐ nor — means the corresponding classical mathematical result is unknown. Each row names a theory **and its analysis**, not the theory in isolation. Consult the separate [classical PA comparison](#classical-peano-arithmetic) before interpreting missing operational fields.

## What each column means

| Capability | What it establishes |
|---|---|
| Order/WF | Specifies legal ordinal codes and strict comparison, and proves external well-foundedness (or rooted accessibility when explicitly scoped). This is not an internal proof of the entire well-order in the analyzed theory. |
| PR comparison | Supplies literal primitive-recursive syntax/codes and proves that numerical decisions agree with legality and comparison. A terminating Boolean Lean function alone is weaker. |
| Source compile / proof family | Transforms source derivations to accepted target data, or supplies a family of accepted proofs. The row notes whether this is an actual extractor or a proof of existence; those are different. |
| Normalization | Produces or proves existence of a normal proof in the designated calculus, with the specified judgment preserved. Infinitary cut elimination and source-linked finite editing are different instances. |
| Rank calibration | Compares ranks/positions with independently specified target strength; exact calibration needs both the upper bound and cofinality (or the equivalent exact supremum). |
| Resource laws | Bounds a specified cost or accounts for a resource in actual admitted histories. A bound on arithmetic witnesses is useful, but not identical to a sharp runtime bound or funded queue. |

See the [detailed capability catalogue](CAPABILITIES.md) for the Lean structure names and further distinctions: exact and cofinal embeddings, limit ports, numerical drivers, literal weak-base proofs, witness bounds, independence, and sharp accounting.

## Mathematical coverage (including results outside Lean)

The following matrix is about the mathematics, independently of the Lean witness matrix below. **✓ L** = a published checked Lean result at that scope; **✓ M** = a mathematical theorem with a cited proof (may not yet be formalized here); **◐** = partial or conditional result; **Open** = a specified unresolved research question in this analysis; **?** = not assessed against this exact contract; **N/A** = the contract is not meaningful for the chosen presentation. A known result lacking a Lean adapter is an implementation task, not an open problem. A claim made in a preprint but not verified for the stated scope is not marked ✓.

| Theory and analysis | Order/WF and PR notation | Source transformation / normalization | Exact calibration | Weak-base reduction | Witness / resource bounds |
|---|---|---|---|---|---|
| PA, Gentzen/Schütte | ✓ M; ✓ L for CNF order | ✓ M; ✓ L for infinitary proof existence | ✓ M ε₀; ✓ L for PA(P) spectrum | ✓ M numerical consistency reduction | ✓ M growth hierarchy; ✓ L scoped witness bound |
| RCA₀, classical | ✓ M finite CNF below ω^ω | ✓ M arithmetic consequence transfer; ? general source normalizer | ✓ M ω^ω | ✓ M Π⁰₂ conservation over PRA | ✓ M primitive-recursive provably total functions; ? sharp trace bounds |
| WKL₀, classical | ✓ M finite CNF below ω^ω | ✓ M Π⁰₂ proof transfer (Sieg); ? general source normalizer | ✓ M ω^ω | ✓ M Π⁰₂ conservation over PRA | ✓ M primitive-recursive provably total functions; ? sharp trace bounds |
| ACA₀, classical | ✓ M CNF below ε₀ | ✓ M first-order consequence reduction to PA; ? exact source normalizer | ✓ M ε₀ | ✓ M arithmetic consistency reduction via PA; ? literal driver contract | ✓ M same arithmetic total functions as PA; ? sharp trace bounds |
| ATR₀, classical Veblen analysis | ✓ M Veblen terms below Γ₀ | ✓ M predicative reduction; ? exact materialized compiler | ✓ M Γ₀ | ? exact object-proof contract | ? exact witness and accounting contracts |
| Π¹₁-CA₀, classical collapsing analysis | ✓ M Buchholz notation below Ψ₀(Ωω) | ✓ M impredicative ordinal reduction; ? exact materialized compiler | ✓ M Ψ₀(Ωω) | ? exact object-proof contract | ? exact witness and accounting contracts |
| Z₂–Zω, native graded clocks | ✓ L scoped root/PR comparison | ✓ L guarded cut-free translation; ◐ metered relative editing | ✓ L historical exact spectrum at stated presentation class (separate package) | ✓ L native contradiction-to-descent object PRA | ✓ L exact reader replies, local queue laws and native physical accounting for the published automatic controller; see [scope](../../notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/README.md) |
| Z₂–Zω, algebraic binary-tree LD charts | ✓ M exact intrinsic class order; ✓ L literal PR marker comparison and order laws | ✓ M direct original-source compiler via historical checked grade reader; normalization via finite-sort reducibility | ✓ M exact grade and union suprema; fresh shorter upper is paper-level | ✓ L local receipt descent in object PRA; ✓ M original contradiction descent in calibrated paid order (generic bridge ✓ L); ◐ visible receipt generation | ✓ L local accepted-step descent; ? sharp implementation cost |
| Z₂–Zω, intrinsic physical graph LD charts | ✓ M exact staircase class order; ✓ L PR graph-marker comparison and root removal | ✓ M direct original graph proof compiler; ✓ L literal PR marks | ✓ M exact grade and union cuts via graph calibration | ✓ L literal original Stock object-PRA descent in the rootless intrinsic order (joint replay) | ✓ L exact legal physical-edge descent; ? sharp implementation cost |

The actual native macro checker, canonical syntax flags, least-receipt existence at a live query and `rootLocalPRA` were checked together in the compact eight-module source group. See its [source/evidence guide](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/source-endpoints/marker-address/README.md). The algebraic row is supported by the [revised manuscript, direct compiler and numerical theorem guide](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md). Its core marker code is a public optional graded-clocks module; the exact local object-PRA theorem bodies are released as checked source excerpts, not a complete public configured proof closure. The original contradiction-seed compiler now gives a separate calibrated paid-order descent by the exact primitive-recursive seat bridge. The generic native adapter is freshly kernel-checked; the historical Stock integration is source-audited, not jointly replayed. See the [paid-order endpoints](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/source-endpoints/original-seed-paid/README.md). A full PR producer of visible macro receipts is distinct from this paid trajectory and the local theorem. The [new physical graph chart](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/source-endpoints/physical-graph/README.md) has zero-receipt PR marks and a literal rootless intrinsic descent theorem for the original Stock checker; the exact joint replay passed 1,916 new modules plus one audit module. Its scope is separate from both visible-only and paid comparisons.

The classical rows use established ordinal analyses, not a claim that a generic proof object has already been packaged as a Lean structure. The standard Big Five ordinals and initial-segment results are listed in [Simpson's *Subsystems of Second Order Arithmetic*, IX.5](https://doi.org/10.1017/CBO9780511581007) (see also [his ordinal table, p. 13](https://sgslogic.net/t20/talks/uconn1504/talk.pdf#page=13)). For WKL₀, the relevant constructive conservation is W. Sieg, [*Fragments of arithmetic*](https://doi.org/10.1016/0168-0072(85)90030-2), Annals of Pure and Applied Logic 28 (1985), 33–71; see also Simpson, IX.3. For predicative and impredicative systems see [Schütte, *Proof Theory* (1977), sections on pure number theory, predicative analysis, and higher ordinals](https://doi.org/10.1007/978-3-642-66473-1), Buchholz and Schütte, *Proof Theory of Impredicative Subsystems of Analysis* (1988), and [Buchholz, *A new system of proof-theoretic ordinal functions* (1986)](https://doi.org/10.1016/0168-0072(86)90052-7). These references use specific induction and comprehension conventions; in particular Π¹₁-CA₀ is not full-induction Π¹₁-CA. For the Z₂–Zω row see the [exact public theorem and scope guide](../../notes/logic/arithmetic-clock-calibration/README.md).

### Actual remaining research questions versus implementation gaps

| Question | Mathematical status | Lean status |
|---|---|---|
| Conventional PA exact ordinal, primitive-recursive comparison, reduction and fundamental sequences | ✓ M established; see [Classical PA](#classical-peano-arithmetic). | Several checked pieces; the exact neutral adapter is incomplete. |
| Each Big Five's conventional proof-theoretic ordinal | ✓ M established (table above). | Not all classical literature results have checked adapter instances here. |
| Uniform induction through the exact ordinal in the theory itself | Not an open adapter task: it is unprovable in the ordinary consistent classical presentation (under the usual soundness/consistency hypotheses). | Express this as a separation theorem, not a missing positive capability. |
| Independent conventional notation comparison for the full native graded-clock hierarchy (tight effective rank-preserving map, not merely a ceiling) | **Open in this analysis**; the published exact supremum calibration does not supply this map. This is not a claim that no related external analysis exists. | No such uniform comparison witness is asserted here. |
| Literal numerical driver and object-weak-base proof for a chosen conventional presentation | **?** until the exact runtime and formula are fixed; classical consistency reduction does not automatically meet every implementation-specific contract. | Separate scoped adapter work. |
| Exact resource law and cofinal legal replies for a chosen interactive implementation | **N/A** for bare conventional notations; **?** or **◐** for specified implementations depending on their protocol. | Local checked laws do not imply a whole-runtime result. |

The questions in the second table specify the intended contract; an absent citation or unfilled Lean field is never enough to label a problem open.

## Published Lean witness matrix

| Analysis | Order/WF | PR comparison | Source compile / proof family | Normalization | Rank calibration | Resource laws |
|---|---|---|---|---|---|---|
| PA, conventional ε₀ analysis (direct [PAAnalysis](../pa-analysis/PAAnalysis.lean), not neutral adapter) | ✓ | ◐ (Boolean CNF comparator) | ✓ (existence) | ✓ (infinitary) | ◐ (separate PA(P) spectrum below) | ◐ (witness bounds) |
| PA(P), exact numerical order presentations ([public spectrum](../../notes/logic/arithmetic-clock-calibration/pa-vector-interval/README.md)) | ✓ | ✓ (fixed-cut code) | ✓ (literal TI proof constructor) | — | ✓ ([ω, ε₀) for the stated class) | — |
| Buchholz (direct [BuchholzOrdinals](../buchholz-ordinals/BuchholzOrdinals.lean), licensed variants) | ◐ | — | ◐ | ◐ | — | ◐ |
| Graded clock machine | ✓ | ✓ | — | — | ◐ (machine rank ceilings) | — |
| Finite-order source calculus | — | — | ◐ (admission) | — | — | — |
| Guarded source and direct sequent | — | — | ✓ | ✓ (enriched target) | — | — |
| Local checked editor | — | — | ✓ (provided replacement) | — | — | — |
| Funded queue/wallet | ◐ (backed inputs) | — | — | — | — | ✓ |
| Local paid graph histories | ✓ | ✓ | — | — | — | ✓ |
| Automatic finite-order proof controller ([native source](../operational-controller/README.md)) | — | — | ✓ (admitted inputs) | ◐ (actual judgment-preserving editing) | — | ✓ (actual charges, physical count and unique ticket ownership) |
| Intrinsic marker addresses (`GradedClocks.MarkerAddress`) | ✓ (strict linearity; WF uses source) | ✓ | — | — | ◐ (paper-level intrinsic exact calibration) | ✓ (accepted local receipt descent) |
| Intrinsic physical graph addresses (`GradedClocks.GraphMarker`) | ✓ (all accepted paths; rootless class order paper-level) | ✓ | ✓ (literal PR mark transformer) | — | ◐ (exact grade and union cuts on paper) | ✓ (legal graph edges; literal original Stock object-PRA descent checked) |

Exact source locators:

- [Automatic physical accounting](../operational-controller/README.md): `Auto.load`, `Auto.compile`, `Auto.genuineResult`, [`Auto.pays`, `Auto.directStatement`](../operational-controller/OperationalController/Physical/AutoPayment.lean), [`Auto.activeStatement`, `Strategy.publication_eq`](../operational-controller/OperationalController/Physical/PublicationAlias.lean), and [`Auto.ledger`](../operational-controller/OperationalController/Physical/AutoTicketLedger.lean). The interactive count and ordered motor projection use the selected `Window` and its execution receipt; `Window.execute` supplies the receipt for each stream. The native controller gives exact actual per-run accounting, not a finite bound depending only on the proof uniformly over all reply streams. No theory-neutral `HistoryAccounting` adapter instance is asserted by this row.

- [GradedClocks.MarkerAddress](../graded-clocks/GradedClocks/MarkerAddress.lean): literal PR comparator, canonical receipt paths, `localLiteralDescent`; independent of a WF hypothesis. [Local object-PRA source excerpts and exact compiler scope](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md).

- [graded-clocks-436](graded-clocks-436/OrdinalAnalysisAdapters436.lean): fixed-root accessibility `clockRoot`, literal rootless WF and linearity, typed exact PR comparator, checked finite and union source admission.
- [guarded-sequent-436](guarded-sequent-436/OrdinalAnalysisAdaptersGuarded436.lean): actual `stockCompiler`, `directCompiler`, `admittedNormalization`, retaining original admission. This is cut-freeness in the enriched target, not arbitrary same-budget normalization in the original source proof syntax.
- [editor-436](editor-436/OrdinalAnalysisAdaptersEditor436.lean): checked source admission and caller-selected exact scoped edit; no automatic edit search or metered normalization.
- [accounting-436](accounting-436/OrdinalAnalysisAdaptersAccounting436.lean): actual backed queue accounting, exact spend, empty-credit result and duplicate permission prohibition.
- [paid-scripts-436](paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean): local paid receipt histories, strict mark descent, exact PR comparator and answer, and port law. This is not whole-program resource or source compiler calibration.

The finite-order theory calibration leaf is not part of this source release. The graded-clock row concerns the clock machine and its rank ceilings; it is not a theorem identifying the supremum of the provable well-orders of a theory.

The contracts deliberately separate Lean termination from primitive-recursive representation and from an object-theoretic weak-base proof. The latter is not attached merely by proving host-language well-foundedness.


## Classical Peano arithmetic

PA is the classical reference example of an ordinal analysis. Its proof-theoretic ordinal is ε₀ in the usual transfinite-induction calibration. A blank in the table above should **not** imply that PA has an unsolved classical ordinal-analysis problem. The familiar analysis supplies the following results; the right column separates them from the particular executable Lean interfaces in this release.

| Mathematical capability | Classical PA result | Public Lean evidence in this repository |
|---|---|---|
| Linear well-order and notation | Cantor normal form terms below ε₀, externally well-ordered, with effective ordinal comparison. | ✓ [RawE0, E0, RawE0.ltb, E0.wf_lt](../pa-analysis/PAAnalysis/Ordinal.lean). |
| Primitive-recursive coding | Conventional primitive-recursive ordinal notation and comparison, used in numerical proof reduction. | ◐ Direct RawE0.ltb is checked Boolean code; ✓ [separate PA(P) exact PR comparisons](../../notes/logic/arithmetic-clock-calibration/pa-vector-interval/README.md) construct Section.bake and verify its literal semantics. Not yet one ArithmeticDecision instance for RawE0. |
| Proof transformation and cut elimination | Gentzen/Schütte infinitary proof reduction and cut elimination; the finite PA source proof supplies an ordinal bound. | ✓ [embed_pa, pa_to_cutFree](../pa-analysis/PAAnalysis/ProofTheory/PAEmbed.lean) and [cut_elim](../pa-analysis/PAAnalysis/ProofTheory/InfProof.lean). These are checked existence/derivability results for InfProof, not an executable tree extractor in Type. |
| Weak-base descent / consistency | A primitive-recursive reduction and ordinal assignment convert a hypothetical contradiction proof into a descending sequence; weak-base reasoning and external well-foundedness are separate. | ◐ The PA infinitary analysis is checked; an actual object-PRA proof of the exact PA machine's numerical descent, with a linked NumericDriver and WeakBaseSpec, is not asserted by this package. |
| Exact ordinal and cofinality | Each fixed initial segment below ε₀ admits the relevant PA transfinite induction, but uniform induction through ε₀ is not provable in consistent PA. | ✓ [PA(P) exact spectrum](../../notes/logic/arithmetic-clock-calibration/pa-vector-interval/README.md), Spectrum.interval, Section.prove and Spectrum.classified. This is the precise fresh-predicate presentation class, not internal uniform well-foundedness or computable recovery of every source's exact order type. |
| Fundamental sequences | Effective fundamental sequences for Cantor normal forms below ε₀. | ✓ [E0.fund, E0.fund_lt](../pa-analysis/PAAnalysis/Ordinal.lean) and [lt_fund_of_not_isSucc](../pa-analysis/PAAnalysis/ProofTheory/OrdinalProps.lean) (cofinality via a bound on the term norm). A cofinal family of actual query replies is a separate LimitSpec. |
| Witness/complexity bounds | Characterization of PA-provably total functions by ordinal recursion below ε₀ and corresponding growth hierarchies. | ✓ [pa_derives_pi02_bounded](../pa-analysis/PAAnalysis/ProofTheory/Bounding.lean) gives witness bounds at its stated formula scope. Sharp resource accounting for a fixed execution protocol is different. |
| Independence applications | Goodstein termination and related combinatorial statements give arithmetic independence results under the relevant soundness/consistency assumptions. | [Public ε₀/Goodstein compatibility](../../notes/logic/arithmetic-clock-calibration/pa-e0-compat/README.md) and [Buchholz-related machine package](../../turing-machines/buchholz-hydra-beeper/README.md) are separate scoped developments. |

Classical primary references: G. Gentzen, [*Die Widerspruchsfreiheit der reinen Zahlentheorie* (1936)](https://doi.org/10.1007/BF01565428) and [*Beweisbarkeit und Unbeweisbarkeit von Anfangsfällen der transfiniten Induktion in der reinen Zahlentheorie* (1943)](https://doi.org/10.1007/BF01564760); A. Weiermann, [*Classifying the provably total functions of PA* (2006)](https://doi.org/10.2178/bsl/1146620058), especially the infinitary calculus and witness bounds; L. Kirby and J. Paris, [*Accessible independence results for Peano arithmetic* (1982)](https://doi.org/10.1112/blms/14.4.285), Theorem 1.

A traditional ordinal analysis is not obliged to define an interactive reply protocol, exact source-occurrence edit addresses, a linear resource wallet or a sharp worst-case bound for a chosen implementation. Those additional contracts are useful when the construction is intended to be executable and instrumented. For PA, many missing *ordinary* adapter fields are a matter of connecting established proof theory to the exact interface, not new discovery of its ordinal. An analysis with a different runtime may legitimately mark protocol-specific fields not applicable; it should not be penalized as mathematically incomplete.
