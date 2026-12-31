# Concrete ordinal-analysis capabilities

**Start here:** [Seven dimensions of an ordinal analysis](ANALYSIS_INTERFACES.md), with the reusable Lean interfaces for each dimension.

The [detailed comparison of 218 individual capability contracts](GRANULAR_MATRIX.md) records exact Lean declarations and separately marked paper evidence. The seven dimensions are not bundled yes/no checkmarks.

**[Complete guide to all 218 capabilities](CAPABILITY_GUIDE.md)** — plain-language purpose, precise parameters, and actual Lean declarations.

Concrete standard notation profiles now include [PA, ACA₀, RCA₀, WKL₀ and finite ω-towers](pa-436/README.md), together with [the classical Γ₀ Veblen interface](veblen-436/README.md). The [shared literal PR ABI](arithmetic-coding-436/README.md) is independent of any calculus.

Start with the [mathematical view of the matrix](MATHEMATICAL_MATRIX.md) for a comparison of abstract analyses. The [capability categories](CAPABILITY_CATEGORIES.md) distinguish general mathematical goals from implementation laws and protocol-specific contracts.

The [autonomous ordinal-operator calibration target](../ordinal-analysis/AUTONOMOUS.md) states the three additional mathematical requirements for an independent classical notation.

See [proved capability obstructions](OBSTRUCTIONS.md) and the historical [201-row coverage assessment](COVERAGE_ASSESSMENT.md).

The [source-transport API](../ordinal-analysis/TRANSPORT.md) gives exact typed pullbacks of applicable operations, with 11 new granular laws. It does not confer exact ordinal cofinality or literal PRA reduction by theory inclusion alone.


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
| Z₂–Zω, algebraic binary-tree LD charts | ✓ M exact intrinsic class order; ✓ L literal PR marker comparison and same-grade fixed-root WF for explicit raw typed grammar | ✓ M direct original-source compiler via historical checked grade reader; normalization via finite-sort reducibility | ✓ M exact grade and union suprema; ✓ L shorter independent upper for raw typed grammar | ✓ L local receipt descent in object PRA; ✓ M original contradiction descent in calibrated paid order (generic bridge ✓ L); ◐ visible receipt generation | ✓ L local accepted-step descent; ? sharp implementation cost |
| Z₂–Zω, intrinsic physical graph LD charts | ✓ M exact staircase class order; ✓ L PR graph-marker comparison and root removal | ✓ M direct original graph proof compiler; ✓ L literal PR marks | ✓ M exact grade and union cuts via graph calibration | ✓ L literal original Stock object-PRA descent in the rootless intrinsic order (complete current-source joint replay) | ✓ L exact legal physical-edge descent; ? sharp implementation cost |
| Z₂–Zω, [single collapsing ψ notation](../../notes/logic/collapsing-ordinal-notation/README.md) | ✓ M global WF and PR presentation by finite certificates; ✓ L finite syntax, comparison, initial-cut transfer | ✓ L actual closed proof compiler and online reduction descent | ✓ M exact grade and union suprema, closure-defined terminal ψ | ✓ L literal empty-context object-PRA continuing-step descent and closed-source guard legality (Prop derivability; not materialized proof data) | ✓ L legal strict decrease for each compiled source step; ? sharp cost |

The [intrinsic Laver algebra library](../laver-algebras/README.md) contains the multiplication and rank theorems without dependencies on arithmetic or this interface. The [Laver arithmetic bridge](../laver-arithmetic-bridge/README.md) contains the substantial proof-to-algebra and weak-base arguments. The [thin Laver adapter](laver-436/LaverOrdinalAnalysisAdapter.lean) imports these existing results, packages intrinsic well-foundedness as a `Notation.WellFoundedSpec`, and instantiates the neutral `Derivation.ProofExistence` contract for actual typed/raw roots, and retains the literal object-PRA theorem type in a registry entry. It neither assumes nor constructs a stronger capability. The [prior exact release](https://github.com/Mira-Cult/math/tree/740df9cd08058788f9fa5498c60be143a45a6369/lean/algebraic-ordinal-analysis/replay) checked 2,238 modules and 54 joint roots before reorganization. See the bridge replay for the new layout.

The actual native macro checker, canonical syntax flags, least-receipt existence at a live query and `rootLocalPRA` were checked together in the compact eight-module source group. See its [source/evidence guide](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/source-endpoints/marker-address/README.md). The [new independent upper proof](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/source-endpoints/independent-upper/README.md) checks finite-kind typed-root Stock proof existence, including the original numerical marker comparison and explicit forward-typing/initial-trace certificates. The historical exact declaration adapter is not jointly replayed because the old source definitions are unavailable. The algebraic row is supported by the [revised manuscript, direct compiler and numerical theorem guide](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md). Its core marker code is a public optional graded-clocks module; the exact local object-PRA theorem bodies are now available in the complete current shared closure. The original contradiction-seed compiler now gives a separate calibrated paid-order descent by the exact primitive-recursive seat bridge. The generic native adapter is freshly kernel-checked; the historical Stock integration is source-audited, not jointly replayed. See the [paid-order endpoints](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/source-endpoints/original-seed-paid/README.md). A full PR producer of visible macro receipts is distinct from this paid trajectory and the local theorem. The [new physical graph chart](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/source-endpoints/physical-graph/README.md) has zero-receipt PR marks and a literal rootless intrinsic descent theorem for the original Stock checker; the exact joint replay passed 1,916 new modules plus one audit module. Its scope is separate from both visible-only and paid comparisons.

The classical rows use established ordinal analyses, not a claim that a generic proof object has already been packaged as a Lean structure. The standard Big Five ordinals and initial-segment results are listed in [Simpson's *Subsystems of Second Order Arithmetic*, IX.5](https://doi.org/10.1017/CBO9780511581007) (see also [his ordinal table, p. 13](https://sgslogic.net/t20/talks/uconn1504/talk.pdf#page=13)). For WKL₀, the relevant constructive conservation is W. Sieg, [*Fragments of arithmetic*](https://doi.org/10.1016/0168-0072(85)90030-2), Annals of Pure and Applied Logic 28 (1985), 33–71; see also Simpson, IX.3. For predicative and impredicative systems see [Schütte, *Proof Theory* (1977), sections on pure number theory, predicative analysis, and higher ordinals](https://doi.org/10.1007/978-3-642-66473-1), Buchholz and Schütte, *Proof Theory of Impredicative Subsystems of Analysis* (1988), and [Buchholz, *A new system of proof-theoretic ordinal functions* (1986)](https://doi.org/10.1016/0168-0072(86)90052-7). These references use specific induction and comprehension conventions; in particular Π¹₁-CA₀ is not full-induction Π¹₁-CA. For the Z₂–Zω row see the [exact public theorem and scope guide](../../notes/logic/arithmetic-clock-calibration/README.md).

### Actual remaining research questions versus implementation gaps

| Question | Mathematical status | Lean status |
|---|---|---|
| Conventional PA exact ordinal, primitive-recursive comparison, reduction and fundamental sequences | ✓ M established; see [Classical PA](#classical-peano-arithmetic). | Several checked pieces; the exact neutral adapter is incomplete. |
| Each Big Five's conventional proof-theoretic ordinal | ✓ M established (table above). | Not all classical literature results have checked adapter instances here. |
| Uniform induction through the exact ordinal in the theory itself | Not an open adapter task: it is unprovable in the ordinary consistent classical presentation (under the usual soundness/consistency hypotheses). | Express this as a separation theorem, not a missing positive capability. |
| Independent conventional notation comparison for the full native graded-clock hierarchy (tight effective rank-preserving map, not merely a ceiling) | **Open for the pointwise exact tight rank map**; the [single-collapse construction](../../notes/logic/collapsing-ordinal-notation/README.md) now gives an independent conventional notation with exact suprema and checked strict source descent, not a claim of equality of every clock position's rank. This is not a claim that no related external analysis exists. | No such uniform comparison witness is asserted here. |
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
| Intrinsic marker addresses (`GradedClocks.MarkerAddress`) | ✓ (strict linearity; same-grade typed-root source WO) | ✓ | — | — | ◐ (exact calibration on paper, independent upper checked for raw typed grammar) | ✓ (accepted local receipt descent) |
| Intrinsic physical graph addresses (`GradedClocks.GraphMarker`) | ✓ (all accepted paths; rootless class order paper-level) | ✓ | ✓ (literal PR mark transformer) | — | ◐ (exact grade and union cuts on paper) | ✓ (legal graph edges; literal original Stock object-PRA descent checked) |
| [Single collapsing notation](../finite-order-collapsing/README.md) | ◐ (checked finite notation and conditional WF transfer; complete mathematical proof) | ◐ (literal PR source-step, marker legality and comparison; finite certified presentation) | ✓ (actual closed derivations) | ◐ (source execution descent, not arbitrary sequent editing) | ◐ (exact suprema on paper) | ✓ (literal empty-context object-PRA monitor: continuing raw source/reply-prefix steps strictly decrease; stopped branches pass; closed-source guard legality separately) |

Exact source locators:

- [Automatic physical accounting](../operational-controller/README.md): `Auto.load`, `Auto.compile`, `Auto.genuineResult`, [`Auto.pays`, `Auto.directStatement`](../operational-controller/OperationalController/Physical/AutoPayment.lean), [`Auto.activeStatement`, `Strategy.publication_eq`](../operational-controller/OperationalController/Physical/PublicationAlias.lean), and [`Auto.ledger`](../operational-controller/OperationalController/Physical/AutoTicketLedger.lean). The interactive count and ordered motor projection use the selected `Window` and its execution receipt; `Window.execute` supplies the receipt for each stream. The native controller gives exact actual per-run accounting, not a finite bound depending only on the proof uniformly over all reply streams. No theory-neutral `HistoryAccounting` adapter instance is asserted by this row.

- [GradedClocks.MarkerAddress](../graded-clocks/GradedClocks/MarkerAddress.lean): literal PR comparator, canonical receipt paths, `localLiteralDescent`; independent of a WF hypothesis. [Local object-PRA source excerpts and exact compiler scope](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md).

- [graded-clocks-436](graded-clocks-436/OrdinalAnalysisAdapters436.lean): fixed-root accessibility `clockRoot`, literal rootless WF and linearity, typed exact PR comparator, checked finite and union source admission.
- [guarded-sequent-436](guarded-sequent-436/OrdinalAnalysisAdaptersGuarded436.lean): actual `stockCompiler`, `directCompiler`, `admittedNormalization`, retaining original admission. This is cut-freeness in the enriched target, not arbitrary same-budget normalization in the original source proof syntax.
- [editor-436](editor-436/OrdinalAnalysisAdaptersEditor436.lean): checked source admission and caller-selected exact scoped edit; no automatic edit search or metered normalization.
- [accounting-436](accounting-436/OrdinalAnalysisAdaptersAccounting436.lean): actual backed queue accounting, exact spend, empty-credit result and duplicate permission prohibition.
- [parameter-free-436](parameter-free-436/README.md): actual PR history presentation and ambient all-step accessibility of the parameter-free reader.
- [collapse-436](collapse-436/README.md): concrete first- and second-type native collapse operator capability instances (host-level preservation, with domain-parameterized higher support).
- [ordinal-analysis-mathlib](../ordinal-analysis-mathlib/README.md): exact cross-cutting reading-strategy ordinal minima for finite batches and single queries.
- [laver-ordinal-436](laver-ordinal-436/README.md): exact ordinary ordinal rank recursion, actor-to-class rank equality, fair-path history isomorphism, and fixed-quotient cut exhaustion.
- [laver-436](laver-436/LaverOrdinalAnalysisAdapter.lean): intrinsic rank quotient WF, typed/raw same-grade proof-existence registry and literal original-source object-PRA descent registry.
- [paid-scripts-436](paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean): local paid receipt histories, strict mark descent, exact PR comparator and answer, and port law. This is not whole-program resource or source compiler calibration.

The independent current algebraic proof closure is split into its intrinsic algebra package and arithmetic bridge. This is separate from the historical exact theory-calibration leaf and its old adapter. The graded-clock row concerns the clock machine and its rank ceilings; it is not a theorem identifying the supremum of the provable well-orders of a theory.

For the collapsing notation, the current public source has [literalDescentDerives](../finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRAGeometryProtocol.lean#L85), a literal empty-context PRA derivability theorem of strict comparison for continuing raw-source/reply-prefix/next-reply steps (stopped branches pass), and separately [literalClosedLegalityDerives](../finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRASemanticProtocol.lean#L85), closed-source guard legality. Both prove the actual Prop-valued object judgment via the model-completeness theorem; neither exports a materialized proof code, proves nonstopping from every contradiction proof, nor provides an object relative well-foundedness proof. The intrinsic original-checker endpoint [originalIntrinsicDescent](../laver-arithmetic-bridge/GraphMarkerOriginalDirect.lean#L44) is a literal calibrated original-source contradiction reduction. The new granular matrix distinguishes all these scopes.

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

## Optional capability profile extensions

The [additional contracts](CAPABILITIES.md#additional-contracts-theory-neutral-extension) distinguish object-relative well-foundedness, rule families and static width, conventional notation structure, raw proof-producing programs, exact pointwise rank comparisons, optimal strategies, and higher-type well-ordering operators. This table reports only the status of these **new dependent contracts**; it does not revise the published historical witness matrix above.

| Analysis/profile | Object-relative WF | All-legal/static-width & restriction benchmark | Fundamental sequences / exact rank maps | Uniform raw proof family / all-raw comparator | All-strategy optimum | Dilator / higher WOP |
|---|---|---|---|---|---|---|
| PA conventional ε₀ | — | — | ◐ existing E0.fund and cofinality, no new adapter | ◐ separate numerical presentations and proof-family results, not this new raw boundary | N/A (no reading task fixed) | — |
| Other Big Five classical analyses | — | — | ◐ established notation results; not new typed instances here | — | N/A (no reading task fixed) | — |
| Graded clock finite-order analysis | — (literal PRA descent is different) | ◐ public rooted/upper witnesses, not a new all-legal width/restriction instance | ◐ runtime limits and separate notation results, not exact rank-map instances | ◐ prior source and comparison endpoints | ◐ reading minima on paper, not StrategyOptimality instance | — |
| Intrinsic Laver analysis | — | ◐ existing scoped structural/rank proofs | ◐ separate class/order comparisons | ◐ original-seed PRA and PR comparator endpoints | N/A (no common reading protocol specified) | — |
| Finite-order collapsing notation | — | ◐ clock- and typed-cost-based proof endpoints | ◐ particular notation comparison and numerical markers | ◐ selected checked numerical marker endpoints | N/A (notation without a reading protocol) | ◐ existing WOP-level mathematical arguments; no new finite-support/higher-WOP instance asserted |
| Theory-neutral toy examples (not an analysis of a theory) | — | ✓ countdown all-legal (not a proof-width claim) | ✓ omegaSequence, generic rank/isomorphism transfer proofs | ✓ rawSuccessor boundary example (not theory proof generation) | — (generic agreement lemma only) | ✓ identityDilator, identityHigher_preserves |

Here ✓ refers to the core example or generic theorem explicitly identified in that cell. A ◐ refers to related existing evidence at its already described scope, not a newly instantiated contract. A dash is unpopulated, not a claim of mathematical impossibility. In particular, neither our relative WF nor higher WOP contracts are filled for any of the three finite-order analyses just by adding these types to Lean.


