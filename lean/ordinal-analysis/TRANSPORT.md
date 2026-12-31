# Reusing an analysis for a source fragment

The purpose is to avoid rebuilding an existing proof-to-runtime analysis
for every subtheory. This core imports no PA, Stock, Laver, collapsing
notation or large-cardinal library. A source proof translation is typed
data, not a string naming a theory-inclusion theorem.

## Parameters and independent laws

- `TransportSource S` specifies the actual smaller proof and judgment
  types, admission, inference, contradiction, normal-result predicate,
  and an ordinary admitted witness.
- `SourceTranslation D` supplies the actual proof map and judgment map.
  It need not preserve the identity of proof syntax; the exact hypotheses
  of each adapter theorem say which relations are preserved or reflected.
- `RuntimePolicy S` is a Boolean gate on the stronger view and labelled
  transition. The source restriction shares the underlying program,
  state, view, arm, port and reply types; there is no digit recoding,
  hidden state map or inserted step. If a separate simulation between
  different runtime carriers is required, this same-runtime restriction
  cannot replace that theorem.
- `fragment : D.Proof → S.Program → Prop` is separately nominated. To
  claim an epsilon-zero typed fragment, for example, use the actual
  simple-type program predicate and a verified proof-image theorem.
  Static type-height/width bounds use the existing `StaticWidth` contract.

All 11 new IDs are in `OrdinalAnalysis.Capability.Reduction`; see
[`SourceTransport.lean`](OrdinalAnalysis/Capability/SourceTransport.lean).

| Independent contract | Claim |
|---|---|
| SourceAdmissionPreserved | Every admitted small proof translates to an admitted strong proof. |
| SourceAdmissionReflected | Exact reverse admission for the nominated map (used for exact checker inheritance). |
| SourceInferenceCommutes | Exact Option-valued inference, including failed inference, commutes with judgment translation. |
| SourceJudgmentInjective | Equality of translated judgments reflects equality of original judgments. |
| SourceContradictionPreserved | Each contradiction under the smaller contradiction predicate is a stronger contradiction. |
| FragmentPreservingCompilation | Every admitted proof's actual compiled program is in the independently chosen fragment. |
| PolicyQuietRetention | Whenever the strong progress witness can use a quiet step, an allowed quiet step exists. |
| SourceTerminalLift | A terminal result has a corresponding translated smaller proof in the actual finished relation. |
| SourceNormalizationReflected | If a translated terminal result is normal, it is normal in the separately nominated smaller calculus. |
| PolicyReplyRetention | All originally legal replies at waiting invariant states survive, stronger than completeness for restricted replies. |
| PolicyDriverRetention | The selected contradiction driver's actual updates survive the gate. |

## Reusing a dependent partial compiler directly

`checkedCompiler` composes a `CheckedCompiler Large Out` with a proof
map `Small → Large`, retaining the exact dependent output type
`Out (translate p)`. Exact admission in both directions is required.
`guardedCheckedCompiler` instead uses the source's own exact Boolean
checker before compiling its translated proof; only forward admission
and the new output-fragment law are then needed. Thus malformed smaller
proofs cannot pass just because their images are admitted by the larger
calculus. Both cases return an actual checked partial compiler.
This also supports source-dependent typed reader outputs, before any
operational profile has been assembled.

## Which capabilities pull back?

[`Transport.lean`](OrdinalAnalysis/Transport.lean) defines an actual
weaker target and machine, not merely a wrapper asserting the same
ordinal. Compilation and initialization compose the strong operations
with the proof map. Machine update is the same strong update when the
gate accepts that label, otherwise no update. Target steps and reply
legality are restricted by the same gate; waiting, ownership,
consumption, state validity and quote are inherited unchanged. The
invariant also retains the original source admission. Source normality
is fixed independently, not defined by strong normality.

| Existing data/law | Pullback, and extra hypotheses |
|---|---|
| CompilationSpec | `compilation`: forward admittedness and the fragment law. |
| SourceSpec | `sourceCheck`: forward admittedness and reflection. |
| CertificateSpec | `certificate`: forward admittedness for initialization; preservation follows by same accepted update. |
| CorrespondenceSpec | `correspondence`: actual, both directions on restricted steps, waiting/ownership/freshness/consumption and all restricted legal replies. `legalReply_iff` additionally requires retention of all legal replies. A gate alone does not guarantee a waiting port has any surviving replies. |
| ProgressSpec | `progress`: quiet retention, terminal-image lift, normality reflection, exact inference, judgment injectivity and contradiction preservation. |
| OperationalSpec | `operational`: preceding laws plus the smaller source's own contradiction-admission law. |
| StaticWidth, ResourceReduction | `staticWidth`, `resourceReduction`: retain the translated proof's actual scan and launch, plus source-step inclusion for the same rule family. A bound in a different original resource measure is a separate estimate. |
| RankSpec | `rank`: reuse the actual order and quote data; a permitted update is a strict edge of that order. |
| DriverSpec | `driver`: contradiction preservation and actual driver-label retention. |
| UpperCalibration | `upper`: same original order and same upper bound; no claim about the smaller proof-theoretic ordinal. |
| LimitSpec | `limits`: original child data and comparison, plus all original legal replies survive; increasing/cofinal children of these marked ports only. |
| ExactCalibration | `exactOfCofinality` needs the smaller source's independent cofinal-attainment witness at the same ceiling. A smaller ceiling instead requires a new upper calibration as well. |

A literal object-base proof of a raw numerical claim, a certified
primitive-recursive realization of the new proof map, exact calibration
to a smaller independently specified ordinal and proof-level editing or
cost bounds do not follow from these local laws. The existing
fine-grained contracts for those remain applicable separately. Inclusion
of PA derivations in a stronger calculus is an excellent means of
reusing proof-to-program machinery, but not a proof that the smaller
subtheory has the stronger theory's ordinal or that every target proof
is a PA proof. A weaker source may be incomplete in the image; the
terminal-image and reflection hypotheses are deliberately not inferred.

## Executable operations and profile selection

A `Transport.Selection` fixes the actual upstream target/machine,
source data, translation, policy and fragment. Choose an
`Adapters.Profile` with an explicit adapter key representing that
selection. The `CompilerDictionary` and `RuntimeDictionary` are
proof-carrying contracts about the selected executable operations;
the algorithms live in the actual profile data, not in metadata.

```lean
-- Given selection s, checked compiler c, and source proof p:
Transport.compileExplicit s c p
-- Or with an explicit local dictionary for the selected profile:
local instance : Adapters.Provides profile Transport.CompilerDictionary :=
  Adapters.provide _ _ c
-- Transport.compile profile p
```

Use `updateExplicit` or a local `RuntimeDictionary` instance similarly.
No global search by source theory name selects among analyses.

[`TransportExamples.lean`](OrdinalAnalysis/TransportExamples.lean)
checks two concrete toy source profiles for one shared countdown
machine. One compiles numerical proofs to even programs with all
replies; the other compiles Boolean proofs to programs 0 or 2 with
a quiet-only policy. Both have full operational and strict-label
proofs; explicit and inferred calls evaluate to 8 and 2, respectively.
On state 1 and reply 37 the first performs its actual update to 0
and the second returns none. The latter is proved not to retain all
strong replies. A negative typeclass test verifies that the compiler
dictionary cannot synthesize exact calibration, and a separate
contradiction argument excludes an attainment-free calibration even
though the compiler is installed.

These are verified generic and toy examples, not a materialized
PA-to-ACA₀ bridge or a proof-theoretic analysis of any large-cardinal
extension. Such bridges may instantiate the same mechanism when
their exact source translation and fragment/retention theorems are supplied.
