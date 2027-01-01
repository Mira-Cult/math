# Using capabilities as typed dictionaries

Use `import OrdinalAnalysis.Capability` or a domain such as
`import OrdinalAnalysis.Capability.Notation`. Each capability ID has
one canonical full Lean name; for example,

```lean
#check OrdinalAnalysis.Capability.Notation.FundamentalSequence
#check OrdinalAnalysis.Capability.Reduction.CompiledTyping
#check OrdinalAnalysis.Capability.Justification.LiteralArithmeticDescent
```

These are real typed contracts. Some are propositions, others are
data such as a function/program and its correctness law. The name
itself does not assert evidence.

## Explicit and inferred operations

[OrdinalAnalysis.Adapters](OrdinalAnalysis/Adapters.lean) offers a thin,
opt-in interface using the same data contracts. The actual profile
contains the selected order, source/target judgment types, or other
input data. A key names theory, analysis and optional base to avoid
mixing analyses of the same theory. For an operation requiring a particular
calculus/weak base, the contract's actual target data fixes it; the
key's strings are only identity metadata.

For example, suppose a concrete module exports a decision dictionary
`D : OrdinalAnalysis.DecisionOps O` for an order `O`. The following
two forms select exactly the same comparator.

```lean
open OrdinalAnalysis
open OrdinalAnalysis.Adapters

-- Explicit dictionary:
-- compareExplicit D a b

-- In a local section, after selecting the actual order:
-- def profile : Profile ⟨"T", "chosen ordinal notation", none⟩ (Order Code) :=
--   ⟨O⟩
-- local instance : Provides profile DecisionOps :=
--   provide profile DecisionOps D
-- compare profile a b
```

The commented template uses whatever Code, O and D the consumer
already has. The [checked concrete consumer](../ordinal-analysis-adapters/granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean)
contains executable, fully typed versions: two calls to the published
literal rootless PR comparator, and two calls to the admitted guarded
cut-free compiler. Each gives the same evaluated value for the explicit
and local-instance form. Its selected numeric rootless comparison is
proved equivalent to the original mathematical order by
`rootlessNumericExact`.

The core [AdapterExamples.lean](OrdinalAnalysis/AdapterExamples.lean)
also executes ordinary and swapped comparison profiles of the same toy
theory, a fundamental-sequence lookup, and a toy checked compiler. It
checks that a local instance is absent after leaving its section and that a proof-only compiler-existence or proof-family instance cannot synthesize a data-producing dictionary. There
are no global instances searching for a theory name.

| Natural operation | Required data dictionary | Checked law |
|---|---|---|
| compare | DecisionOps (exact selected order) | compare_correct |
| compile | CompilerDictionary (CheckedCompiler on fixed source and target) | compile_exact, compile_sound |
| fundamental | FundamentalDictionary (Notation.FundamentalSequence) | fundamental_below |
| translate | TranslationDictionary (Derivation.SyntacticProofTranslation) | translate_sound |
| produceProof | ProofProducerDictionary (Derivation.UniformProofFamily) | produceProof_sound |
| selectExact | ExactRankDictionary (Calibration.ExactRankSelector, chosen realization family) | selectExact_sound, runExact for a deterministic computation backend |

Each operation has an Explicit counterpart taking that very dictionary.
The typeclass form needs `Provides profile Contract`. Ordinary instance
resolution cannot manufacture the dictionary from an unrelated proof
of existence or a different analysis.

A data-producing Lean function may itself be noncomputable. A checked
`#eval` demonstrates an actual Lean execution of the linked concrete
code; it is not proof of primitive recursiveness, total raw-code
realization, or materialization of a general Prop-valued object
derivation. Those remain distinct capability contracts. A Prop law can
be registered and retrieved as typed evidence, but it does not provide
a runtime dictionary unless its actual data are independently supplied.


## Exact rank selection and realization strength

The independent quantities are the legal typed name domain, admitted
program domain, their two rank maps and the rank equivalence. A
`Calibration.ExactRankSelector` gives the actual typed map, its exact rank
law and evidence in a supplied family `Realizes : (Name → Program) → Sort u`.
For example:

* `RealizationBackend.host`: only host selection data and rank law; no
  machine syntax, recursive computability or PR claim.
* `RealizationBackend.recursive C src dst`: the existing
  `GraphFunctionRealization` checked machine index and exact computation
  graph for every typed input, paired with determinism of the independently
  supplied computation presentation.
* `RealizationBackend.numerical N src dst`: the existing
  `TypedNumericalRealization` code and evaluation equation in the
  independently supplied numerical ABI. Calling this PR requires that
  the ABI really be a PR programming calculus.
* `RealizationBackend.objectCertifiedNumerical`: the same code plus a
  literal checked object proof of the supplied formula about its index.
  The actual formula, checker and soundness must justify the claimed
  strength.

These examples are not a closed hierarchy or extra selector IDs.
A different model can require its own evidence family. The transparent
`selectExact` operation returns the dictionary's selected typed output;
it is not a universal machine evaluator. The separate `runExact` theorem
ties the output of the deterministic computation backend to the rank
law. Host exact selection, existential cut exhaustion and cofinal
attainment remain different claims. The core toy examples evaluate both
the selected output and its admitted numerical code, and check the
host, numeric and certified variants.

## Negative evidence

`import OrdinalAnalysis.Refutation` provides `Adapters.Refutes profile Contract`: an actual refutation of every possible positive dictionary at that exact profile. It is constructively equivalent to `¬ Nonempty (Provides profile Contract)`, not to a failed instance search. For a fully fixed mathematical scope use `OrdinalAnalysis.Scoped.RefutedAt` from `OrdinalAnalysis.ScopedRefutation`. The `installRefutation` and `readRefutation` functions use precisely the same `Fixed` scope and contract as `install` and `read`. In the matrix a negative mark is independent of the positive witness count; open or inapplicable scopes are not refutations.
