# Complete ordinal-analysis capability guide

**240 separate contracts.** This guide explains every canonical ID in the [matrix](GRANULAR_MATRIX.md). Each entry gives its mathematical purpose and the exact Lean declaration, with all of its parameters and fields. It is a reference for implementers and readers, not a claim that any particular analysis satisfies all entries.

## How to read a capability

- The [mathematical / implementation / protocol classification](CAPABILITY_CATEGORIES.md) separates what is studied mathematically from the machinery used to certify it.
- An ID such as Calibration.ExactRankSelector is shorthand for OrdinalAnalysis.Capability.Calibration.ExactRankSelector.
- A proposition-valued structure or abbreviation is a law or existence claim. A data-valued structure can additionally supply an operation, e.g. a quotation, compiler, or program index. Lean data can still be noncomputable; an interpreted syntax and computation law are needed for executability.
- Parameters such as the source calculus, order, formula, runtime, numerical ABI, rank comparison, resource cost, and realization family are part of the claim. Two witnesses can satisfy the same contract with different parameters.
- The matrix's ✓ denotes an exact installed Lean witness and ● a scoped mathematical/source result. This guide describes the contracts themselves, not their coverage.
- Code blocks are excerpts from the actual source with its imports and namespace context omitted. Canonical aliases include the underlying declaration. The code is authoritative if a prose summary leaves a detail implicit.

### Common parameter types

| Type | Meaning |
|---|---|
| [Calculus, JudgmentPresentation, CalculusSemantics](../ordinal-analysis/OrdinalAnalysis/Derivations.lean) | Explicit proof data/checking, Prop-valued object derivability, and independently selected model semantics. |
| [Order, NumericABI](../ordinal-analysis/OrdinalAnalysis/Spec.lean) | Legal codes and strict comparison; a separately interpreted total numerical program syntax. |
| [Signature, Target, Machine, MachineEncoding, WeakBasePresentation](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Actual proof/runtime types, abstract transition semantics, implementation, its coding boundary, and object-base proof checker. |
| [ComputationPresentation, GraphFunctionRealization](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean) | A concrete machine/index evaluation relation and a witness of computation by that relation. |
| [CodeEncoding, RawFunctionRealization](../ordinal-analysis/OrdinalAnalysis/Realization.lean) | Canonical typed/raw codec and exact raw numerical behavior. |
| [NamedBase, FormulaMeaning](../ordinal-analysis/OrdinalAnalysis/Justification.lean) | Base presentation and literal formula-to-mathematics identification. |
| [RuleFamily](../ordinal-analysis/OrdinalAnalysis/Families.lean) | Independently specified indexed legal rule systems. |
| [ReadingProblem](../ordinal-analysis/OrdinalAnalysis/Strategies.lean) | Oracle, transcript, answer and correctness specification for strategy comparisons. |
| [OrderFunctor, HigherOperator](../ordinal-analysis/OrdinalAnalysis/Operators.lean) | Maps of orders and maps of such functors, with explicit laws. |
| [OrdinalNotation, OrdinalExpr](../ordinal-analysis/OrdinalAnalysis/Notation.lean) | A presentation and its type of legal names; ordinal assignments remain independent of syntax. |
| [OperatorSignature, OperatorTerm, OperatorInterpretation](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean) | A fixed typed constructor grammar and its structural interpretation, kept separate from the analyzed calculus. |
| [Registry](../ordinal-analysis/OrdinalAnalysis/Registry.lean) and [Adapters](../ordinal-analysis/OrdinalAnalysis/Adapters.lean) | How a particular analysis/profile supplies capability dictionaries and invokes supported operations. |

Jump to [Derivation](#derivation) · [Justification](#justification) · [Notation](#notation) · [Reduction](#reduction) · [Calibration](#calibration) · [Realization](#realization) · [Strategy](#strategy) · [Operator](#operator) · [Resource](#resource) · [Strength](#strength)

## Derivation

34 contracts. What counts as a proof, how judgment and formula syntax are interpreted, and how actual proof data is moved between calculi. A proof in Prop, existence of proof data, and a computable proof producer are separate.

### Derivation.CheckerAccepts

A successful Boolean proof check implies that the submitted proof data is accepted for the specified judgment. This is checker soundness at the syntactic level, not truth in a model.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L135-L136)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.CheckerAccepts (C : Calculus) :=
  ∀ p j, C.checks p j = true → C.accepts p j
```

</details>

### Derivation.CheckerExact

Both directions of checker correctness: accepted proof data is recognized, and recognized data is accepted. It bundles the two separately named checker laws.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L141-L143)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Derivation.CheckerExact (C : Calculus) : Prop where
  sound : Capability.Derivation.CheckerAccepts C
  complete : Capability.Derivation.CheckerRecognizes C
```

</details>

### Derivation.CheckerHostSound

A successful check implies an independently specified host judgment. It links the actual checker to the intended host-level assertion rather than merely to a syntactic acceptance predicate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L150-L151)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.CheckerHostSound (C : Calculus) (host : C.Judgment → Prop) :=
  ∀ p j, C.checks p j = true → host j
```

</details>

### Derivation.CheckerRecognizes

Every proof datum satisfying the calculus's acceptance relation gets a successful Boolean check. This is the converse of CheckerAccepts and does not imply that valid judgments have proofs.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L138-L139)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.CheckerRecognizes (C : Calculus) :=
  ∀ p j, C.accepts p j → C.checks p j = true
```

</details>

### Derivation.ClosedFormulaMeaning

For each nominated model, truth of a formula agrees with truth of the corresponding closed judgment. This makes formula syntax and sequent or judgment syntax interoperable without identifying them by fiat.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L181-L183)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ClosedFormulaMeaning (C : Calculus) (S : CalculusSemantics C)
    (models : S.Model → Prop) :=
  ∀ m f, models m → (S.formula m f ↔ S.judgment m (C.closed f))
```

</details>

### Derivation.ClosedTranslation

Formula translation followed by formation of a closed target judgment agrees with translating the closed source judgment. It is a syntactic commutation law, not derivability transfer.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L240-L242)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ClosedTranslation (S T : Calculus) (f : S.Formula → T.Formula)
    (j : S.Judgment → T.Judgment) :=
  ∀ a, j (S.closed a) = T.closed (f a)
```

</details>

### Derivation.DerivationReification

Produces actual object proof data from a host derivation datum in Type, with an acceptance theorem. It supports extraction from structured derivations; numerical implementation is a separate contract.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L167-L169)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Derivation.DerivationReification (C : Calculus) (Host : C.Judgment → Type) where
  reify : (j : C.Judgment) → Host j → C.Proof
  accepted : ∀ j d, C.accepts (reify j d) j
```

</details>

### Derivation.DerivationSound

Every accepted object proof entails a specified host judgment. Unlike CheckerHostSound, the premise is the mathematical acceptance relation rather than a Boolean checker result.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L147-L148)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.DerivationSound (C : Calculus) (host : C.Judgment → Prop) :=
  ∀ p j, C.accepts p j → host j
```

</details>

### Derivation.FixedModelSoundness

Accepted derivations are true in one selected model under the given judgment interpretation. This does not establish validity in every model or any completeness theorem.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L199-L200)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.FixedModelSoundness (C : Calculus) (S : CalculusSemantics C) (m : S.Model) :=
  Capability.Derivation.DerivationSound C (S.judgment m)
```

</details>

### Derivation.FormulaSemanticPreservation

Under a chosen formula map and model map, source formula truth implies target formula truth. This is about individual models and formulas, not proof transformation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L279-L282)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.FormulaSemanticPreservation {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Formula → T.Formula) :=
  ∀ m f, A.formula m f → B.formula (modelMap m) (map f)
```

</details>

### Derivation.FormulaSemanticReflection

Truth of the mapped formula in the mapped model implies truth of the original formula in the source model. This converse is not automatic from preservation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L284-L287)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.FormulaSemanticReflection {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Formula → T.Formula) :=
  ∀ m f, B.formula (modelMap m) (map f) → A.formula m f
```

</details>

### Derivation.FragmentConservation

For judgments in a specified source fragment, derivability of the translated judgment in the target implies source derivability. It is restricted conservativity, not a claim about every judgment or executable proof extraction.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L252-L254)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.FragmentConservation (S T : Calculus) (map : S.Judgment → T.Judgment)
    (fragment : S.Judgment → Prop) :=
  ∀ j, fragment j → T.Derivable (map j) → S.Derivable j
```

</details>

### Derivation.HostCompleteness

Each independently established host judgment has some accepted object proof. The existential result does not supply an algorithm or a proof datum in Type.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L155-L156)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.HostCompleteness (C : Calculus) (host : C.Judgment → Prop) :=
  ∀ j, host j → C.Derivable j
```

</details>

### Derivation.HostReification

Supplies an object-proof producer from a proof of a host proposition and an acceptance law. Classical choice may implement this witness; computability or concrete proof bytes require separate evidence.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L161-L163)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Derivation.HostReification (C : Calculus) (host : C.Judgment → Prop) where
  reify : (j : C.Judgment) → host j → C.Proof
  accepted : ∀ j h, C.accepts (reify j h) j
```

</details>

### Derivation.ImplicitObjectCompleteness

The host judgment implies derivability in a separately nominated Prop-valued object calculus. This needs neither a coded proof type nor a materialized proof.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L83-L84)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ImplicitObjectCompleteness (P : JudgmentPresentation) (host : P.Judgment → Prop) :=
  ∀ j, host j → P.derives j
```

</details>

### Derivation.ImplicitObjectSoundness

A derivation in the specified Prop-valued object proof relation entails the host judgment. It distinguishes a literal object theorem from a host-level substitute.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L80-L81)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ImplicitObjectSoundness (P : JudgmentPresentation) (host : P.Judgment → Prop) :=
  ∀ j, P.derives j → host j
```

</details>

### Derivation.JudgmentSemanticPreservation

Truth of a source judgment in a model implies truth of its translation in the mapped model. Useful for sequent translations whose judgment interpretation is not just single-formula truth.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L269-L272)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.JudgmentSemanticPreservation {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Judgment → T.Judgment) :=
  ∀ m j, A.judgment m j → B.judgment (modelMap m) (map j)
```

</details>

### Derivation.JudgmentSemanticReflection

Truth of a translated judgment in the mapped model implies truth of the original judgment. Together with preservation it yields equivalence for the chosen model map.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L274-L277)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.JudgmentSemanticReflection {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Judgment → T.Judgment) :=
  ∀ m j, B.judgment (modelMap m) (map j) → A.judgment m j
```

</details>

### Derivation.LiteralObjectDerivation

A proof that the exact nominated object judgment is derivable in its own Prop-valued calculus. For example, an actual PRA Derives theorem; this alone does not print a concrete proof code.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L77-L78)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.LiteralObjectDerivation (P : JudgmentPresentation) (j : P.Judgment) :=
  P.derives j
```

</details>

### Derivation.LiteralProof

Actual proof data together with successful checking for one fixed judgment in a named calculus. It is stronger as data than mere derivability or proof existence, but not by itself a numerical program.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L45-L46)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.LiteralProof (C : Calculus) (j : C.Judgment) :=
  ObjectProof C.checks j
```

</details>

### Derivation.LiteralProofExists

Asserts that some literal checked proof of a given judgment exists. The result is a proposition, not the checked proof value itself.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L224-L225)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.LiteralProofExists (C : Calculus) (j : C.Judgment) :=
  Nonempty (Capability.Derivation.LiteralProof C j)
```

</details>

### Derivation.MaterializationComplete

Every derivable judgment in the nominated implicit relation has accepted proof data in the coded calculus. It bridges Prop-valued derivations to existence of materialized proof data.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L91-L92)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.MaterializationComplete (C : Calculus) (derives : C.Judgment → Prop) :=
  ∀ j, derives j → C.Derivable j
```

</details>

### Derivation.MaterializationSound

Accepted explicit proof data implies the corresponding implicit derivability judgment. This is the reverse materialization bridge and does not make the implicit relation decidable.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L88-L89)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.MaterializationSound (C : Calculus) (derives : C.Judgment → Prop) :=
  ∀ p j, C.accepts p j → derives j
```

</details>

### Derivation.ObjectProof

A datum of the supplied proof type that passes the supplied Boolean checker on the fixed claim. The generic contract makes no assumption about which object theory or encoding is used.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L18-L18)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ObjectProof := @OrdinalAnalysis.ObjectProof
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L74-L77)

```lean
structure ObjectProof {Formula : Type u} {Proof : Type v}
    (checks : Proof → Formula → Bool) (claim : Formula) where
  proof : Proof
  accepted : checks proof claim = true
```

</details>

### Derivation.ProofExistence

For each accepted input there exists a result satisfying the input-dependent target specification. It states existence without supplying a particular transformation function.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L15-L15)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ProofExistence := @OrdinalAnalysis.ProofExistence
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L44-L46)

```lean
structure ProofExistence (I : Type u) (J : Type v)
    (accepted : I → Prop) (result : I → J → Prop) : Prop where
  sound : ∀ i, accepted i → ∃ j, result i j
```

</details>

### Derivation.ProofFamily

For every index there exists accepted proof data for the independently specified indexed formula. It is a family of existence theorems, not a uniform proof printer. The [original closed parameter-free reader instance](buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/ReadyOriginalHistoryFamily.lean#L15) is indexed by exact original typing derivations and uses the original Π¹₁-CA₀ Hilbert checker; proof existence does not provide an executable printer.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L21-L21)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ProofFamily := @OrdinalAnalysis.ProofFamily
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Calibration.lean#L31-L33)

```lean
structure ProofFamily {Index : Type u} {Formula : Type v} {Proof : Type w}
    (accepted : Proof → Formula → Prop) (formula : Index → Formula) : Prop where
  existsProof : ∀ i, ∃ p, accepted p (formula i)
```

</details>

### Derivation.ProofTransformation

A function on proof or input data with a theorem that accepted inputs yield valid outputs. A computable or primitive-recursive implementation of that function is separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L12-L12)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.ProofTransformation := @OrdinalAnalysis.ProofTransformation
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L38-L41)

```lean
structure ProofTransformation (I : Type u) (J : Type v)
    (accepted : I → Prop) (result : J → Prop) where
  transform : I → J
  sound : ∀ i, accepted i → result (transform i)
```

</details>

### Derivation.SemanticCompleteness

Validity in all models satisfying the selected model predicate implies derivability in the specified calculus. It is not completeness for truth in one preferred standard model.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L193-L195)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.SemanticCompleteness (C : Calculus) (S : CalculusSemantics C)
    (models : S.Model → Prop) :=
  Capability.Derivation.HostCompleteness C (CalculusSemantics.Validity C S models)
```

</details>

### Derivation.SemanticSoundness

Derivability implies validity in every model in the selected class. Soundness in one fixed model is separately available.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L189-L191)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.SemanticSoundness (C : Calculus) (S : CalculusSemantics C)
    (models : S.Model → Prop) :=
  Capability.Derivation.DerivationSound C (CalculusSemantics.Validity C S models)
```

</details>

### Derivation.SourceAdmissionExact

The executable source admission check accepts precisely the proofs satisfying the independently specified target source predicate. This fixes the actual accepted input domain.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L23-L24)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.SourceAdmissionExact {S : Signature} (T : Target S) (check : S.Source → Bool) : Prop :=
  ∀ p, check p = true ↔ T.source p
```

</details>

### Derivation.SyntacticPreservation

Source derivability entails target derivability after translating judgments. It does not necessarily supply a proof-producing function.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L244-L245)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.SyntacticPreservation (S T : Calculus) (map : S.Judgment → T.Judgment) :=
  ∀ j, S.Derivable j → T.Derivable (map j)
```

</details>

### Derivation.SyntacticProofTranslation

An actual map taking source proof data and its judgment to target proof data, with acceptance preservation. Stronger operational content than the existential implication SyntacticPreservation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L256-L258)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Derivation.SyntacticProofTranslation (S T : Calculus) (map : S.Judgment → T.Judgment) where
  transform : S.Proof → S.Judgment → T.Proof
  sound : ∀ p j, S.accepts p j → T.accepts (transform p j) (map j)
```

</details>

### Derivation.SyntacticReflection

Target derivability of a translated judgment entails derivability of the source judgment. Unlike fragment conservation, it ranges over the whole nominated source judgment type.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L247-L248)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Derivation.SyntacticReflection (S T : Calculus) (map : S.Judgment → T.Judgment) :=
  ∀ j, T.Derivable (map j) → S.Derivable j
```

</details>

### Derivation.UniformProofFamily

An actual function producing proof data for each indexed formula, together with its acceptance theorem. Numerical proof-family realization provides a separate coded implementation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L12-L15)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Derivation.UniformProofFamily {Index : Type u} {Formula : Type v} {Proof : Type w}
    (accepted : Proof → Formula → Prop) (formula : Index → Formula) where
  produce : Index → Proof
  accepted : ∀ i, accepted (produce i) (formula i)
```

</details>

## Justification

14 contracts. What the host mathematics or a nominated weak object theory actually proves. A relative-WF implication is not a proof of its premise. The base, exact formula, checker, and interpretation are inputs, not inferred from the theory name.

### Justification.BaseImplication

A checked proof datum of the literal implication in a named base calculus. It does not include a proof of its premise, nor assume that the base is sound.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L40-L42)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Justification.BaseImplication (B : NamedBase)
    (premise conclusion : B.presentation.Formula) :=
  Capability.Justification.BaseProof B (B.implies premise conclusion)
```

</details>

### Justification.BaseProof

An accepted proof datum of a fixed formula in the selected named base theory. The base name is metadata; its checker and formulas determine the actual proof obligation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L36-L37)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Justification.BaseProof (B : NamedBase) (formula : B.presentation.Formula) :=
  ObjectProof B.presentation.checks formula
```

</details>

### Justification.FormulaMeaning

Truth of the nominated object formula is equivalent to the separately specified mathematical claim. This prevents replacing the intended theorem by a trivially provable unrelated formula.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L31-L33)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.FormulaMeaning {F : Type} (truth : F → Prop)
    (formula : F) (claim : Prop) : Prop where
  exact : truth formula ↔ claim
```

</details>

### Justification.ImplicationSemantics

The base's syntactic implication has exactly the semantic meaning of host implication for the supplied truth predicate. This is needed when transporting a literal base implication to a mathematical theorem.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Justification.lean#L18-L19)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Justification.ImplicationSemantics (B : NamedBase) (truth : B.presentation.Formula → Prop) : Prop :=
  ∀ p q, truth (B.implies p q) ↔ (truth p → truth q)
```

</details>

### Justification.ImplicitRelativeWF

The specified Prop-valued object calculus derives a formula whose meaning is that a fixed principle implies well-foundedness of the nominated order. It is a literal relative proof without a materialized proof datum.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L109-L113)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.ImplicitRelativeWF {Code : Type} (P : JudgmentPresentation)
    (O : Order Code) (principle : Prop) (truth : P.Formula → Prop)
    (formula : P.Formula) : Prop where
  meaning : Capability.Justification.FormulaMeaning truth formula (principle → WellFoundedSpec O)
  derivation : P.derives (P.closed formula)
```

</details>

### Justification.LiteralArithmeticDescent

The object calculus derives the exact arithmetical statement that every accepted contradiction code yields strict descent at consecutive numerical stages. Well-foundedness, executable program realization and proof-code materialization are separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L99-L104)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.LiteralArithmeticDescent (P : JudgmentPresentation)
    (formula : P.Formula) (truth : P.Formula → Prop)
    (accept : Nat → Bool) (mark : Nat → Nat → Nat) (before : Nat → Nat → Bool) : Prop where
  meaning : Capability.Justification.FormulaMeaning truth formula
    (∀ p n, accept p = true → before (mark p (n+1)) (mark p n) = true)
  derivation : P.derives (P.closed formula)
```

</details>

### Justification.ObjectCheckerSound

Every formula accepted by the named base's proof checker is true under the chosen semantics. This is an explicit base soundness assumption or theorem, not inferred from a theory label.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Justification.lean#L12-L13)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Justification.ObjectCheckerSound (B : NamedBase) (truth : B.presentation.Formula → Prop) : Prop :=
  ∀ p f, B.presentation.checks p f = true → truth f
```

</details>

### Justification.ObjectDilatorPreservation

A literal object-base proof of the nominated implication expressing that a higher operator preserves the specified well-ordering principle. It fixes the formula and semantic meaning rather than asserting ordinary host preservation alone.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L156-L161)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.ObjectDilatorPreservation (B : NamedBase) (P : HigherOperator.{u})
    (D : OrderFunctor.{u}) (truth : B.presentation.Formula → Prop)
    (premise conclusion : B.presentation.Formula) where
  premiseMeaning : Capability.Justification.FormulaMeaning truth premise (Nonempty (Capability.Operator.DilatorSpec D))
  conclusionMeaning : Capability.Justification.FormulaMeaning truth conclusion (Nonempty (Capability.Operator.DilatorSpec (P.obj D)))
  derivation : Capability.Justification.BaseImplication B premise conclusion
```

</details>

### Justification.ObjectRelativeWF

Includes a checked object proof of premise implies conclusion, together with exact semantic identifications of the premise as a principle and the conclusion as well-foundedness of a fixed order. The principle itself is not proved here.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L47-L52)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.ObjectRelativeWF {Code : Type u} (B : NamedBase) (O : Order Code)
    (principle : Prop) (truth : B.presentation.Formula → Prop)
    (premise conclusion : B.presentation.Formula) where
  premiseMeaning : Capability.Justification.FormulaMeaning truth premise principle
  conclusionMeaning : Capability.Justification.FormulaMeaning truth conclusion (WellFoundedSpec O)
  derivation : Capability.Justification.BaseImplication B premise conclusion
```

</details>

### Justification.ObjectWF

A checked proof of a formula whose exact meaning is unconditional well-foundedness of the nominated order. Stronger than conditional relative justification; requires a theory that can state the formula. Concrete instance: For every closed original parameter-free reader with an actual typing derivation and every primitive-recursive ternary operator, the [literal Π¹₁-CA₀ object-WF dictionary](buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/ReadyOriginalHistoryCapability.lean#L27) proves well-foundedness of its exact padded history comparator on all natural-number codes. The [proof family](buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/ReadyOriginalHistoryFamily.lean#L15) supplies existence of accepted Hilbert certificates, indexed by the program, term, type and actual typing derivation. The dictionary selects proof data noncomputably; neither an executable or primitive-recursive proof printer nor cofinal calibration of the whole theory follows.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L56-L59)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.ObjectWF {Code : Type u} (B : NamedBase) (O : Order Code)
    (truth : B.presentation.Formula → Prop) (formula : B.presentation.Formula) where
  meaning : Capability.Justification.FormulaMeaning truth formula (WellFoundedSpec O)
  derivation : Capability.Justification.BaseProof B formula
```

</details>

### Justification.RelativeWellFoundedness

A host mathematical implication from a specified principle to well-foundedness of the fixed legal comparison. No literal base derivation or proof of the premise is implied.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L10-L12)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.RelativeWellFoundedness {Code : Type u} (O : Order Code)
    (principle : Prop) : Prop where
  transfer : principle → WellFoundedSpec O
```

</details>

### Justification.UniformTheoryHierarchy

A single master order with grade cuts and nested stage cuts, all exhausting their corresponding order; for each grade and fixed stage, an actual object proof of well-foundedness in the nominated corresponding theory with exact formula meaning. This is not an object proof of the whole union. Numerical realization and source-to-notation embeddings are separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L224-L233)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.UniformTheoryHierarchy
    {Code : Type u} (O : Order Code) (grade : Nat → Code → Prop)
    (cut : Nat → Nat → Code → Prop)
    (base : Nat → NamedBase)
    (truth : (k : Nat) → (base k).presentation.Formula → Prop)
    (formula : (k : Nat) → Nat → (base k).presentation.Formula) where
  grades : Capability.Notation.InitialSegmentExhaustion O grade
  cuts : ∀ k, Capability.Notation.InitialSegmentExhaustion (O.cut (grade k)) (cut k)
  cutProof : ∀ k n, Capability.Justification.ObjectWF
    (base k) (O.cut (cut k n)) (truth k) (formula k n)
```

</details>

### Justification.ObjectOperatorPreservation

One exact object-base formula and derivation verifies preservation of well-ordering by the fixed type-one order operator uniformly over all admissible coded inputs in the nominated family. The base and family are parameters. This is stronger than externally choosing a separate proof for each fixed argument; the whole exact target norm cannot be uniformly proved well-founded in that target. In the ACA₀ example, the [uniform exponentiation dictionary](aca0-wop-436/OrdinalAnalysisAdaptersACA0WOP436/Dictionary.lean#L23) fixes the independently defined ordinary exponent-word functor ω^X and all coded strict linear orders. It has the exact source-formula interpretation and a checked original Hilbert certificate obtained by noncomputable reification. It does not give a general operator-preservation scheme for ACA₀ or a uniform executable proof printer.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Conventional.lean#L205-L211)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.ObjectOperatorPreservation
    {Input : Type w} (base : NamedBase) (F : OrderFunctor.{v})
    (input : Input → RelationalOrder.{v}) (admissible : Input → Prop)
    (truth : base.presentation.Formula → Prop) (formula : base.presentation.Formula) where
  meaning : Capability.Justification.FormulaMeaning truth formula
    (∀ i, admissible i → WellFounded (input i).lt → WellFounded (F.obj (input i)).lt)
  derivation : Capability.Justification.BaseProof base formula
```

</details>

### Justification.ObjectReflectionCalibration

Literal proof objects for both directions of the fixed reflection equivalence in a named base, with exact meanings for the two formulas under a nominated base semantics. A sound base transfers the two checked derivations to the external ReflectionCalibration contract; neither direction proves the reflection principle itself.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L27-L36)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Justification.ObjectReflectionCalibration
    {Formula : Type u} (B : NamedBase)
    (provable fragment truth : Formula → Prop) (assertion : Prop)
    (baseTruth : B.presentation.Formula → Prop)
    (clockFormula reflectionFormula : B.presentation.Formula) where
  clockMeaning : Capability.Justification.FormulaMeaning baseTruth clockFormula assertion
  reflectionMeaning : Capability.Justification.FormulaMeaning baseTruth reflectionFormula
    (UniformReflection provable fragment truth)
  forward : Capability.Justification.BaseImplication B clockFormula reflectionFormula
  backward : Capability.Justification.BaseImplication B reflectionFormula clockFormula
```

</details>

## Notation

28 contracts. The legal carrier and strict relation, decision tests, maps between presentations, fundamental sequences and semantically specified operations. An embedding, an isomorphism, and equality of ordinal suprema are different.

### Notation.CofinalEmbedding

An injective, comparison-exact map between two specified relations whose image is cofinal in the target. This gives a structural comparison rather than just equality of scalar suprema.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L19-L19)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.CofinalEmbedding := @OrdinalAnalysis.CofinalEmbedding
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L81-L84)

```lean
structure CofinalEmbedding {A : Type u} {B : Type v}
    (r : A → A → Prop) (s : B → B → Prop) where
  strictEmbedding : StrictEmbedding r s
  cofinal : ∀ b, ∃ a, b = strictEmbedding.embed a ∨ s b (strictEmbedding.embed a)
```

</details>

### Notation.ComparisonCheckExact

The Boolean comparison agrees with the mathematical strict order on pairs of legal codes. It intentionally imposes no behavior on malformed codes.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L30-L31)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.ComparisonCheckExact {Code : Type u} (O : Order Code) (check : Code → Code → Bool) : Prop :=
  ∀ a b, O.legal a → O.legal b → (check a b = true ↔ O.before a b)
```

</details>

### Notation.ComparisonPreserved

The map sends every source strict comparison to a target strict comparison. This is the forward direction only; no injectivity, reflection or cofinality is implied.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L68-L69)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.ComparisonPreserved {A : Type u} {B : Type v} (r : A → A → Prop) (s : B → B → Prop) (map : A → B) : Prop :=
  ∀ a b, r a b → s (map a) (map b)
```

</details>

### Notation.ComparisonReflected

A strict target comparison between mapped elements implies the original source comparison. The reverse direction is independently useful when checking that a translation has not collapsed or distorted order.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L74-L75)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.ComparisonReflected {A : Type u} {B : Type v} (r : A → A → Prop) (s : B → B → Prop) (map : A → B) : Prop :=
  ∀ a b, s (map a) (map b) → r a b
```

</details>

### Notation.FundamentalBelow

Every sequence value at a declared limit name lies strictly below that name. This is the first fundamental-sequence law, separate from increase and cofinality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L86-L87)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.FundamentalBelow {Code : Type u} (O : Order Code) (isLimit : O.Carrier → Prop) (seq : O.Carrier → Nat → O.Carrier) : Prop :=
  ∀ a n, isLimit a → O.lt (seq a n) a
```

</details>

### Notation.FundamentalCofinal

Every predecessor of a declared limit is below or equal to some term of its nominated sequence. This ensures the sequence approaches the whole limit rather than a smaller cut.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L98-L99)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.FundamentalCofinal {Code : Type u} (O : Order Code) (isLimit : O.Carrier → Prop) (seq : O.Carrier → Nat → O.Carrier) : Prop :=
  ∀ a b, isLimit a → O.lt b a → ∃ n, b = seq a n ∨ O.lt b (seq a n)
```

</details>

### Notation.FundamentalIncreasing

At a declared limit, later natural-number indices give strictly larger sequence terms. This is stronger than weak monotonicity and is separate from cofinality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L92-L93)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.FundamentalIncreasing {Code : Type u} (O : Order Code) (isLimit : O.Carrier → Prop) (seq : O.Carrier → Nat → O.Carrier) : Prop :=
  ∀ a m n, isLimit a → m < n → O.lt (seq a m) (seq a n)
```

</details>

### Notation.FundamentalSequence

Supplies an actual sequence function on legal notation names and the below, strict increase and cofinality laws at a fixed limit predicate. Neither the limit classifier nor computable realization follows just from this record.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L40-L45)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.FundamentalSequence {Code : Type u} (O : Order Code)
    (isLimit : O.Carrier → Prop) where
  sequence : O.Carrier → Nat → O.Carrier
  below : ∀ a n, isLimit a → O.lt (sequence a n) a
  increasing : ∀ a m n, isLimit a → m < n → O.lt (sequence a m) (sequence a n)
  cofinal : ∀ a b, isLimit a → O.lt b a → ∃ n, b = sequence a n ∨ O.lt b (sequence a n)
```

</details>

### Notation.HostEmbeddingExists

Asserts existence of an exact strict embedding between the nominated source and target relations. It does not select an effective map.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L50-L51)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.HostEmbeddingExists {A : Type u} {B : Type v}
    (r : A → A → Prop) (s : B → B → Prop) := Nonempty (StrictEmbedding r s)
```

</details>

### Notation.IndexedOrdinalGeneration

The legal closed terms are precisely the well-defined finite applications in a specified countable numerical alphabet, whose labels have individually finite but potentially unbounded arity. Each primitive receives only its numerical label and the actual finite tuple of ordinary values, with a partial structural interpretation. The value assigned to a legal term agrees with this interpretation. The corresponding open expression grammar supports variables and exact substitution. Canonical equality, effective comparison, and ordinal well-foundedness are separate contracts; the alphabet’s mathematical independence is not asserted merely from its type.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/IndexedOrdinal.lean#L85-L89)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.IndexedOrdinalGeneration {S : IndexedOrdinalSignature}
    {Value : Type v} (I : IndexedOrdinalInterpretation S Value)
    (O : Order (IndexedOrdinalTerm S)) (value : O.Carrier → Value) : Prop where
  domain : ∀ t, O.legal t ↔ ∃ a, I.Denotes (fun x : Empty => nomatch x) t a
  valueExact : ∀ t : O.Carrier, I.Denotes (fun x : Empty => nomatch x) t.val (value t)
```

</details>

### Notation.InitialSegmentExhaustion

The chosen stage predicates define increasing downward-closed subsets of the same legal code domain and comparator, whose union is every legal term. Each cut order uses the actual same comparison. Well-founded fixed cuts imply ambient well-foundedness of the union.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L189-L194)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.InitialSegmentExhaustion {Code : Type u}
    (O : Order Code) (cut : Nat → Code → Prop) : Prop where
  subset : ∀ n a, cut n a → O.legal a
  nested : ∀ n m, n ≤ m → ∀ a, cut n a → cut m a
  initial : ∀ n a b, O.legal a → cut n b → O.before a b → cut n a
  exhaustive : ∀ a, O.legal a → ∃ n, cut n a
```

</details>

### Notation.IntrinsicOperatorGeneration

The actual notation uses the free closed terms of a fixed finite many-sorted ordinal-operator signature, with structural interpretation, canonical legal terms, normalization exactly on meaningful terms, exact value equality and comparison. Independence of the primitive basis is a mathematical/source-audit obligation, not an asserted Boolean. The target theory/clock is not an argument to the grammar.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L165-L180)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.IntrinsicOperatorGeneration
    {G : OperatorSignature} (I : OperatorInterpretation.{u} G)
    (s : Fin G.sortCount) {Value : Type v}
    (value : I.Value s → Option Value) (before : Value → Value → Prop)
    (O : Order (OperatorTerm G s)) where
  normalize : OperatorTerm G s → Option (OperatorTerm G s)
  domain : ∀ t, (normalize t).isSome = (value (I.eval t)).isSome
  normal : ∀ t u, normalize t = some u → O.legal u
  legalExact : ∀ t, O.legal t ↔ normalize t = some t
  valuePreserved : ∀ t u, normalize t = some u →
    value (I.eval u) = value (I.eval t)
  canonicalEquality : ∀ t u, O.legal t → O.legal u →
    (value (I.eval t) = value (I.eval u) ↔ t = u)
  compare : ∀ t u a b, O.legal t → O.legal u →
    value (I.eval t) = some a → value (I.eval u) = some b →
    (O.before t u ↔ before a b)
```

</details>

### Notation.AggregateOperatorGeneration

A finite signature-and-rule grammar generates one aggregate by joining potentials before rule application. Every nominated source expression has a bounded formation; the dependent witness relation supplies actual embeddings of source orders into the synthesized aggregate stage. Missing stages remain absent. This is not an extensional canonical normal-form criterion, a numerical realization, object-theory well-foundedness, or single-master initial grade hierarchy.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Aggregate.lean#L424-L433)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.AggregateOperatorGeneration
    {S : Type u} {F : Aggregate.Formation.{u,v} S}
    (A : Aggregate.Algebra.{u,v,w,z,q} F) (root : S)
    (Term : Type u) (denote : Term → A.Source root)
    (sourceOrder : A.Source root → RelationalOrder.{v})
    (potentialOrder : A.Potential root → RelationalOrder.{v}) where
  locate : (t : Term) → (b : Nat) × Aggregate.Derivation F b b root
  evaluation : ∀ t, A.evaluate (locate t).1 (locate t).2 = denote t
  embedding : ∀ a p, A.Related root a p →
    RelationalEmbedding (sourceOrder a) (potentialOrder p)
```

</details>

### Notation.LegalCheckExact

A Boolean test recognizes precisely the legal notation codes, including rejection of illegal codes. It is a domain test, not a comparison or termination theorem.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L24-L25)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.LegalCheckExact {Code : Type u} (O : Order Code) (check : Code → Bool) : Prop :=
  ∀ a, check a = true ↔ O.legal a
```

</details>

### Notation.MapCofinal

The image of a given map is unbounded in the target relation in the specified weak sense: each target element lies below or equals an image element. No order-preservation property is included.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L80-L81)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.MapCofinal {A : Type u} {B : Type v} (s : B → B → Prop) (map : A → B) : Prop :=
  ∀ b, ∃ a, b = map a ∨ s b (map a)
```

</details>

### Notation.MapInjective

Equal images of source elements imply equal source elements. This preserves distinct names independently of any comparison law.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L62-L63)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.MapInjective {A : Type u} {B : Type v} (map : A → B) : Prop :=
  ∀ a b, map a = map b → a = b
```

</details>

### Notation.NotationOperation

Supplies a partial operation on nominated inputs with output a legal notation, exact domain and semantic value laws. Successor, addition, exponentiation or collapse become instances when their meanings are independently fixed.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L51-L56)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.NotationOperation {Input : Type u} {Code : Type v} {Value : Type w}
    (O : Order Code) (denote : O.Carrier → Value)
    (meaning : Input → Value) (domain : Input → Prop) where
  compute : Input → Option O.Carrier
  exactDomain : ∀ x, (compute x).isSome = true ↔ domain x
  exactValue : ∀ x a, compute x = some a → denote a = meaning x
```

</details>

### Notation.NotationOperationDomain

The operation returns a value exactly on the stated domain. This makes partial closure or restricted cuts precise without asserting the returned value is semantically correct.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L104-L106)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.NotationOperationDomain {Input : Type u} {Out : Type v}
    (compute : Input → Option Out) (domain : Input → Prop) :=
  ∀ x, (compute x).isSome = true ↔ domain x
```

</details>

### Notation.NotationOperationValue

Whenever the partial operation returns a name, that name denotes the independently specified intended value. It does not assert the operation succeeds on every required input.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L108-L110)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.NotationOperationValue {Input : Type u} {Out : Type v} {Value : Type w}
    (compute : Input → Option Out) (denote : Out → Value) (meaning : Input → Value) :=
  ∀ x a, compute x = some a → denote a = meaning x
```

</details>

### Notation.OrderComparable

Any two legal codes are equal or strictly comparable in one direction. This is trichotomy coverage at the legal-code level; transitivity and irreflexivity are separate laws.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L45-L46)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.OrderComparable {Code : Type u} (O : Order Code) : Prop :=
  ∀ a b, O.legal a → O.legal b → a = b ∨ O.before a b ∨ O.before b a
```

</details>

### Notation.OrderEmbedding

A map on raw notation codes sends legal codes to legal codes, is injective there and preserves and reflects comparisons on the legal domain. Unlike StrictEmbedding it spells out legality of the raw codes.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L22-L22)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.OrderEmbedding := @OrdinalAnalysis.Operational.OrderEmbedding
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L295-L301)

```lean
structure OrderEmbedding {Code TargetCode : Type}
    (O : OrdinalAnalysis.Order Code) (L : OrdinalAnalysis.Order TargetCode) where
  map : Code → TargetCode
  legal : ∀ a, O.legal a → L.legal (map a)
  injective : ∀ a b, O.legal a → O.legal b → map a = map b → a = b
  exact : ∀ a b, O.legal a → O.legal b →
    (O.before a b ↔ L.before (map a) (map b))
```

</details>

### Notation.OrderIrreflexive

No legal notation code is strictly below itself. This is a local order law, not by itself well-foundedness.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L36-L37)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.OrderIrreflexive {Code : Type u} (O : Order Code) : Prop :=
  ∀ a, O.legal a → ¬ O.before a a
```

</details>

### Notation.OrderIsomorphism

A comparison-exact embedding of the legal carriers with a two-sided inverse. All target names are covered, unlike a merely cofinal embedding.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L101-L106)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.OrderIsomorphism {A : Type u} {B : Type v}
    (O : Order A) (P : Order B) where
  forward : StrictEmbedding O.lt P.lt
  inverse : P.Carrier → O.Carrier
  leftInverse : ∀ a, inverse (forward.embed a) = a
  rightInverse : ∀ b, forward.embed (inverse b) = b
```

</details>

### Notation.OrderTransitive

For three legal codes, two successive strict comparisons imply the direct strict comparison. Together with appropriate comparability and irreflexivity laws it gives a strict linear order.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L39-L40)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.OrderTransitive {Code : Type u} (O : Order Code) : Prop :=
  ∀ a b c, O.legal a → O.legal b → O.legal c → O.before a b → O.before b c → O.before a c
```

</details>

### Notation.StrictEmbedding

An actual injective map with an iff for strict comparisons of two specified relations. It need not be onto, cofinal, computable or numerical.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L16-L16)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.StrictEmbedding := @OrdinalAnalysis.StrictEmbedding
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L48-L52)

```lean
structure StrictEmbedding {A : Type u} {B : Type v}
    (r : A → A → Prop) (s : B → B → Prop) where
  embed : A → B
  injective : ∀ a b, embed a = embed b → a = b
  exact : ∀ a b, s (embed a) (embed b) ↔ r a b
```

</details>

### Notation.SymbolicComparison

A checked relation between the denotations of two typed open ordinal expressions under every valuation satisfying the given context assumptions. This may be strict comparison, equality, or weak comparison; it is not an algorithm deciding every symbolic inequality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L105-L110)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.SymbolicComparison
    {G : OperatorSignature} (I : OperatorInterpretation.{u} G)
    {Γ : Fin G.sortCount → Type v} (admissible : I.Valuation Γ → Prop)
    {s : Fin G.sortCount} (relation : I.Value s → I.Value s → Prop)
    (left right : OpenOperatorTerm G Γ s) : Prop where
  valid : ∀ ρ, admissible ρ → relation (I.evalOpen ρ left) (I.evalOpen ρ right)
```

</details>

### Notation.WellFoundedSpec

The strict comparison on the legal carrier is Lean-well-founded, enabling well-founded induction. This is an ambient theorem, not automatically a derivation in a weak object base.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L13-L13)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Notation.WellFoundedSpec := @OrdinalAnalysis.WellFoundedSpec
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L22-L23)

```lean
structure WellFoundedSpec {Code : Type u} (O : Order Code) : Prop where
  wf : WellFounded O.lt
```

</details>

### Notation.FirstOrderOrdinalSemantics

Every primitive operation of the fixed grammar factors exactly through the independently specified ordinal and natural-number value domain (possibly partial). Its semantics cannot depend on an extra higher-type object once the ground values are fixed. The whole open or closed term evaluation commutes with this factorization. The actual primitive basis still needs an independent mathematical definition; this is not a universal naturalness test.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Conventional.lean#L40-L46)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Notation.FirstOrderOrdinalSemantics
    {G : OperatorSignature} {Rank : Type v}
    (I : OperatorInterpretation.{u} G) (B : FirstOrderOrdinalBasis G Rank) where
  readout : (s : Fin G.sortCount) → I.Value s → B.interpretation.Value s
  commutes : ∀ f args,
    readout (G.spec f).output (I.apply f args) =
      B.primitive f (fun i => readout ((G.spec f).input.get i) (args i))
```

</details>

## Reduction

64 contracts. The genuine compiler, runtime invariants, dialogue ports, local descent, reduction families and transport between source presentations. These laws concern the actual transitions at a fixed interface, not an unrelated simulation with the same ordinal.

### Reduction.ActualSourceEdit

A selected proof edit is an actual edit in the specified source calculus at the specified port. It ties the observed operation to the source proof rather than an anonymous runtime transition.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L175-L176)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ActualSourceEdit {S : Signature} (T : Target S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after → T.edit before port after
```

</details>

### Reduction.CompiledEntry

The initialized machine view enters the program produced by compiling every admitted source proof. This binds compilation to the actual launch state.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L40-L41)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.CompiledEntry {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → T.enters (M.compile p) (M.view (M.init p))
```

</details>

### Reduction.CompiledTyping

Every admitted source proof compiles to a target program accepted by the nominated typing relation. It supplies the basic source-to-target type-correctness guarantee.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L34-L35)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.CompiledTyping {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → T.typed p (M.compile p)
```

</details>

### Reduction.CompilerExactDomain

A partial compiler returns an output if and only if its input is admitted. This does not assert the returned output is sound.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L22-L23)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.CompilerExactDomain {Input : Type u} {Output : Input → Type v} (admitted : Input → Prop) (compile : (i : Input) → Option (Output i)) : Prop :=
  ∀ i, (compile i).isSome = true ↔ admitted i
```

</details>

### Reduction.CompilerOutputSound

Every returned compiler output satisfies the independently specified input-dependent validity predicate. It does not assert completeness of the compiler's domain.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L28-L29)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.CompilerOutputSound {Input : Type u} {Output : Input → Type v} (valid : (i : Input) → Output i → Prop) (compile : (i : Input) → Option (Output i)) : Prop :=
  ∀ i o, compile i = some o → valid i o
```

</details>

### Reduction.ConsumptionMonotone

Every consumed reply port stays consumed through subsequent actual view transitions from invariant states. This prevents replay of a previously used communication slot.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L101-L102)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ConsumptionMonotone {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x l y port, M.invariant p x → T.step (M.view x) l y → T.consumed (M.view x) port → T.consumed y port
```

</details>

### Reduction.ContradictionAdmission

Every source datum recognized as a contradiction is admitted by the target source predicate. The contradiction driver can therefore use ordinary source invariants.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L163-L164)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ContradictionAdmission {S : Signature} (T : Target S) : Prop :=
  ∀ p, T.contradiction p → T.source p
```

</details>

### Reduction.ContradictionCannotFinish

An invariant state reached for a purported contradiction cannot be successful terminal output. This is the non-exhaustion property needed to obtain descent rather than normal completion.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L133-L134)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ContradictionCannotFinish {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x q, T.contradiction p → M.invariant p x → ¬ T.finished (M.view x) q
```

</details>

### Reduction.DescentLegal

Every valid state is quoted into a legal ordinal or comparison code. A decreasing map into arbitrary invalid numbers does not count.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L307-L309)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.DescentLegal {State : Type u} {Code : Type v}
    (valid : State → Prop) (O : Order Code) (quote : State → Code) :=
  ∀ s, valid s → O.legal (quote s)
```

</details>

### Reduction.DescentSpec

Supplies an actual quote map, legality for valid states, and strict decrease for every valid reduction edge. It is a mathematical labeling record, not a proof that the target order is well-founded or a coded compiler.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L14-L14)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.DescentSpec := @OrdinalAnalysis.DescentSpec
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L104-L108)

```lean
structure DescentSpec {State : Type u} {Code : Type v}
    (valid : State → Prop) (step : State → State → Prop) (O : Order Code) where
  quote : State → Code
  legal : ∀ s, valid s → O.legal (quote s)
  strict : ∀ s t, valid s → valid t → step t s → O.before (quote t) (quote s)
```

</details>

### Reduction.DescentStrict

Whenever two valid states are joined by the specified reduction edge, the target quotation strictly decreases. Legality of quotation and well-foundedness remain separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L311-L314)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.DescentStrict {State : Type u} {Code : Type v}
    (valid : State → Prop) (step : State → State → Prop) (O : Order Code)
    (quote : State → Code) :=
  ∀ s t, valid s → valid t → step t s → O.before (quote t) (quote s)
```

</details>

### Reduction.DriverInitialization

The selected numerical or abstract driver starts at the machine's actual initialization on the given proof, rather than an unrelated descending trajectory.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L214-L215)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.DriverInitialization {S : Signature} (M : Machine S) (choose : S.Source → Nat → S.State) : Prop :=
  ∀ p, choose p 0 = M.init p
```

</details>

### Reduction.DriverProgress

For a contradiction proof, the chosen driver state at stage n advances by the selected label to its stage n+1 state. This establishes the genuine endless machine trajectory under the contradiction hypothesis.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L220-L221)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.DriverProgress {S : Signature} (T : Target S) (M : Machine S) (choose : S.Source → Nat → S.State) (select : S.State → Label S) : Prop :=
  ∀ p n, T.contradiction p → M.update (choose p n) (select (choose p n)) = some (choose p (n+1))
```

</details>

### Reduction.EditJudgmentPreservation

A selected edit changes proof data while the old and new proof infer the same actual source judgment. No claim about edit cost or normalization by itself.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L181-L183)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.EditJudgmentPreservation {S : Signature} (T : Target S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after →
    ∃ q, T.infer before = some q ∧ T.infer after = some q
```

</details>

### Reduction.EditScope

Every selected edit belongs to a state that satisfies the machine invariant for the source proof. This excludes edits introduced outside the admitted execution context.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L169-L170)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.EditScope {S : Signature} (M : Machine S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after → M.invariant p x
```

</details>

### Reduction.EveryLegalReply

At any waiting port in an invariant state, every legal reply has an actual successor in the target transition relation. In contrast to legality of replies received, it rules out silently discarding possible adversarial replies.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L107-L109)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.EveryLegalReply {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port →
    T.legalReply (M.view x) port n → ∃ y, T.step (M.view x) (.answer port n) y
```

</details>

### Reduction.EveryOwedEdit

Whenever an invariant runtime state owes an edit of a specified source proof at a port, there exists a selected result edit. It is a liveness or coverage law for obligations, not an algorithm for choosing them.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L196-L197)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.EveryOwedEdit {S : Signature} (T : Target S) (M : Machine S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before, M.invariant p x → T.owed (M.view x) port before → ∃ after, selected p x port before after
```

</details>

### Reduction.OwedSiteDischarge

Every actually selected edit at an owed occurrence eliminates the residual obligation specified independently on the edited source (including any nominated correspondence of source sites). It does not assert that an edit is available.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L369-L373)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.OwedSiteDischarge {S : Signature} (T : Target S) (M : Machine S)
    (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop)
    (unresolved : S.Source → S.Port → S.Source → Prop) : Prop :=
  ∀ p x port before after, M.invariant p x → T.owed (M.view x) port before →
    selected p x port before after → ¬ unresolved before port after
```

</details>

### Reduction.OwedEditMeasureDecrease

Every actually selected edit at an owed occurrence decreases a separately specified source-proof measure in the supplied strict comparison. Coverage, site discharge and well-foundedness of that comparison require their own witnesses.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L379-L383)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.OwedEditMeasureDecrease {S : Signature} (T : Target S) (M : Machine S)
    (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop)
    {A : Type} (measure : S.Source → A) (strict : A → A → Prop) : Prop :=
  ∀ p x port before after, M.invariant p x → T.owed (M.view x) port before →
    selected p x port before after → strict (measure after) (measure before)
```

</details>

### Reduction.FamilyAllStatesWF

For each index of a rule family, the relation on all its legal states is well-founded. This is stronger than proving accessibility only from a chosen launch or compiled program.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L271-L272)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.FamilyAllStatesWF {Index : Type u} {State : Type v} (F : RuleFamily Index State) : Prop :=
  ∀ i, WellFounded (F.lt i)
```

</details>

### Reduction.FamilyIncludesSourceSteps

For admitted proofs, the nominated family at the selected width contains every actual source transition out of a legal state. This supplies the transfer from compiled computation to an independently defined family.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L283-L284)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.FamilyIncludesSourceSteps {Proof : Type u} {State : Type v} (F : RuleFamily Nat State) (admitted : Proof → Prop) (width : Proof → Nat) (sourceStep : Proof → State → State → Prop) : Prop :=
  ∀ p s t, admitted p → F.legal (width p) s → sourceStep p t s → F.step (width p) t s
```

</details>

### Reduction.FamilyLaunchLegal

Each admitted proof's launch state is legal in the family at its statically selected width. This links source compilation to the family without asserting subsequent closure.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L277-L278)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.FamilyLaunchLegal {Proof : Type u} {State : Type v} (F : RuleFamily Nat State) (admitted : Proof → Prop) (width : Proof → Nat) (launch : Proof → State) : Prop :=
  ∀ p, admitted p → F.legal (width p) (launch p)
```

</details>

### Reduction.FamilyMoveClosed

A legal state of the family remains legal after every family step. It supports applying the all-legal upper bound to every possible run.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L265-L266)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.FamilyMoveClosed {Index : Type u} {State : Type v} (F : RuleFamily Index State) : Prop :=
  ∀ i s t, F.legal i s → F.step i t s → F.legal i t
```

</details>

### Reduction.FamilyRootLegal

Every distinguished root of the indexed rule family is legal. This guarantees that the family has the intended starting state independent of source compilation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L259-L260)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.FamilyRootLegal {Index : Type u} {State : Type v} (F : RuleFamily Index State) : Prop :=
  ∀ i, F.legal i (F.root i)
```

</details>

### Reduction.FragmentPreservingCompilation

For every admitted proof in the alternate source, the actual program compiled from its translation lies in the nominated input-dependent fragment. This is stronger than mere source inclusion, and enables reuse of a smaller structural rank bound.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L61-L64)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.FragmentPreservingCompilation {S : Signature}
    (D : TransportSource S) (M : Machine S) (F : SourceTranslation D)
    (fragment : D.Proof → S.Program → Prop) :=
  ∀ p, D.admitted p → fragment p (M.compile (F.proof p))
```

</details>

### Reduction.HostDescentLabelExists

Some legal, strictly decreasing quotation into the specified order exists. No particular computable or executable label map is supplied by this proposition.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L75-L77)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.HostDescentLabelExists {State : Type u} {Code : Type v}
    (valid : State → Prop) (step : State → State → Prop) (O : Order Code) :=
  Nonempty (DescentSpec valid step O)
```

</details>

### Reduction.InitialInvariant

The actual initialized state of every admitted proof satisfies the runtime invariant. This is the base case for invariant preservation along a compiled run.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L139-L140)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.InitialInvariant {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → M.invariant p (M.init p)
```

</details>

### Reduction.InitialValidity

The initialized state of every admitted proof is valid. Validity and the possibly stronger source-dependent invariant are separate notions.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L145-L146)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.InitialValidity {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p, T.source p → M.valid (M.init p)
```

</details>

### Reduction.InvariantPreservation

An actual successful machine update from an invariant state preserves that source-dependent invariant. This supports induction through every execution step.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L151-L152)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.InvariantPreservation {S : Signature} (M : Machine S) : Prop :=
  ∀ p x l z, M.invariant p x → M.update x l = some z → M.invariant p z
```

</details>

### Reduction.LimitChildDecreases

Each nominated realized limit-reply child has a strictly smaller quoted ordinal than its parent. Separate from the bare existence of the child and from exact cofinality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L238-L239)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.LimitChildDecreases {S : Signature} (T : Target S) (M : Machine S) {Code : Type} (O : Order Code) (quote : S.State → Code) (isLimit : S.View → S.Port → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → O.before (quote (child x port n)) (quote x)
```

</details>

### Reduction.LimitChildRealized

Each reply at a specified limit port is implemented by the actual machine update returning the nominated child state. It identifies the fundamental branching law with runtime behavior.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L232-L233)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.LimitChildRealized {S : Signature} (T : Target S) (M : Machine S) (isLimit : S.View → S.Port → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → M.update x (.answer port n) = some (child x port n)
```

</details>

### Reduction.LimitChildrenCofinal

For any rank below the current limit state, some reply child has an equal or greater rank. This makes the reply tree genuinely approach the parent rank, not merely stay below it.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L251-L254)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.LimitChildrenCofinal {S : Signature} (T : Target S) (M : Machine S) {A : Type} (lt : A → A → Prop) (rank : S.State → A) (isLimit : S.View → S.Port → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port a, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port →
    lt a (rank x) → ∃ n, a = rank (child x port n) ∨
      lt a (rank (child x port n))
```

</details>

### Reduction.LimitChildrenIncreasing

Under the nominated strict order on replies, the ranks of the actual children of a limit port strictly increase. It is not implied by descent from the parent.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L244-L246)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.LimitChildrenIncreasing {S : Signature} (T : Target S) (M : Machine S) {A : Type} (lt : A → A → Prop) (rank : S.State → A) (isLimit : S.View → S.Port → Prop) (replyBefore : S.Reply → S.Reply → Prop) (child : S.State → S.Port → S.Reply → S.State) : Prop :=
  ∀ p x port m n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → replyBefore m n →
    lt (rank (child x port m)) (rank (child x port n))
```

</details>

### Reduction.LimitReplyLegal

Every reply in the reply type is legal at a waiting port designated as a limit. It ensures all nominated fundamental children are admissible inputs.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L226-L227)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.LimitReplyLegal {S : Signature} (T : Target S) (M : Machine S) (isLimit : S.View → S.Port → Prop) : Prop :=
  ∀ p x port n, M.invariant p x → T.waiting (M.view x) port → isLimit (M.view x) port → T.legalReply (M.view x) port n
```

</details>

### Reduction.NonemptyEditHistory

Each selected source edit is witnessed by a nonempty actual labeled execution history, ending in an invariant state that observes that very edit. This prevents counting an edit as a cost-free semantic lookup.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L188-L191)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.NonemptyEditHistory {S : Signature} (T : Target S) (M : Machine S) (selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop) : Prop :=
  ∀ p x port before after, selected p x port before after →
    ∃ (ls : List (Label S)) (z : S.State), ls ≠ [] ∧ Trace T (M.view x) ls (M.view z) ∧
      M.invariant p z ∧ T.observeEdit (M.compile p) (M.view x) ls (M.view z) port before after
```

</details>

### Reduction.PolicyDriverRetention

The selected runtime policy allows every label used by the actual contradiction driver for a translated source contradiction. This ensures the weak-base descent can still be realized under the restriction.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L98-L102)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.PolicyDriverRetention {S : Signature}
    (D : TransportSource S) {T : Target S} {M : Machine S}
    (F : SourceTranslation D) (P : RuntimePolicy S) (R : DriverSpec T M) :=
  ∀ p n, D.contradiction p →
    P.allow (M.view (R.choose (F.proof p) n)) (R.selectLabel (R.choose (F.proof p) n)) = true
```

</details>

### Reduction.PolicyQuietRetention

If there exists a target quiet transition at an invariant state reached from an admitted alternate proof, the runtime restriction retains at least one such transition. It preserves progress without requiring all quiet choices to remain.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L69-L74)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.PolicyQuietRetention {S : Signature}
    (D : TransportSource S) (T : Target S) (M : Machine S)
    (F : SourceTranslation D) (P : RuntimePolicy S) :=
  ∀ p x, D.admitted p → M.invariant (F.proof p) x →
    (∃ arm y, T.step (M.view x) (.quiet arm) y) →
    ∃ arm y, T.step (M.view x) (.quiet arm) y ∧ P.allow (M.view x) (.quiet arm) = true
```

</details>

### Reduction.PolicyReplyRetention

The chosen runtime policy retains every legal reply at every waiting invariant state of an admitted translated proof. A fragment restriction cannot improve its rank by silently removing adversarial choices.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L91-L96)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.PolicyReplyRetention {S : Signature}
    (D : TransportSource S) (T : Target S) (M : Machine S)
    (F : SourceTranslation D) (P : RuntimePolicy S) :=
  ∀ p x port n, D.admitted p → M.invariant (F.proof p) x →
    T.waiting (M.view x) port → T.legalReply (M.view x) port n →
    P.allow (M.view x) (.answer port n) = true
```

</details>

### Reduction.QuoteLegality

The machine quotation is legal for every machine-valid state. Unlike DescentLegal it specializes legality to the runtime validity predicate and actual quote function.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L202-L203)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.QuoteLegality {S : Signature} (M : Machine S) {Code : Type} (O : Order Code) (quote : S.State → Code) : Prop :=
  ∀ x, M.valid x → O.legal (quote x)
```

</details>

### Reduction.ReplyAtWaitingPort

An actual answer transition from an invariant state must occur at a waiting port of the current view. This rules out accepting replies when no matching question is pending.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L66-L68)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ReplyAtWaitingPort {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.waiting (M.view x) port
```

</details>

### Reduction.ReplyConsumption

After an answer transition, its port is recorded as consumed in the new view. This provides the one-use accounting update, separate from freshness and monotonicity.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L94-L96)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ReplyConsumption {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.consumed y port
```

</details>

### Reduction.ReplyFreshness

A reply that is accepted in an actual transition was not already consumed in the previous state. This rules out reusing a closed port.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L87-L89)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ReplyFreshness {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    ¬ T.consumed (M.view x) port
```

</details>

### Reduction.ReplyLegality

The reply carried by an actual answer transition satisfies the target view's legal-reply predicate. It says accepted answers are legal, not that every legal answer is accepted.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L80-L82)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ReplyLegality {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.legalReply (M.view x) port n
```

</details>

### Reduction.ReplyOwnership

The port of an actual reply transition belongs to the compiled program in its current view. This prevents another program or stale context from acquiring its reply.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L73-L75)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ReplyOwnership {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.owns (M.compile p) (M.view x) port
```

</details>

### Reduction.RestrictionLegalSubset

Every state legal in the restricted rule family is legal in the original family at the same index. This is the state-level inclusion of a machine restriction.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L295-L296)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.RestrictionLegalSubset {Index : Type u} {State : Type v} (large small : RuleFamily Index State) : Prop :=
  ∀ i s, small.legal i s → large.legal i s
```

</details>

### Reduction.RestrictionSameRoot

The restricted and original rule family use the same distinguished root at each index. Thus a restriction is not a replacement with a different initial problem.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L289-L290)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.RestrictionSameRoot {Index : Type u} {State : Type v} (large small : RuleFamily Index State) : Prop :=
  ∀ i, small.root i = large.root i
```

</details>

### Reduction.RestrictionStepSubset

Every restricted step between restricted legal states is an actual step of the original family at the same index. This is rule-level inclusion, not merely an ordinal inequality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L301-L302)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.RestrictionStepSubset {Index : Type u} {State : Type v} (large small : RuleFamily Index State) : Prop :=
  ∀ i s t, small.legal i s → small.legal i t → small.step i t s → large.step i t s
```

</details>

### Reduction.RootedAccessibility

The chosen root is accessible under the specified step relation, so every recursive branch from it terminates. It does not say all other states in the system are accessible.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L17-L17)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.RootedAccessibility := @OrdinalAnalysis.Operational.RootedAccessibility
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L314-L316)

```lean
structure RootedAccessibility {State : Type}
    (step : State → State → Prop) (root : State) : Prop where
  accessible : Acc step root
```

</details>

### Reduction.RuntimeCorrespondence

Every invariant machine state has a view belonging to the program compiled from its source proof. It ties implementation state to the independently specified target semantics.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L46-L47)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.RuntimeCorrespondence {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x, M.invariant p x → T.belongs (M.compile p) (M.view x)
```

</details>

### Reduction.RuntimeProgress

An invariant state admits a quiet step, waits for a reply, or has successfully finished. This rules out an unclassified stuck state; it does not guarantee every individual reply succeeds or that the whole run terminates.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L114-L116)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.RuntimeProgress {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x, M.invariant p x → (∃ i y, T.step (M.view x) (.quiet i) y) ∨
    (∃ port, T.waiting (M.view x) port) ∨ (∃ q, T.finished (M.view x) q)
```

</details>

### Reduction.SourceAdmissionPreserved

A source translation sends every admitted proof of the alternate presentation to an admitted proof of the target. This permits reuse of the existing compiler in the forward direction.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L40-L42)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.SourceAdmissionPreserved {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, D.admitted p → T.source (F.proof p)
```

</details>

### Reduction.SourceAdmissionReflected

If the translated proof is accepted in the target, the original is admitted by the alternate source. Together with preservation it specifies the exact translated domain.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L44-L46)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.SourceAdmissionReflected {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, T.source (F.proof p) → D.admitted p
```

</details>

### Reduction.SourceContradictionPreserved

Every contradiction in the alternate source translates to a contradiction recognized by the target. This lets the target contradiction-reduction machinery apply to the alternate source.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L57-L59)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.SourceContradictionPreserved {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, D.contradiction p → T.contradiction (F.proof p)
```

</details>

### Reduction.SourceInferenceCommutes

Inferring the actual judgment before translation and mapping the result agrees with inference on the translated proof, including rejection. The source translator therefore preserves the checker semantics.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L49-L51)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.SourceInferenceCommutes {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p, (D.infer p).map F.judgment = T.infer (F.proof p)
```

</details>

### Reduction.SourceJudgmentInjective

The translation's map on judgments is injective. This is needed to recover exact source judgment equality from target equality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L53-L55)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.SourceJudgmentInjective {S : Signature}
    (D : TransportSource S) (F : SourceTranslation D) :=
  ∀ j k, F.judgment j = F.judgment k → j = k
```

</details>

### Reduction.SourceNormalizationReflected

If the target recognizes normalization between translations of two source proofs, the original proofs satisfy the nominated source normalization relation. It prevents claiming normalization in a source calculus from a merely analogous target property.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L85-L87)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.SourceNormalizationReflected {S : Signature}
    (D : TransportSource S) (T : Target S) (F : SourceTranslation D) :=
  ∀ p q, D.admitted p → T.normal (F.proof p) (F.proof q) → D.normal p q
```

</details>

### Reduction.SourceTerminalLift

Any successful target terminal result on an invariant translated source has a representative in the image of the alternate proof translation. This lifts completed runtime output back into the original proof presentation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L78-L82)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.SourceTerminalLift {S : Signature}
    (D : TransportSource S) (T : Target S) (M : Machine S)
    (F : SourceTranslation D) :=
  ∀ p x q, D.admitted p → M.invariant (F.proof p) x → T.finished (M.view x) q →
    ∃ q', T.finished (M.view x) (F.proof q')
```

</details>

### Reduction.StepSimulationComplete

Every target view step from an invariant machine state is realized by an actual machine update to a valid invariant implementation state with the expected view. This is the backward simulation law.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L59-L61)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.StepSimulationComplete {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x l y, M.invariant p x → T.step (M.view x) l y →
    ∃ z, M.update x l = some z ∧ M.invariant p z ∧ M.valid z ∧ M.view z = y
```

</details>

### Reduction.StepSimulationForward

Every successful actual machine update from an invariant state induces the corresponding labeled target view step. It accounts for the implementation's steps in the target model.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L52-L54)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.StepSimulationForward {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x l y, M.invariant p x → M.update x l = some y →
    T.step (M.view x) l (M.view y)
```

</details>

### Reduction.StrictMachineDescent

Every successful actual machine update from an invariant state strictly decreases the nominated ordinal quotation. It makes the descent witness track the real runtime rather than a summary transition.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L208-L209)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.StrictMachineDescent {S : Signature} (M : Machine S) {Code : Type} (O : Order Code) (quote : S.State → Code) : Prop :=
  ∀ p x l y, M.invariant p x → M.update x l = some y → O.before (quote y) (quote x)
```

</details>

### Reduction.TerminalJudgmentPreserved

When an invariant execution finishes with a proof, that proof infers exactly the same judgment as the source. This is terminal correctness at the syntactic judgment level.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L127-L128)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.TerminalJudgmentPreserved {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x q, M.invariant p x → T.finished (M.view x) q → T.infer p = T.infer q
```

</details>

### Reduction.TerminalNormalization

Successful terminal proof output satisfies the nominated normal-form relation to the original source. Thus finished output is normalized, not merely accepted.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L121-L122)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.TerminalNormalization {S : Signature} (T : Target S) (M : Machine S) : Prop :=
  ∀ p x q, M.invariant p x → T.finished (M.view x) q → T.normal p q
```

</details>

### Reduction.TerminalZero

A nominated legal least notation code is used as the quotation at each successful terminal state. A reduction can be valid without requiring terminal rank zero in its representation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L20-L20)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.TerminalZero := @OrdinalAnalysis.Operational.TerminalZero
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L304-L310)

```lean
structure TerminalZero {S : Signature} (T : Target S) (M : Machine S)
    {Code : Type} {O : OrdinalAnalysis.Order Code} (R : RankSpec M O)
    (zero : Code) : Prop where
  legalZero : O.legal zero
  least : ∀ z, O.legal z → ¬ O.before z zero
  terminal : ∀ p x q, M.invariant p x → T.finished (M.view x) q →
    R.quote x = zero
```

</details>

### Reduction.ValidityPreservation

Every successful update from an invariant state leaves a machine-valid state. This is the domain-preservation guarantee needed to use the quote-legality theorem at each step.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L157-L158)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Reduction.ValidityPreservation {S : Signature} (M : Machine S) : Prop :=
  ∀ p x l z, M.invariant p x → M.update x l = some z → M.valid z
```

</details>

## Calibration

17 contracts. Upper and lower bounds, exact rank cuts, selected representatives and comparisons of actual rank families. The rank order, successor, equivalence and realization type are nominated parameters.

### Calibration.CalibratedStrictMap

The nominated ordinal interpretation sends every strict comparison of legal notation codes to a strict comparison in the independently chosen calibration target. This prevents scalar bounds from substituting for a comparison map.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L28-L29)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.CalibratedStrictMap {S : Signature} {Code A : Type} (O : Order Code) (K : CalibrationTarget (S := S) A) (denote : Code → A) : Prop :=
  ∀ a b, O.legal a → O.legal b → O.before a b → K.lt (denote a) (denote b)
```

</details>

### Calibration.CalibratedUpperBound

Every legal notation code denotes a value strictly below the chosen calibration ceiling. It is a strict upper bound for the complete specified legal domain.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L22-L23)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.CalibratedUpperBound {S : Signature} {Code A : Type} (O : Order Code) (K : CalibrationTarget (S := S) A) (denote : Code → A) : Prop :=
  ∀ a, O.legal a → K.lt (denote a) K.ceiling
```

</details>

### Calibration.CofinalAttainment

Every target value below the ceiling is dominated by a value attained by an admitted source proof. It supplies the cofinal lower bound without exact pointwise realization or a selector.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L40-L41)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.CofinalAttainment {S : Signature} {A : Type} (T : Target S) (K : CalibrationTarget (S := S) A) : Prop :=
  ∀ a, K.lt a K.ceiling → ∃ b p, T.source p ∧ K.attainedBy b p ∧ (a = b ∨ K.lt a b)
```

</details>

### Calibration.CutExhaustion

A value lies strictly below the ceiling if and only if some actual representative has equivalent rank. This is equality of the full spectrum, not merely cofinality and not selection of a representative.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L20-L20)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.CutExhaustion := @OrdinalAnalysis.CutExhaustion
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Calibration.lean#L24-L27)

```lean
structure CutExhaustion {Index : Type u} {Rank : Type v}
    (strict equivalent : Rank → Rank → Prop) (position : Index → Rank)
    (ceiling : Rank) : Prop where
  exact : ∀ r, strict r ceiling ↔ ∃ i, equivalent r (position i)
```

</details>

### Calibration.ExactRankMap

For each element of one fixed representation, its rank is equivalent to the rank of its image in another. This is exact pointwise transfer; it is much stronger than equal suprema.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L69-L72)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Calibration.ExactRankMap {A : Type u} {B : Type v} {Rank : Type w}
    (le : Rank → Rank → Prop) (left : A → Rank) (right : B → Rank)
    (map : A → B) : Prop where
  exact : ∀ a, RankEquivalence le (left a) (right (map a))
```

</details>

### Calibration.ExactRankSelector

An actual map chooses a program for every nominated name, with equivalent ranks and an arbitrary parameterized realization witness. Host existence, computable code, PR code and other implementations are distinct choices of realization, not separate selector IDs.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L90-L96)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Calibration.ExactRankSelector {Name : Type u} {Program : Type v}
    {Rank : Type w} (Realizes : (Name → Program) → Sort x)
    (nameRank : Name → Rank) (programRank : Program → Rank)
    (equivalent : Rank → Rank → Prop) where
  select : Name → Program
  realization : Realizes select
  exact : ∀ n, equivalent (nameRank n) (programRank (select n))
```

</details>

### Calibration.NoLargerAttainment

Every value attained by an admitted source proof lies strictly below the ceiling. It excludes attained ordinals at or above the claimed calibration.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L34-L35)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.NoLargerAttainment {S : Signature} {A : Type} (T : Target S) (K : CalibrationTarget (S := S) A) : Prop :=
  ∀ a p, T.source p → K.attainedBy a p → K.lt a K.ceiling
```

</details>

### Calibration.PointwiseRankLower

The target rank of the mapped element is at most the original source rank. This one direction can express that a translation does not inflate ranks.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L50-L52)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.PointwiseRankLower {A : Type u} {B : Type v} {Rank : Type w}
    (le : Rank → Rank → Prop) (left : A → Rank) (right : B → Rank) (map : A → B) :=
  ∀ a, le (right (map a)) (left a)
```

</details>

### Calibration.PointwiseRankUpper

The original source rank is at most the target rank of the mapped element. This expresses domination by the translated representation, independent of the reverse inequality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L46-L48)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.PointwiseRankUpper {A : Type u} {B : Type v} {Rank : Type w}
    (le : Rank → Rank → Prop) (left : A → Rank) (right : B → Rank) (map : A → B) :=
  ∀ a, le (left a) (right (map a))
```

</details>

### Calibration.RankEquivalence

The two ranks mutually compare below or equal in the nominated rank relation. This represents equality of ordinal values even if their codes or underlying trees differ.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L17-L17)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.RankEquivalence := @OrdinalAnalysis.RankEquivalence
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Calibration.lean#L17-L20)

```lean
structure RankEquivalence {Rank : Type u}
    (beforeOrEqual : Rank → Rank → Prop) (left right : Rank) : Prop where
  forward : beforeOrEqual left right
  backward : beforeOrEqual right left
```

</details>

### Calibration.RankRecursion

The upper-bound cut of a state's rank is exactly the set of upper bounds on successor ranks of all its children. With genuine ordinal successor and comparison this is the ordinary exact tree-rank equation, not just a decreasing majorant.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L62-L65)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Calibration.RankRecursion {State : Type u} {Rank : Type v}
    (step : State → State → Prop) (le : Rank → Rank → Prop)
    (succ : Rank → Rank) (rank : State → Rank) : Prop where
  exact : ∀ s upper, le (rank s) upper ↔ ∀ t, step t s → le (succ (rank t)) upper
```

</details>

### Calibration.RestrictionBenchmark

A separately specified structural restriction has well-founded legal moves, an exact rank recursion and a nominated rank supremum. This is a benchmark obtained from the restricted rules, rather than an arbitrary order named after a theory.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Families.lean#L95-L102)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Calibration.RestrictionBenchmark {Index : Type u} {State : Type v} {Rank : Type w}
    {large small : RuleFamily Index State} (restriction : Capability.Reduction.StructuralRestriction large small)
    (allLegal : Capability.Reduction.AllLegalFamily small)
    (le : Rank → Rank → Prop) (succ : Rank → Rank)
    (rank : (i : Index) → small.Carrier i → Rank) (benchmark : Rank) : Prop where
  exactRank : ∀ i, Capability.Calibration.RankRecursion (small.lt i) le succ (rank i)
  calibration : SupremumCalibration le
    (fun i => rank i ⟨small.root i, allLegal.rootLegal i⟩) benchmark
```

</details>

### Calibration.SupremumCalibration

The supremum has exactly the same upper bounds as the specified indexed family. It combines the upper-bound and leastness conditions; it neither gives a pointwise rank map nor produces a cofinal family by itself.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L14-L14)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.SupremumCalibration := @OrdinalAnalysis.SupremumCalibration
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Calibration.lean#L12-L14)

```lean
structure SupremumCalibration {Index : Type u} {Rank : Type v}
    (beforeOrEqual : Rank → Rank → Prop) (family : Index → Rank) (sup : Rank) : Prop where
  exact : ∀ upper, beforeOrEqual sup upper ↔ ∀ i, beforeOrEqual (family i) upper
```

</details>

### Calibration.SupremumLeast

The claimed supremum is below or equal to every common upper bound of the rank family. Together with SupremumUpperBound it yields the exact supremum.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L68-L70)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.SupremumLeast {Index : Type u} {Rank : Type v}
    (le : Rank → Rank → Prop) (family : Index → Rank) (sup : Rank) :=
  ∀ upper, (∀ i, le (family i) upper) → le sup upper
```

</details>

### Calibration.SupremumUpperBound

Every rank in the nominated family is below or equal to the proposed supremum. This is one half of calibration, not a sharpness assertion.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L64-L66)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Calibration.SupremumUpperBound {Index : Type u} {Rank : Type v}
    (le : Rank → Rank → Prop) (family : Index → Rank) (sup : Rank) :=
  ∀ i, le (family i) sup
```

</details>

### Calibration.FirstOrderLeastClosure

A nominated value is the least ordinal boundary at which the actual independently specified sorted domains are closed under the fixed first-order primitives. The domains may allow separately bounded auxiliary ordinal sorts. Undefined outputs impose no closure condition; effective notation, cut-WF and cofinal comparison are distinct.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Conventional.lean#L192-L197)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Calibration.FirstOrderLeastClosure
    {G : OperatorSignature} {Rank : Type v} (B : FirstOrderOrdinalBasis G Rank)
    (cut : (s : Fin G.sortCount) → Rank → OrdinalGroundSort.Value Rank (B.sort s) → Prop)
    (le : Rank → Rank → Prop) (bound : Rank) : Prop where
  closed : B.ClosedAt cut bound
  least : ∀ a, B.ClosedAt cut a → le bound a
```

</details>

### Calibration.StrictNormGrowth

Every strictly later index in the nominated progression has strictly larger chosen ordinal norm. The rank comparison is a parameter. This property must not be inferred from the growth of a numerical clock or the existence of a syntactic reflection extension without its semantic comparison.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L123-L126)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Calibration.StrictNormGrowth {Index : Type u} {Rank : Type v}
    (before : Index → Index → Prop) (lt : Rank → Rank → Prop)
    (norm : Index → Rank) : Prop where
  strict : ∀ i j, before i j → lt (norm i) (norm j)
```

</details>

## Realization

40 contracts. Numerical syntax, computation models, encodings, and exact programs implementing nominated mathematical functions. A typed input guarantee is weaker than correctness on all raw numbers. A NumericABI is not automatically primitive recursive.

### Realization.AritySpec

Every code in the nominated list has exactly the expected numerical arity. This checks interface shape and avoids silently feeding a primitive symbol too few or too many arguments.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L19-L19)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.AritySpec := @OrdinalAnalysis.Operational.AritySpec
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L267-L268)

```lean
structure AritySpec (arity : Nat → Nat) (codes : List Nat) (expected : Nat) : Prop where
  exact : ∀ i ∈ codes, arity i = expected
```

</details>

### Realization.CodecCanonical

If a raw number decodes successfully to an object, re-encoding returns that very number. It rules out multiple accepted noncanonical encodings of the same object.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L33-L34)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.CodecCanonical {Code : Type u} (encode : Code → Nat) (decode : Nat → Option Code) : Prop :=
  ∀ n a, decode n = some a → encode a = n
```

</details>

### Realization.CodecRoundTrip

Decoding the encoding of every typed object returns that object. It ensures typed values survive the encode/decode round trip; canonicality of accepted raw inputs is separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L27-L28)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.CodecRoundTrip {Code : Type u} (encode : Code → Nat) (decode : Nat → Option Code) : Prop :=
  ∀ a, decode (encode a) = some a
```

</details>

### Realization.ComputationDeterministic

The selected evaluation relation has at most one output for a fixed program and numerical input. It guarantees uniqueness of graph-based execution without claiming every computation terminates.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L19-L20)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.ComputationDeterministic (C : ComputationPresentation) :=
  ∀ p x y z, C.evaluates p x y → C.evaluates p x z → y = z
```

</details>

### Realization.EffectiveDescentLabel

A concrete accepted machine program computes the actual quote map of a supplied DescentSpec on every encoded state. A mathematical decreasing label map alone does not supply this computation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L81-L85)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.EffectiveDescentLabel {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) (C : ComputationPresentation)
    (src : CodeEncoding State) (dst : CodeEncoding Code) :=
  Capability.Realization.GraphFunctionRealization C src dst D.quote
```

</details>

### Realization.EffectiveEmbedding

A concrete accepted machine program computes the map of a supplied strict embedding on every encoded source element. It separates structural embedding from general recursive realizability.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L56-L59)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.EffectiveEmbedding {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s)
    (C : ComputationPresentation) (src : CodeEncoding A) (dst : CodeEncoding B) :=
  Capability.Realization.GraphFunctionRealization C src dst E.embed
```

</details>

### Realization.FormulaCodec

A canonical encode/decode record for the specified calculus's formula syntax. It fixes how formulas become numbers before discussing numerical proof checkers.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L206-L206)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.FormulaCodec (C : Calculus) := CodeEncoding C.Formula
```

</details>

### Realization.FunctionRealization

An accepted numerical program index whose denotation agrees with a given function on the nominated typed input and output encodings. Raw malformed-code behavior and primitive-recursiveness of the ABI are not assumed.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L13-L13)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.FunctionRealization := @OrdinalAnalysis.Operational.FunctionRealization
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L173-L177)

```lean
structure FunctionRealization {A B : Type} (N : NumericABI)
    (encodeInput : A → Nat) (encodeOutput : B → Nat) (f : A → B) where
  index : Nat
  exact : N.check index = true ∧ ∀ a,
    N.denote index (encodeInput a) = encodeOutput (f a)
```

</details>

### Realization.GraphFunctionRealization

An accepted program in a specified computation presentation has a successful evaluation to the encoded desired output for every typed input. The presentation may model partial recursion; this witness establishes total behavior on the chosen input domain.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L25-L30)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.GraphFunctionRealization {A : Type u} {B : Type v}
    (C : ComputationPresentation) (encodeInput : CodeEncoding A)
    (encodeOutput : CodeEncoding B) (f : A → B) where
  index : Nat
  checked : C.accepts index = true
  computes : ∀ a, C.evaluates index (encodeInput.encode a) (encodeOutput.encode (f a))
```

</details>

### Realization.JudgmentCodec

A canonical encode/decode record for the actual judgment type of a calculus, separate from the formula codec. This accommodates sequents, contexts and judgments with multiple formulas.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L205-L205)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.JudgmentCodec (C : Calculus) := CodeEncoding C.Judgment
```

</details>

### Realization.NumericProofFamily

A raw numerical realization of the exact proof-producing function from a UniformProofFamily, returning a correctly encoded proof on valid indices and the encoded none on invalid inputs.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L43-L47)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericProofFamily {Index : Type u} {Formula : Type v} {Proof : Type w}
    {accepted : Proof → Formula → Prop} {formula : Index → Formula}
    (F : Capability.Derivation.UniformProofFamily accepted formula) (N : NumericABI)
    (encodeIndex : CodeEncoding Index) (encodeProofResult : CodeEncoding (Option Proof)) :=
  Capability.Realization.RawFunctionRealization N encodeIndex encodeProofResult F.produce
```

</details>

### Realization.NumericProofTranslation

A raw numerical program implements a supplied syntactic proof translator on encoded source-proof/judgment pairs. It does not merely certify that some target proof exists.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L262-L265)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericProofTranslation {S T : Calculus} {map : S.Judgment → T.Judgment}
    (R : Capability.Derivation.SyntacticProofTranslation S T map) (N : NumericABI)
    (input : CodeEncoding (S.Proof × S.Judgment)) (result : CodeEncoding (Option T.Proof)) :=
  Capability.Realization.RawFunctionRealization N input result (fun x => R.transform x.1 x.2)
```

</details>

### Realization.NumericReification

A raw numerical program implements the designated reifier from encoded structured host derivation data and a judgment to actual object proof data. It does not rely on an arbitrary host proposition being computationally inspectable.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L173-L177)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericReification (C : Calculus) {Host : C.Judgment → Type}
    (R : Capability.Derivation.DerivationReification C Host) (N : NumericABI)
    (input : CodeEncoding ((j : C.Judgment) × Host j))
    (result : CodeEncoding (Option C.Proof)) :=
  Capability.Realization.RawFunctionRealization N input result (fun x => R.reify x.1 x.2)
```

</details>

### Realization.NumericalCompare

An accepted numerical function implements the supplied Boolean machine-comparison operation on the machine's prescribed encoding of pairs. The comparison's mathematical meaning is a separate contract.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L82-L83)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalCompare {S : Signature} {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) (less : Code → Code → Bool) :=
  FunctionRealization N (fun x : Code × Code => E.compareInput x.1 x.2) (fun b => if b then 1 else 0) (fun x => less x.1 x.2)
```

</details>

### Realization.NumericalCompareMeaning

The given Boolean comparison equals true exactly when the mathematical order holds, on all supplied codes. This global agreement is stronger about domain behavior than agreement only on legal pairs.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L88-L89)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalCompareMeaning {Code : Type} (O : Order Code) (less : Code → Code → Bool) : Prop :=
  ∀ a b, less a b = true ↔ O.before a b
```

</details>

### Realization.NumericalComparison

An accepted binary numerical program recognizes the mathematical strict comparison on encodings of legal pairs. It fixes the ABI and pairing; invalid raw pairs need a stronger raw contract.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L45-L47)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalComparison {Code : Type u} (O : Order Code) (E : CodeEncoding Code) (N : NumericABI) (index : Nat) : Prop :=
  N.check index = true ∧ ∀ a b, O.legal a → O.legal b →
    (N.denote index (N.pairInput (E.encode a) (E.encode b)) = 1 ↔ O.before a b)
```

</details>

### Realization.NumericalCompile

A numerical function implements the actual machine's source-to-program compilation on the selected machine encoding. Compiler correctness and domain exactness remain separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L52-L53)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalCompile {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.source E.program M.compile
```

</details>

### Realization.NumericalDescentLabel

A program in the fixed total numerical ABI computes the quote map of a DescentSpec on every typed input encoding. Unlike EffectiveDescentLabel, this specifies a total numerical denotation rather than a computation graph.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L87-L91)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalDescentLabel {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) (N : NumericABI)
    (src : CodeEncoding State) (dst : CodeEncoding Code) :=
  Capability.Realization.TypedNumericalRealization N src dst D.quote
```

</details>

### Realization.NumericalEmbedding

A program in the chosen numerical ABI computes the strict embedding's map on every typed input encoding. Primitive-recursiveness follows only if that ABI is actually a PR program syntax.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L64-L67)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalEmbedding {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s)
    (N : NumericABI) (src : CodeEncoding A) (dst : CodeEncoding B) :=
  Capability.Realization.TypedNumericalRealization N src dst E.embed
```

</details>

### Realization.NumericalInit

A numerical function computes the actual initial machine state from an encoded source proof. It binds the numerical trajectory to the specified launch routine.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L58-L59)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalInit {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.source E.state M.init
```

</details>

### Realization.NumericalLegality

An accepted numerical program recognizes precisely which encoded typed notation codes are legal. It does not require rejection of numbers that decode to no typed object.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L39-L40)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalLegality {Code : Type u} (O : Order Code) (E : CodeEncoding Code) (N : NumericABI) (index : Nat) : Prop :=
  N.check index = true ∧ ∀ a, N.denote index (E.encode a) = 1 ↔ O.legal a
```

</details>

### Realization.NumericalMachineTranslation

A compiler translates each accepted numerical ABI index into an accepted program of a specified computation presentation, with evaluation equal to the ABI denotation on every number. This gives an actual implementation of the numerical language.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L103-L106)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.NumericalMachineTranslation (N : NumericABI) (C : ComputationPresentation) where
  compile : Nat → Nat
  checked : ∀ i, N.check i = true → C.accepts (compile i) = true
  exact : ∀ i n, N.check i = true → C.evaluates (compile i) n (N.denote i n)
```

</details>

### Realization.NumericalQuote

A numerical function implements the actual machine state's ordinal quotation, on the selected state and rank encodings. It does not assert that quotations are legal or decreasing.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L76-L77)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalQuote {S : Signature} (M : Machine S) {Code : Type} {O : Order Code} (R : RankSpec M O) (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.state E.rank R.quote
```

</details>

### Realization.NumericalUpdate

A numerical function implements the machine update on encoded state/label inputs, returning the specified encoded result, including its failure case. It captures the actual numerical one-step machine boundary.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L70-L71)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalUpdate {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N (fun x : S.State × Label S => E.updateInput x.1 x.2) E.result (fun x => M.update x.1 x.2)
```

</details>

### Realization.NumericalView

A numerical function implements extraction of the target view from an actual encoded machine state. This permits checking runtime correspondence numerically.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L64-L65)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.NumericalView {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.state E.view M.view
```

</details>

### Realization.PairDecoding

A partial decoder for the ABI's pair encoding with both a round-trip law and canonicality on successful raw decodes. Such a decoder is required to state correctness on malformed pairs.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L57-L60)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.PairDecoding (N : NumericABI) where
  decode : Nat → Option (Nat × Nat)
  roundTrip : ∀ m n, decode (N.pairInput m n) = some (m,n)
  canonical : ∀ x m n, decode x = some (m,n) → N.pairInput m n = x
```

</details>

### Realization.PredicateRealization

An accepted program index recognizes the supplied predicate on the nominated typed encodings by returning one exactly when the predicate holds. Total bit-valued outputs on arbitrary raw inputs are a different obligation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L16-L16)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.PredicateRealization := @OrdinalAnalysis.Operational.PredicateRealization
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L222-L225)

```lean
structure PredicateRealization {A : Type} (N : NumericABI)
    (encode : A → Nat) (P : A → Prop) where
  index : Nat
  exact : N.check index = true ∧ ∀ a, N.denote index (encode a) = 1 ↔ P a
```

</details>

### Realization.PrimitiveFunction

A literal primitive symbol with a checked arity and exact numerical function meaning on the prescribed argument list. This is an interface for actual primitive symbols, not an assertion that arbitrary functions are PR.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L25-L25)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.PrimitiveFunction := @OrdinalAnalysis.Operational.PrimitiveFunction
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L281-L288)

```lean
structure PrimitiveFunction {A : Type}
    (check : Nat → Bool) (arity : Nat → Nat) (primitive : Nat → List Nat → Nat)
    (args : A → List Nat) (f : A → Nat) where
  index : Nat
  expectedArity : Nat
  checked : check index = true ∧ arity index = expectedArity
  inputArity : ∀ a, (args a).length = expectedArity
  exact : ∀ a, primitive index (args a) = f a
```

</details>

### Realization.PrimitivePredicate

A literal primitive symbol with verified arity whose evaluation equals the designated numerical truth value exactly for the specified predicate. Meaning of other output values is not inferred.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L22-L22)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.PrimitivePredicate := @OrdinalAnalysis.Operational.PrimitivePredicate
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Operational.lean#L272-L279)

```lean
structure PrimitivePredicate {A : Type}
    (check : Nat → Bool) (arity : Nat → Nat) (primitive : Nat → List Nat → Nat)
    (args : A → List Nat) (P : A → Prop) (v : Nat) where
  index : Nat
  expectedArity : Nat
  checked : check index = true ∧ arity index = expectedArity
  inputArity : ∀ a, (args a).length = expectedArity
  exact : ∀ a, primitive index (args a) = v ↔ P a
```

</details>

### Realization.ProofCodec

A canonical codec for the actual proof-data type of a calculus. This supplies the encoding and partial decoding, not a proof checker.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L204-L204)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.ProofCodec (C : Calculus) := CodeEncoding C.Proof
```

</details>

### Realization.ProofDecoderRealization

A numerical function implements the proof codec's partial decoder on every input number, using the prescribed output encoding of optional proof data.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L220-L222)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.ProofDecoderRealization (C : Calculus) (P : Capability.Realization.ProofCodec C)
    (N : NumericABI) (output : CodeEncoding (Option C.Proof)) :=
  Operational.FunctionRealization N id output.encode P.decode
```

</details>

### Realization.ProofEncoderRealization

A numerical function implements the actual proof-code encoder on typed encodings of proof data. Encoding law and numerical realization are distinct.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L216-L218)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.ProofEncoderRealization (C : Calculus) (P : Capability.Realization.ProofCodec C)
    (N : NumericABI) (input : CodeEncoding C.Proof) :=
  Operational.FunctionRealization N input.encode id P.encode
```

</details>

### Realization.RawArithmeticDecision

Two accepted numerical programs produce bits on every raw input, including malformed codes, and exactly implement legality and comparison under the supplied codec and pair decoder. Stronger than typed-only numerical decision.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L65-L75)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.RawArithmeticDecision {Code : Type u} (O : Order Code)
    (E : CodeEncoding Code) (N : NumericABI) (P : Capability.Realization.PairDecoding N) where
  legalIndex : Nat
  compareIndex : Nat
  legalCheck : N.check legalIndex = true
  compareCheck : N.check compareIndex = true
  legalBit : ∀ n, N.denote legalIndex n = 0 ∨ N.denote legalIndex n = 1
  compareBit : ∀ x, N.denote compareIndex x = 0 ∨ N.denote compareIndex x = 1
  legalExact : ∀ n, N.denote legalIndex n = 1 ↔ rawLegal O E n
  compareExact : ∀ x, N.denote compareIndex x = 1 ↔
    ∃ m n, P.decode x = some (m,n) ∧ rawBefore O E m n
```

</details>

### Realization.RawFunctionRealization

An accepted numerical program agrees on all raw numbers with decode, apply the supplied typed function, and encode the optional result. Invalid input codes must yield the specified none encoding.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L25-L30)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.RawFunctionRealization {A : Type u} {B : Type v} (N : NumericABI)
    (input : CodeEncoding A) (result : CodeEncoding (Option B))
    (f : A → B) where
  index : Nat
  checked : N.check index = true
  exact : ∀ n, N.denote index n = result.encode ((input.decode n).map f)
```

</details>

### Realization.RawNumericalDescentLabel

A raw numerical implementation of the exact quote map which also specifies rejection of malformed state codes. The quote still requires independent legality and strict descent laws.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L93-L97)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.RawNumericalDescentLabel {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) (N : NumericABI)
    (src : CodeEncoding State) (dst : CodeEncoding (Option Code)) :=
  Capability.Realization.RawFunctionRealization N src dst D.quote
```

</details>

### Realization.RawNumericalEmbedding

A raw numerical implementation of a supplied strict embedding, with exact rejection of malformed source codes. It does not merely agree with the map on already legal encodings.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L70-L73)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Realization.RawNumericalEmbedding {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s)
    (N : NumericABI) (src : CodeEncoding A) (dst : CodeEncoding (Option B)) :=
  Capability.Realization.RawFunctionRealization N src dst E.embed
```

</details>

### Realization.RawProofCheck

An accepted numerical program returns a bit on every raw input, accepting exactly a decodable pair of proof and judgment codes with syntactically accepted proof data. It specifies malformed input behavior and is stronger than an abstract checker.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L230-L236)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.RawProofCheck (C : Calculus) (P : Capability.Realization.ProofCodec C) (J : Capability.Realization.JudgmentCodec C)
    (N : NumericABI) (D : Capability.Realization.PairDecoding N) where
  index : Nat
  checked : N.check index = true
  bit : ∀ n, N.denote index n = 0 ∨ N.denote index n = 1
  exact : ∀ n, N.denote index n = 1 ↔
    ∃ p j, D.decode n = some (p,j) ∧ Calculus.RawAccepted C P J p j
```

</details>

### Realization.TypedComparisonProgram

A concrete binary program in an arity-indexed syntax computes the strict comparison correctly on all legal encoded pairs. The program type enforces arity; raw malformed checking is separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L102-L107)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.TypedComparisonProgram {Code : Type} (O : Order Code)
    (Program : Nat → Type) (eval : (n : Nat) → Program n → (Fin n → Nat) → Nat)
    (encode : Code → Nat) where
  program : Program 2
  exact : ∀ x y, O.legal x → O.legal y →
    (eval 2 program (fun i => if i.val = 0 then encode x else encode y) = 1 ↔ O.before x y)
```

</details>

### Realization.TypedLegalityProgram

A concrete unary program in an arity-indexed syntax computes legality on encoded typed values. It supplies actual program data, not just an abstract Boolean function.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L96-L100)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.TypedLegalityProgram {Code : Type} (O : Order Code)
    (Program : Nat → Type) (eval : (n : Nat) → Program n → (Fin n → Nat) → Nat)
    (encode : Code → Nat) where
  program : Program 1
  exact : ∀ x, eval 1 program (fun _ => encode x) = 1 ↔ O.legal x
```

</details>

### Realization.TypedNumericalRealization

An accepted program in the fixed numerical ABI computes the given function on encodings of all typed inputs. It does not specify malformed input behavior; the raw version does.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L35-L40)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Realization.TypedNumericalRealization {A : Type u} {B : Type v}
    (N : NumericABI) (src : CodeEncoding A) (dst : CodeEncoding B)
    (f : A → B) where
  index : Nat
  checked : N.check index = true
  exact : ∀ a, N.denote index (src.encode a) = dst.encode (f a)
```

</details>

## Strategy

8 contracts. Properties of a fixed information problem and actual strategy transcript trees. The intrinsic minima are mathematical capabilities, not a fourth competing ordinal analysis.

### Strategy.AllCorrectStrategyTreesWF

For every correct strategy of the independently fixed reading problem, the actual reachable-transcript step relation is well-founded. This makes ordinal ranks available for arbitrary strategies, rather than just the compiler's output.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L28-L29)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Strategy.AllCorrectStrategyTreesWF (P : ReadingProblem) : Prop :=
  ∀ S, P.Correct S → WellFounded (P.step S)
```

</details>

### Strategy.ExactStrategyRankRecursion

Every correct strategy's supplied transcript rank satisfies the exact child-successor least-upper-bound law. It distinguishes actual query-tree rank from an upper estimate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L34-L35)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Strategy.ExactStrategyRankRecursion {Rank : Type v} (P : ReadingProblem) (le : Rank → Rank → Prop) (succ : Rank → Rank) (rank : P.Strategy → P.Transcript → Rank) : Prop :=
  ∀ S, P.Correct S → Capability.Calibration.RankRecursion (P.step S) le succ (rank S)
```

</details>

### Strategy.RestrictedStrategyOptimality

A correct strategy with a witness in a nominated realization family minimizes initial rank over every correct strategy carrying that family witness. Computable, PR, oracle-computable, resource-bounded, or unrestricted strategies can be separate families.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L50-L58)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strategy.RestrictedStrategyOptimality {Rank : Type v}
    (P : ReadingProblem) (le : Rank → Rank → Prop) (succ : Rank → Rank)
    (rank : P.Strategy → P.Transcript → Rank)
    (ranks : Capability.Strategy.StrategyRanks P le succ rank)
    (Realizes : P.Strategy → Sort u) where
  strategy : P.Strategy
  correct : P.Correct strategy
  realization : Realizes strategy
  lower : ∀ S, P.Correct S → Realizes S → le (rank strategy []) (rank S [])
```

</details>

### Strategy.StrategyAnswersCorrectly

Whenever the strategy reaches a terminal answer on an oracle, that answer satisfies the independent correctness condition. This is the answer soundness condition, separate from eventual termination.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L13-L14)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Strategy.StrategyAnswersCorrectly (P : ReadingProblem) (S : P.Strategy) : Prop :=
  ∀ o t a, P.Reachable S o t → S t = .answer a → P.correct o a
```

</details>

### Strategy.StrategyLowerBound

The initial rank of a nominated strategy is no larger than that of any correct strategy. The nominated strategy's own correctness and exact rank interpretation are separate obligations.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L40-L41)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Strategy.StrategyLowerBound {Rank : Type v} (P : ReadingProblem) (le : Rank → Rank → Prop) (rank : P.Strategy → P.Transcript → Rank) (optimal : P.Strategy) : Prop :=
  ∀ S, P.Correct S → le (rank optimal []) (rank S [])
```

</details>

### Strategy.StrategyOptimality

A selected correct strategy with initial rank at most that of every correct strategy for the same problem. It uses the exact rank setup, but makes no assertion of an effective selector or an executable implementation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L56-L62)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strategy.StrategyOptimality {Rank : Type v} (P : ReadingProblem)
    (le : Rank → Rank → Prop) (succ : Rank → Rank)
    (rank : P.Strategy → P.Transcript → Rank)
    (ranks : Capability.Strategy.StrategyRanks P le succ rank) where
  strategy : P.Strategy
  correct : P.Correct strategy
  lower : ∀ S, P.Correct S → le (rank strategy []) (rank S [])
```

</details>

### Strategy.StrategyRanks

Combines well-foundedness and the exact rank-recursion laws for the actual trees of every correct strategy. This is the mathematical setup required to discuss strategy rank optimality.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L48-L52)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strategy.StrategyRanks {Rank : Type v}
    (P : ReadingProblem) (le : Rank → Rank → Prop)
    (succ : Rank → Rank) (rank : P.Strategy → P.Transcript → Rank) : Prop where
  wf : ∀ S, P.Correct S → WellFounded (P.step S)
  exact : ∀ S, P.Correct S → Capability.Calibration.RankRecursion (P.step S) le succ (rank S)
```

</details>

### Strategy.StrategyTerminates

For every oracle, a finite reachable transcript exists on which the strategy returns an answer. Correctness of that answer is an independent law.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L10-L11)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Strategy.StrategyTerminates (P : ReadingProblem) (S : P.Strategy) : Prop :=
  ∀ o, ∃ t a, P.Reachable S o t ∧ S t = .answer a
```

</details>

## Operator

18 contracts. Functorial order transformations and transformations of those functors, with finite support and well-order preservation separated. Dilator and ptyx-style witnesses require their actual support and naturality laws.

### Operator.DilatorSpec

A finite-support order functor with a proof of well-order preservation. It is the specified dilator contract, not merely a named operation on ordinals.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L64-L66)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.DilatorSpec (F : OrderFunctor.{u}) where
  support : Capability.Operator.FiniteSupport F
  preserves : Capability.Operator.WellOrderPreservation F
```

</details>

### Operator.FiniteSupport

Supplies an actual finite list of input elements supporting each output element, with naturality and exact range characterization under all embeddings. Finite support by itself does not assert well-order preservation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L47-L54)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.FiniteSupport (F : OrderFunctor.{u}) where
  support : (A : RelationalOrder.{u}) → (F.obj A).Carrier → List A.Carrier
  natural : ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x b,
    b ∈ support B ((F.map f).embed x) ↔
      ∃ a, a ∈ support A x ∧ f.embed a = b
  range : ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) y,
    (∃ x, (F.map f).embed x = y) ↔
      ∀ b, b ∈ support B y → ∃ a, f.embed a = b
```

</details>

### Operator.FunctorEmbedding

A natural family of component order embeddings from one order functor to another. It specifies compatibility with maps, not just domination of ordinal values.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L69-L73)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.FunctorEmbedding (F G : OrderFunctor.{u}) where
  component : (A : RelationalOrder.{u}) → RelationalEmbedding (F.obj A) (G.obj A)
  natural : ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x,
    (component B).embed ((F.map f).embed x) =
      (G.map f).embed ((component A).embed x)
```

</details>

### Operator.HigherFiniteSupport

Supplies finite supported probe terms for the nominated class of admitted input functors, with naturality and exact range. Admission may be trivial or require an actual finite-support dictionary (predilators). These are parameters of one capability, not separate IDs.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L129-L140)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.HigherFiniteSupport (P : HigherOperator.{u})
    (probe : Nat → RelationalOrder.{u}) (Admitted : OrderFunctor.{u} → Sort v) where
  support : ∀ {F : OrderFunctor.{u}}, Admitted F → (A : RelationalOrder.{u}) →
    ((P.obj F).obj A).Carrier → List (OperatorSupportTerm probe F)
  natural : ∀ {F G : OrderFunctor.{u}} (hF : Admitted F) (hG : Admitted G)
    (e : Capability.Operator.FunctorEmbedding F G) A x y,
    y ∈ support hG A (((P.map e).component A).embed x) ↔
      ∃ t, t ∈ support hF A x ∧ OperatorSupportTerm.transport e t = y
  range : ∀ {F G : OrderFunctor.{u}} (_hF : Admitted F) (hG : Admitted G)
    (e : Capability.Operator.FunctorEmbedding F G) A y,
    (∃ x, ((P.map e).component A).embed x = y) ↔
      ∀ t, t ∈ support hG A y → ∃ s, OperatorSupportTerm.transport e s = t
```

</details>

### Operator.HigherOperatorCompositionLaw

Applying the higher operator to a composite natural embedding agrees pointwise with composing its images. This verifies the functorial composition law at the operator level.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L44-L46)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.HigherOperatorCompositionLaw (P : HigherOperator.{u}) : Prop :=
  ∀ {F G H : OrderFunctor.{u}} (f : Capability.Operator.FunctorEmbedding F G) (g : Capability.Operator.FunctorEmbedding G H) A x,
    ((P.map (Capability.Operator.FunctorEmbedding.comp f g)).component A).embed x = ((P.map g).component A).embed (((P.map f).component A).embed x)
```

</details>

### Operator.HigherOperatorIdentityLaw

The higher operator maps an identity natural embedding to the pointwise identity on its output functors. This is the second-type identity law, independent of finite support.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L38-L39)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.HigherOperatorIdentityLaw (P : HigherOperator.{u}) : Prop :=
  ∀ F A x, ((P.map (Capability.Operator.FunctorEmbedding.id F)).component A).embed x = x
```

</details>

### Operator.HigherSupportExactRange

An element lies in the range of an induced higher-operator map exactly when its finite supported probe terms come from the admitted source functor. The input admission evidence is fixed as a parameter.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L73-L80)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.HigherSupportExactRange (P : HigherOperator.{u})
    (probe : Nat → RelationalOrder.{u}) (Admitted : OrderFunctor.{u} → Sort v)
    (support : ∀ {F : OrderFunctor.{u}}, Admitted F → (A : RelationalOrder.{u}) →
      ((P.obj F).obj A).Carrier → List (OperatorSupportTerm probe F)) : Prop :=
  ∀ {F G : OrderFunctor.{u}} (hF : Admitted F) (hG : Admitted G)
    (e : Capability.Operator.FunctorEmbedding F G) A y,
    (∃ x, ((P.map e).component A).embed x = y) ↔
      ∀ t, t ∈ support hG A y → ∃ s, OperatorSupportTerm.transport e s = t
```

</details>

### Operator.HigherSupportNatural

Support membership transforms exactly under higher-operator maps between input functors carrying the nominated admission evidence. The admission family and probes are explicit parameters.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L58-L65)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.HigherSupportNatural (P : HigherOperator.{u})
    (probe : Nat → RelationalOrder.{u}) (Admitted : OrderFunctor.{u} → Sort v)
    (support : ∀ {F : OrderFunctor.{u}}, Admitted F → (A : RelationalOrder.{u}) →
      ((P.obj F).obj A).Carrier → List (OperatorSupportTerm probe F)) : Prop :=
  ∀ {F G : OrderFunctor.{u}} (hF : Admitted F) (hG : Admitted G)
    (e : Capability.Operator.FunctorEmbedding F G) A x y,
    y ∈ support hG A (((P.map e).component A).embed x) ↔
      ∃ t, t ∈ support hF A x ∧ OperatorSupportTerm.transport e t = y
```

</details>

### Operator.HigherWellOrderPreservation

The higher operator sends any functor with a DilatorSpec to a functor with a DilatorSpec. It states preservation at the next type, not just that one nominated output order is well-founded.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L150-L151)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.HigherWellOrderPreservation (P : HigherOperator.{u}) : Prop where
  preserve : ∀ D, Nonempty (Capability.Operator.DilatorSpec D) → Nonempty (Capability.Operator.DilatorSpec (P.obj D))
```

</details>

### Operator.NaturalFunctorEmbedding

The supplied family of order embeddings commutes with every induced map on orders. It isolates naturality from the data of the component embeddings.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L51-L53)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.NaturalFunctorEmbedding {F G : OrderFunctor.{u}} (component : (A : RelationalOrder.{u}) → RelationalEmbedding (F.obj A) (G.obj A)) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x,
    (component B).embed ((F.map f).embed x) = (G.map f).embed ((component A).embed x)
```

</details>

### Operator.OperatorCompositionLaw

The order functor sends a composite embedding to the composite of the induced maps, pointwise. This is functoriality for a concrete order operation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L31-L33)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.OperatorCompositionLaw (F : OrderFunctor.{u}) : Prop :=
  ∀ {A B C : RelationalOrder.{u}} (f : RelationalEmbedding A B) (g : RelationalEmbedding B C) x,
    (F.map (RelationalEmbedding.comp f g)).embed x = (F.map g).embed ((F.map f).embed x)
```

</details>

### Operator.OperatorIdentityLaw

The order functor sends every identity embedding to the identity on its output elements. Identity and composition are independent laws.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L25-L26)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.OperatorIdentityLaw (F : OrderFunctor.{u}) : Prop :=
  ∀ A x, (F.map (RelationalEmbedding.id A)).embed x = x
```

</details>

### Operator.OperatorSupportExactRange

An output element lies in the image of an induced order embedding exactly when every element in its finite support lies in the original image. This enables reconstruction from finite data rather than mere monotonicity.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L18-L20)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.OperatorSupportExactRange (F : OrderFunctor.{u}) (support : (A : RelationalOrder.{u}) → (F.obj A).Carrier → List A.Carrier) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) y,
    (∃ x, (F.map f).embed x = y) ↔ ∀ b, b ∈ support B y → ∃ a, f.embed a = b
```

</details>

### Operator.OperatorSupportNatural

The support of an output element after applying a map is exactly the image of its original support. It makes finite support independent of the particular presentation of the input.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L11-L13)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.OperatorSupportNatural (F : OrderFunctor.{u}) (support : (A : RelationalOrder.{u}) → (F.obj A).Carrier → List A.Carrier) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x b,
    b ∈ support B ((F.map f).embed x) ↔ ∃ a, a ∈ support A x ∧ f.embed a = b
```

</details>

### Operator.WellOrderPreservation

The supplied order functor takes each well-founded input relation to a well-founded output relation. It is an ambient well-ordering principle, not an object-theory derivation or a finite-support proof.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L58-L59)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.WellOrderPreservation (F : OrderFunctor.{u}) : Prop where
  wf : ∀ A, WellFounded A.lt → WellFounded (F.obj A).lt
```

</details>

### Operator.GroundBasisExpansion

Each primitive is expanded into an open expression over a separately nominated fixed ground operator basis, with an exact law for all partial or defined ordinal/natural inputs. The sort map transports actual ground values only along equality, preventing a hidden semantic encoding in the translation. The checked structural translation preserves closed term values; a closed boundary of the accepted basis cannot be exceeded by such expansions. This is a relative syntax and semantics contract, not an absolute judgment that the selected target basis is natural.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Conventional.lean#L104-L116)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.GroundBasisExpansion
    {G H : OperatorSignature} {Rank : Type v}
    (B : FirstOrderOrdinalBasis G Rank) (C : FirstOrderOrdinalBasis H Rank)
    (sortMap : Fin G.sortCount → Fin H.sortCount)
    (sortExact : ∀ s, C.sort (sortMap s) = B.sort s) where
  expand : (f : G.Symbol) →
    OpenOperatorTerm H (FirstOrderOrdinalBasis.ArgumentVariables sortMap f)
      (sortMap (G.spec f).output)
  exact : ∀ f args,
    B.transportValue C sortMap sortExact (G.spec f).output (B.primitive f args) =
      C.interpretation.evalOpen
        (fun k (x : FirstOrderOrdinalBasis.ArgumentVariables sortMap f k) => x.property ▸ B.transportValue C sortMap sortExact
          ((G.spec f).input.get x.val) (args x.val)) (expand f)
```

</details>

### Operator.NormalSupportCut

A specified natural marker into a finite-support order functor cuts off exactly those terms whose entire support lies strictly below the marked input. The contract is the strong support-defined normality of a predilator; it is independent of well-order preservation. Even this law can conceal arbitrary well-ordered support-free labels, so it is not an independence or naturalness assertion.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/NormalOperators.lean#L29-L34)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Operator.NormalSupportCut (F : OrderFunctor.{u})
    (S : Capability.Operator.FiniteSupport F)
    (marker : Capability.Operator.FunctorEmbedding OrderFunctor.idFunctor F) : Prop where
  exactCut : ∀ A (t : (F.obj A).Carrier) (x : A.Carrier),
    (F.obj A).lt t ((marker.component A).embed x) ↔
      ∀ a, a ∈ S.support A t → A.lt a x
```

</details>

### Operator.InitialEmbeddingPreservation

Every actual functor map of an initial-segment order embedding has predecessor-closed image. This law is separate from general functoriality or preservation of well-foundedness. It follows from the support-cut normality law with exact finite supports, and is useful for coherent ordinal notation cuts.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/NormalOperators.lean#L37-L39)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Operator.InitialEmbeddingPreservation (F : OrderFunctor.{u}) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (e : RelationalEmbedding A B),
    e.InitialImage → (F.map e).InitialImage
```

</details>

## Resource

7 contracts. Natural-number bounds on specified admitted traces, histories, and static source width, together with sharpness when attained. These are distinct from ordinal rank.

### Resource.HistoryCostAttained

For each nominated input, some admitted history realizes the exact stated natural-number cost bound. It gives sharpness of a history accounting bound.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L30-L31)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Resource.HistoryCostAttained {Input History : Type} (admitted : Input → History → Prop) (cost : History → Nat) (bound : Input → Nat) : Prop :=
  ∀ n, ∃ h, admitted n h ∧ cost h = bound n
```

</details>

### Resource.HistoryCostUpper

Every history admitted for an input has natural-number cost at most the nominated bound of that input. The cost and admission rules are parameters; ordinal rank is not inferred.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L24-L25)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Resource.HistoryCostUpper {Input History : Type} (admitted : Input → History → Prop) (cost : History → Nat) (bound : Input → Nat) : Prop :=
  ∀ n h, admitted n h → cost h ≤ bound n
```

</details>

### Resource.StaticWidth

The width computed from an admitted proof is at most a specified natural-number function of its pre-execution resource measure. It makes the machine restriction depend on input structure rather than on future replies.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Families.lean#L45-L48)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Resource.StaticWidth {Proof : Type u}
    (admitted : Proof → Prop) (resource width : Proof → Nat)
    (bound : Nat → Nat) : Prop where
  upper : ∀ p, admitted p → width p ≤ bound (resource p)
```

</details>

### Resource.TraceCostAttained

For each nominated index, some actual labeled transition trace in the specified admitted trace family attains the cost bound. It is the exactness witness for trace accounting.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L18-L19)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Resource.TraceCostAttained {S : Signature} (T : Target S) (cost : List (Label S) → Nat) (admissible : Nat → S.View → List (Label S) → S.View → Prop) (bound : Nat → Nat) : Prop :=
  ∀ n, ∃ x ls y, Trace T x ls y ∧ admissible n x ls y ∧ cost ls = bound n
```

</details>

### Resource.TraceCostUpper

Every actual trace satisfying the specified index-dependent admission predicate has natural-number cost at most the supplied bound. Distinguishes actual runtime costs from semantic rank.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L12-L13)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Resource.TraceCostUpper {S : Signature} (T : Target S) (cost : List (Label S) → Nat) (admissible : Nat → S.View → List (Label S) → S.View → Prop) (bound : Nat → Nat) : Prop :=
  ∀ n x ls y, Trace T x ls y → admissible n x ls y → cost ls ≤ bound n
```

</details>

### Resource.LeastWitnessCost

Exact attained least cost under the specified validity relation and cost metric; the missing-value case asserts that no witness exists. The selected metric could be bit cap, operations, or failed-edge prefix length; this is not a representation invariance or an executable search.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L152-L157)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Resource.LeastWitnessCost {Stage : Type u} {Candidate : Type v}
    (valid : Stage → Candidate → Prop) (cost : Stage → Candidate → Nat)
    (minimum : Stage → Option Nat) : Prop where
  someExact : ∀ h m, minimum h = some m ↔
    (∃ c, valid h c ∧ cost h c = m) ∧ ∀ c, valid h c → m ≤ cost h c
  noneExact : ∀ h, minimum h = none ↔ ¬ ∃ c, valid h c
```

</details>

### Resource.FeasibleCostEquivalence

Two witness representations have the same set of attainable costs at every stage under separately nominated validity and cost functions. This suffices for equality of exact least-witness costs. Equivalent feasibility alone does not imply this, and no invariance under unspecified encodings is presumed.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L162-L167)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Resource.FeasibleCostEquivalence {Stage : Type u}
    {Left : Type v} {Right : Type w}
    (leftValid : Stage → Left → Prop) (leftCost : Stage → Left → Nat)
    (rightValid : Stage → Right → Prop) (rightCost : Stage → Right → Nat) : Prop where
  exact : ∀ h m, (∃ c, leftValid h c ∧ leftCost h c = m) ↔
    ∃ c, rightValid h c ∧ rightCost h c = m
```

</details>

## Strength

10 contracts. Applications to formula independence and witness bounds, tied to specified theories, formulas, truth predicates and semantics.

### Strength.IndependenceSpec

The exact nominated sentence is true in the selected model, not provable in the specified calculus, and its syntactic negation is not provable there. This records two-sided independence rather than just a lower-bound intuition.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L14-L14)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Strength.IndependenceSpec := @OrdinalAnalysis.IndependenceSpec
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L95-L100)

```lean
structure IndependenceSpec {Formula : Type u}
    (provable : Formula → Prop) (neg : Formula → Formula)
    (trueInFixedModel : Formula → Prop) (p : Formula) : Prop where
  trueSentence : trueInFixedModel p
  notProved : ¬ provable p
  notRefuted : ¬ provable (neg p)
```

</details>

### Strength.WitnessBound

For every accepted sentence there exists a parameter in the nominated bound family such that each numerical input has a witness satisfying both the boundedness and truth conditions. This is a mathematical witness bound, not an effective witness program.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L11-L11)

<details>
<summary>Exact declaration and parameters</summary>

```lean
abbrev Capability.Strength.WitnessBound := @OrdinalAnalysis.WitnessBound
```

Underlying declaration: [source](../ordinal-analysis/OrdinalAnalysis/Spec.lean#L88-L91)

```lean
structure WitnessBound {Sentence : Type u} {Parameter : Type v}
    (accepted : Sentence → Prop) (holds : Sentence → Nat → Nat → Prop)
    (bound : Parameter → Nat → Nat → Prop) : Prop where
  sound : ∀ s, accepted s → ∃ p, ∀ n, ∃ w, bound p n w ∧ holds s n w
```

</details>

### Strength.ReflectionCalibration

Exact external equivalence between a nominated assertion (e.g. totality of a definite numerical clock or existence of an all-stream witness) and uniform reflection for a nominated formula fragment of a source presentation. The provability relation, fragment and semantic truth predicate are independent parameters; the result is not an object-base derivation.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L20-L22)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.ReflectionCalibration {Formula : Type u}
    (provable fragment truth : Formula → Prop) (assertion : Prop) : Prop where
  exact : assertion ↔ UniformReflection provable fragment truth
```

</details>

### Strength.ProvablyTotalDominance

A fixed total numerical function eventually strictly exceeds every actual function in the nominated certified-total family, pointwise on all sufficiently large inputs. It is not a computation realization or ordinal calibration. The certified family, exact semantics and computation witnesses remain separately specified.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L53-L56)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.ProvablyTotalDominance {Program : Type u}
    (certified : Program → Prop) (value : Program → Nat → Nat)
    (clock : Nat → Nat) : Prop where
  dominates : ∀ p, certified p → ∃ N, ∀ n, N ≤ n → value p n < clock n
```

</details>

### Strength.NextStageDominance

A given sequence of stages eventually exceeds every bound and has its next value eventually strictly above every nominated certified-total function evaluated at the preceding stage. A strict iterating step that bounds an eventual-dominance clock supplies this law. Different cost metrics and encodings are distinct parameters.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L60-L65)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.NextStageDominance {Program : Type u}
    (certified : Program → Prop) (value : Program → Nat → Nat)
    (stage : Nat → Nat) : Prop where
  unbounded : ∀ b, ∃ N, ∀ n, N ≤ n → b ≤ stage n
  dominates : ∀ p, certified p → ∃ N, ∀ n, N ≤ n →
    value p (stage n) < stage (n+1)
```

</details>

### Strength.ReflectionProgression

A nominated indexed family of proof systems in a common formula language extends earlier systems along the index relation and proves the separately specified earlier reflection formulas, whose meanings identify the exact reflection class. No soundness or ordinal increase follows solely from the contract.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L104-L110)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.ReflectionProgression {Index : Type u}
    {Formula : Type v} (before : Index → Index → Prop)
    (provable : Index → Formula → Prop) (fragment truth : Formula → Prop)
    (reflection : Index → Formula) : Prop where
  meaning : ∀ i, truth (reflection i) ↔ UniformReflection (provable i) fragment truth
  monotone : ∀ i j, before i j → ∀ f, provable i f → provable j f
  promotes : ∀ i j, before i j → provable j (reflection i)
```

</details>

### Strength.LimitTheoryUnion

Provability at each specified limit index is exactly membership in the union of provabilities at earlier indices. The order and limit predicates are parameters; effectiveness, concrete proof translation, soundness and ordinal norm continuity are separate.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L115-L119)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.LimitTheoryUnion {Index : Type u}
    {Formula : Type v} (before : Index → Index → Prop)
    (isLimit : Index → Prop) (provable : Index → Formula → Prop) : Prop where
  exact : ∀ i, isLimit i → ∀ f, provable i f ↔
    ∃ j, before j i ∧ provable j f
```

</details>

### Strength.StageFeasibility

Every fixed finite stage has an actual valid object. This states existence per stage only and does not give a chosen family, a recursive construction, compatibility, or a uniform proof in the source theory.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L130-L132)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.StageFeasibility {Candidate : Nat → Type u}
    (valid : ∀ n, Candidate n → Prop) : Prop where
  existsStage : ∀ n, ∃ c, valid n c
```

</details>

### Strength.StageCoherence

A selected valid object at every finite stage, with the nominated compatibility law holding between consecutive objects. This is actual family data, not just pointwise existence, and is not by itself a numerical realization or a claim of literal equality of all old presentation codes.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean#L136-L141)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.StageCoherence {Candidate : Nat → Type u}
    (valid : ∀ n, Candidate n → Prop)
    (compatible : ∀ n, Candidate n → Candidate (n+1) → Prop) where
  select : ∀ n, Candidate n
  legal : ∀ n, valid n (select n)
  coherent : ∀ n, compatible n (select n) (select (n+1))
```

</details>

### Strength.FiniteWFReduction

The stage validation assertion is equivalent to well-foundedness of every relation in a specified finite relation roster. This applies to finite conflict and hitting-set extraction from algebraic constraints, and is not a claim that the relation roster was independently generated or is computable unless its numerical realization is separately supplied.

[Canonical Lean definition](../ordinal-analysis/OrdinalAnalysis/FiniteConflict.lean#L12-L14)

<details>
<summary>Exact declaration and parameters</summary>

```lean
structure Capability.Strength.FiniteWFReduction {Stage : Type u} {Code : Type v}
    (validation : Stage → Prop) (relations : Stage → List (Code → Code → Prop)) : Prop where
  exact : ∀ h, validation h ↔ ∀ r, r ∈ relations h → WellFounded r
```

</details>

## Regeneration

Run python3 generate-capability-guide.py after editing the canonical ID manifest, prose explanations or corresponding definitions. The generator rejects missing or duplicate explanations and missing or ambiguous canonical declarations.
