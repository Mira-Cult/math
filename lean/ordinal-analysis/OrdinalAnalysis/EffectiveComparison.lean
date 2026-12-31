import OrdinalAnalysis.Operational
import OrdinalAnalysis.Realization
import OrdinalAnalysis.Notation

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v

/-- A computational model with a possibly partial evaluation relation.
For a standard recursive machine model the relation is its actual
halting-computation graph. A numerical program is not claimed primitive
recursive merely from being accepted by this interface. -/
structure ComputationPresentation where
  name : String
  accepts : Nat → Bool
  evaluates : Nat → Nat → Nat → Prop

abbrev Capability.Realization.ComputationDeterministic (C : ComputationPresentation) :=
  ∀ p x y z, C.evaluates p x y → C.evaluates p x z → y = z

/-- Materialized machine index and termination/correctness on every
encoded input. Requires the independent deterministic computation model
to justify calling this a computable realization. No PR claim. -/
structure Capability.Realization.GraphFunctionRealization {A : Type u} {B : Type v}
    (C : ComputationPresentation) (encodeInput : CodeEncoding A)
    (encodeOutput : CodeEncoding B) (f : A → B) where
  index : Nat
  checked : C.accepts index = true
  computes : ∀ a, C.evaluates index (encodeInput.encode a) (encodeOutput.encode (f a))

/-- Universe-polymorphic checked numerical realization on canonical
typed inputs; compatible with the original Type-level Operational
function contract, without requiring a complete raw input decoder. -/
structure Capability.Realization.TypedNumericalRealization {A : Type u} {B : Type v}
    (N : NumericABI) (src : CodeEncoding A) (dst : CodeEncoding B)
    (f : A → B) where
  index : Nat
  checked : N.check index = true
  exact : ∀ a, N.denote index (src.encode a) = dst.encode (f a)

def Capability.Realization.TypedNumericalRealization.ofOperational {A B : Type} {N : NumericABI}
    {src : CodeEncoding A} {dst : CodeEncoding B} {f : A → B}
    (R : Operational.FunctionRealization N src.encode dst.encode f) :
    Capability.Realization.TypedNumericalRealization N src dst f :=
  ⟨R.index,R.exact.1,R.exact.2⟩

/-- A host proof of existence of a strict embedding can use choice and
need not supply an executable function. -/
abbrev Capability.Notation.HostEmbeddingExists {A : Type u} {B : Type v}
    (r : A → A → Prop) (s : B → B → Prop) := Nonempty (StrictEmbedding r s)

/-- A recursive-machine realization of the very map in the fixed strict
embedding. We do not replace its function by an extensionally unrelated
one with the same ceiling. -/
abbrev Capability.Realization.EffectiveEmbedding {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s)
    (C : ComputationPresentation) (src : CodeEncoding A) (dst : CodeEncoding B) :=
  Capability.Realization.GraphFunctionRealization C src dst E.embed

/-- A checked code in the specified total numerical ABI (e.g. a fixed PR
calculus). Separate from existence of an embedding and from general
recursive-machine computability. -/
abbrev Capability.Realization.NumericalEmbedding {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s)
    (N : NumericABI) (src : CodeEncoding A) (dst : CodeEncoding B) :=
  Capability.Realization.TypedNumericalRealization N src dst E.embed

/-- All-raw-code version with specified output on malformed inputs. -/
abbrev Capability.Realization.RawNumericalEmbedding {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s)
    (N : NumericABI) (src : CodeEncoding A) (dst : CodeEncoding (Option B)) :=
  Capability.Realization.RawFunctionRealization N src dst E.embed

abbrev Capability.Reduction.HostDescentLabelExists {State : Type u} {Code : Type v}
    (valid : State → Prop) (step : State → State → Prop) (O : Order Code) :=
  Nonempty (DescentSpec valid step O)

/-- The same *strictly decreasing* label from DescentSpec, realized by
a machine in a fixed partial computation presentation. -/
abbrev Capability.Realization.EffectiveDescentLabel {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) (C : ComputationPresentation)
    (src : CodeEncoding State) (dst : CodeEncoding Code) :=
  Capability.Realization.GraphFunctionRealization C src dst D.quote

abbrev Capability.Realization.NumericalDescentLabel {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) (N : NumericABI)
    (src : CodeEncoding State) (dst : CodeEncoding Code) :=
  Capability.Realization.TypedNumericalRealization N src dst D.quote

abbrev Capability.Realization.RawNumericalDescentLabel {State : Type u} {Code : Type v}
    {valid : State → Prop} {step : State → State → Prop} {O : Order Code}
    (D : DescentSpec valid step O) (N : NumericABI)
    (src : CodeEncoding State) (dst : CodeEncoding (Option Code)) :=
  Capability.Realization.RawFunctionRealization N src dst D.quote

/-- An explicit interpretation of checked numerical syntax into the
independently fixed recursive-machine model. Without it there is no
generic implication from the arbitrary supplied NumericABI to
computability in a particular model. -/
structure Capability.Realization.NumericalMachineTranslation (N : NumericABI) (C : ComputationPresentation) where
  compile : Nat → Nat
  checked : ∀ i, N.check i = true → C.accepts (compile i) = true
  exact : ∀ i n, N.check i = true → C.evaluates (compile i) n (N.denote i n)

def Capability.Realization.GraphFunctionRealization.ofNumerical {A : Type u} {B : Type v}
    {N : NumericABI} {C : ComputationPresentation}
    {src : CodeEncoding A} {dst : CodeEncoding B} {f : A → B}
    (T : Capability.Realization.NumericalMachineTranslation N C)
    (R : Capability.Realization.TypedNumericalRealization N src dst f) :
    Capability.Realization.GraphFunctionRealization C src dst f where
  index := T.compile R.index
  checked := T.checked R.index R.checked
  computes a := by
    rw [← R.exact a]
    exact T.exact R.index (src.encode a) R.checked

/-- Host comparison preservation follows from the fixed embedding
witness and is separate from any machine code used to run the map. -/
theorem Capability.Realization.EffectiveEmbedding.hostExists {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop} {E : StrictEmbedding r s}
    {C : ComputationPresentation} {src : CodeEncoding A} {dst : CodeEncoding B}
    (_realizer : Capability.Realization.EffectiveEmbedding E C src dst) : Capability.Notation.HostEmbeddingExists r s :=
  ⟨E⟩

/-- Treat the already supplied checked total numerical ABI as an
interpreted computation model. No generic claim that the ABI denotes
primitive-recursive (or recursive) functions is inferred. -/
def NumericABI.asComputation (N : NumericABI) (name : String) : ComputationPresentation where
  name := name
  accepts := N.check
  evaluates := fun c x y => N.denote c x = y

theorem NumericABI.asComputation_deterministic (N : NumericABI) (name : String) :
    Capability.Realization.ComputationDeterministic (N.asComputation name) :=
  fun _ _ _ _ h h' => h.symm.trans h'

def NumericABI.asComputationTranslation (N : NumericABI) (name : String) :
    Capability.Realization.NumericalMachineTranslation N (N.asComputation name) where
  compile := id
  checked := fun _ h => h
  exact := fun _ _ _ => rfl

/-! Realization evidence families for any map-based contract. These
are parameters, not additional capabilities. Host data carries no
effectivity guarantee. The other two use the existing exact code
contracts; their strength depends on the independently specified
interpreter/ABI, not on the name of this family. -/
namespace RealizationBackend

abbrev host {A : Type u} {B : Type v} (_ : A → B) := PUnit

abbrev recursive {A : Type u} {B : Type v} (C : ComputationPresentation)
    (src : CodeEncoding A) (dst : CodeEncoding B) (f : A → B) :=
  Capability.Realization.GraphFunctionRealization C src dst f ×
    PLift (Capability.Realization.ComputationDeterministic C)

abbrev numerical {A : Type u} {B : Type v} (N : NumericABI)
    (src : CodeEncoding A) (dst : CodeEncoding B) :=
  Capability.Realization.TypedNumericalRealization N src dst

/-- Reuse the exact same numerical code in its computation presentation. -/
def recursiveOfNumerical {A : Type u} {B : Type v}
    {N : NumericABI} {src : CodeEncoding A} {dst : CodeEncoding B}
    {f : A → B} (name : String) (R : numerical N src dst f) :
    recursive (N.asComputation name) src dst f :=
  ⟨Capability.Realization.GraphFunctionRealization.ofNumerical
      (N.asComputationTranslation name) R,
    ⟨N.asComputation_deterministic name⟩⟩

/-- Refine a numerical witness by a literal checked object proof of a
supplied formula about its exact code. The supplied checker and formula
must express the intended certification; no soundness is implicit. -/
abbrev objectCertifiedNumerical {A : Type u} {B : Type v}
    (N : NumericABI) (src : CodeEncoding A) (dst : CodeEncoding B)
    {Formula : Type} {Proof : Type}
    (checks : Proof → Formula → Bool) (claim : Nat → Formula) (f : A → B) :=
  (r : numerical N src dst f) × ObjectProof checks (claim r.index)

end RealizationBackend

end OrdinalAnalysis
