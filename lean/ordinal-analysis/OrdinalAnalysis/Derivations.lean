import OrdinalAnalysis.Justification
import OrdinalAnalysis.Realization

set_option autoImplicit false
namespace OrdinalAnalysis

/-- Identifies the actual judgment grammar, proof-data grammar and checker.
A name is metadata, not an assertion of soundness or derivability. Formula
syntax is separate from the closed judgment to which a formula is sent.
Open/multi-conclusion judgments need not be of this form. -/
structure Calculus where
  name : String
  Formula : Type
  Judgment : Type
  Proof : Type
  closed : Formula → Judgment
  checks : Proof → Judgment → Bool
  accepts : Proof → Judgment → Prop

def Calculus.ofPresentation (name : String) (W : Operational.WeakBasePresentation) : Calculus where
  name := name
  Formula := W.Formula
  Judgment := W.Formula
  Proof := W.Proof
  closed := id
  checks := W.checks
  accepts := W.proves

def Calculus.ofNamedBase (B : NamedBase) : Calculus :=
  Calculus.ofPresentation B.name B.presentation

def Calculus.ofOperational {S : Operational.Signature}
    (T : Operational.Target S) (name : String) (check : S.Source → S.Judgment → Bool) : Calculus where
  name := name
  Formula := S.Judgment
  Judgment := S.Judgment
  Proof := S.Source
  closed := id
  checks := check
  accepts := fun p j => T.source p ∧ T.infer p = some j

def Calculus.Derivable (C : Calculus) (j : C.Judgment) : Prop :=
  ∃ p, C.accepts p j

abbrev Capability.Derivation.LiteralProof (C : Calculus) (j : C.Judgment) :=
  ObjectProof C.checks j

/-- A presentation whose object derivability is a proposition (often
an inductive relation). No materializable proof-code type or checker is
assumed. This matches literal object-calculus theorems such as a
PRA `Derives` statement without identifying them with proof bytes. -/
structure JudgmentPresentation where
  name : String
  Formula : Type
  Judgment : Type
  closed : Formula → Judgment
  derives : Judgment → Prop

def JudgmentPresentation.ofCalculus (C : Calculus) : JudgmentPresentation where
  name := C.name
  Formula := C.Formula
  Judgment := C.Judgment
  closed := C.closed
  derives := C.Derivable

/-- A family of formulas and judgments interpreted in one fixed model
type. The caller separately chooses which models enter a soundness
or completeness statement. -/
structure CalculusSemantics (C : Calculus) where
  Model : Type
  formula : Model → C.Formula → Prop
  judgment : Model → C.Judgment → Prop


/-- A proof in the literal object judgment relation, not a code or data
producer for that proof. The judgment and presentation are fixed inputs. -/
abbrev Capability.Derivation.LiteralObjectDerivation (P : JudgmentPresentation) (j : P.Judgment) :=
  P.derives j

abbrev Capability.Derivation.ImplicitObjectSoundness (P : JudgmentPresentation) (host : P.Judgment → Prop) :=
  ∀ j, P.derives j → host j

abbrev Capability.Derivation.ImplicitObjectCompleteness (P : JudgmentPresentation) (host : P.Judgment → Prop) :=
  ∀ j, host j → P.derives j

/-- Explicit/implicit soundness and completeness for independently chosen
coded and Prop-derivability judgments on the same judgment grammar. -/
abbrev Capability.Derivation.MaterializationSound (C : Calculus) (derives : C.Judgment → Prop) :=
  ∀ p j, C.accepts p j → derives j

abbrev Capability.Derivation.MaterializationComplete (C : Calculus) (derives : C.Judgment → Prop) :=
  ∀ j, derives j → C.Derivable j

/-- A literal arithmetic descent derivation, not the assertion WO(D).
The nominated object formula's interpretation states exactly that every
accepted contradiction code yields strict numerical descent at each
successive step in the nominated comparison. Computational realization
and materialization of the derivation remain separate contracts. -/
structure Capability.Justification.LiteralArithmeticDescent (P : JudgmentPresentation)
    (formula : P.Formula) (truth : P.Formula → Prop)
    (accept : Nat → Bool) (mark : Nat → Nat → Nat) (before : Nat → Nat → Bool) : Prop where
  meaning : Capability.Justification.FormulaMeaning truth formula
    (∀ p n, accept p = true → before (mark p (n+1)) (mark p n) = true)
  derivation : P.derives (P.closed formula)

/-- A relative-WF proof in a Prop-valued object derivability relation.
Its implication is a fixed nominated formula with exact meaning; the
premise is not supplied, and no data proof is asserted. -/
structure Capability.Justification.ImplicitRelativeWF {Code : Type} (P : JudgmentPresentation)
    (O : Order Code) (principle : Prop) (truth : P.Formula → Prop)
    (formula : P.Formula) : Prop where
  meaning : Capability.Justification.FormulaMeaning truth formula (principle → WellFoundedSpec O)
  derivation : P.derives (P.closed formula)

theorem Capability.Derivation.materializationSound_ofDerivationSound {C : Calculus} {derives : C.Judgment → Prop}
    (S : ∀ j, C.Derivable j → derives j) : Capability.Derivation.MaterializationSound C derives :=
  fun p j h => S j ⟨p,h⟩

theorem Capability.Derivation.materializationComplete_literalExists {C : Calculus} {derives : C.Judgment → Prop}
    (complete : Capability.Derivation.MaterializationComplete C derives)
    (check : ∀ p j, C.accepts p j → C.checks p j = true)
    (j : C.Judgment) (h : derives j) : Nonempty (Capability.Derivation.LiteralProof C j) := by
  obtain ⟨p,hp⟩ := complete j h
  exact ⟨⟨p,check p j hp⟩⟩

theorem Capability.Justification.ImplicitRelativeWF.toHost {Code : Type} {P : JudgmentPresentation}
    {O : Order Code} {principle : Prop} {truth : P.Formula → Prop}
    {formula : P.Formula} (R : Capability.Justification.ImplicitRelativeWF P O principle truth formula)
    (sound : ∀ f, P.derives (P.closed f) → truth f) :
    Capability.Justification.RelativeWellFoundedness O principle :=
  ⟨R.meaning.exact.mp (sound formula R.derivation)⟩

/-- The exact chosen proof-code acceptance relation. Sound and complete
directions are independently useful. -/
abbrev Capability.Derivation.CheckerAccepts (C : Calculus) :=
  ∀ p j, C.checks p j = true → C.accepts p j

abbrev Capability.Derivation.CheckerRecognizes (C : Calculus) :=
  ∀ p j, C.accepts p j → C.checks p j = true

structure Capability.Derivation.CheckerExact (C : Calculus) : Prop where
  sound : Capability.Derivation.CheckerAccepts C
  complete : Capability.Derivation.CheckerRecognizes C

/-- Host derivability is an independently specified predicate, e.g. an
inductive Lean judgment. It is not automatically truth in a model. -/
abbrev Capability.Derivation.DerivationSound (C : Calculus) (host : C.Judgment → Prop) :=
  ∀ p j, C.accepts p j → host j

abbrev Capability.Derivation.CheckerHostSound (C : Calculus) (host : C.Judgment → Prop) :=
  ∀ p j, C.checks p j = true → host j

/-- Completeness relative to the specified host judgment, expressed only
as existence of accepted concrete object proofs. -/
abbrev Capability.Derivation.HostCompleteness (C : Calculus) (host : C.Judgment → Prop) :=
  ∀ j, host j → C.Derivable j

/-- A proof-data producer from a supplied host judgment. This Type-valued
function may be noncomputable and may erase its Prop-valued input.
It is not an assertion that arbitrary Lean proofs can be quoted. -/
structure Capability.Derivation.HostReification (C : Calculus) (host : C.Judgment → Prop) where
  reify : (j : C.Judgment) → host j → C.Proof
  accepted : ∀ j h, C.accepts (reify j h) j

/-- Stronger evidence when the source judgment has actual host derivation
data in Type and can be supplied as input. -/
structure Capability.Derivation.DerivationReification (C : Calculus) (Host : C.Judgment → Type) where
  reify : (j : C.Judgment) → Host j → C.Proof
  accepted : ∀ j d, C.accepts (reify j d) j

/-- Numerical implementation of this exact data reifier on raw encodings.
The numerical ABI must itself be fixed and justified separately. -/
abbrev Capability.Realization.NumericReification (C : Calculus) {Host : C.Judgment → Type}
    (R : Capability.Derivation.DerivationReification C Host) (N : NumericABI)
    (input : CodeEncoding ((j : C.Judgment) × Host j))
    (result : CodeEncoding (Option C.Proof)) :=
  Capability.Realization.RawFunctionRealization N input result (fun x => R.reify x.1 x.2)

/-- Formula semantics agree with the nominated closed judgment, separately
from proof soundness, in the specified class of models. -/
abbrev Capability.Derivation.ClosedFormulaMeaning (C : Calculus) (S : CalculusSemantics C)
    (models : S.Model → Prop) :=
  ∀ m f, models m → (S.formula m f ↔ S.judgment m (C.closed f))

def CalculusSemantics.Validity (C : Calculus) (S : CalculusSemantics C)
    (models : S.Model → Prop) (j : C.Judgment) : Prop :=
  ∀ m, models m → S.judgment m j

abbrev Capability.Derivation.SemanticSoundness (C : Calculus) (S : CalculusSemantics C)
    (models : S.Model → Prop) :=
  Capability.Derivation.DerivationSound C (CalculusSemantics.Validity C S models)

abbrev Capability.Derivation.SemanticCompleteness (C : Calculus) (S : CalculusSemantics C)
    (models : S.Model → Prop) :=
  Capability.Derivation.HostCompleteness C (CalculusSemantics.Validity C S models)

/-- Interpretation at the chosen model is weaker than soundness for
every model of the base theory. -/
abbrev Capability.Derivation.FixedModelSoundness (C : Calculus) (S : CalculusSemantics C) (m : S.Model) :=
  Capability.Derivation.DerivationSound C (S.judgment m)

/-- Separately nominated names and relation semantics: these are just
canonical encodings unless a numerical correctness witness is supplied. -/
abbrev Capability.Realization.ProofCodec (C : Calculus) := CodeEncoding C.Proof
abbrev Capability.Realization.JudgmentCodec (C : Calculus) := CodeEncoding C.Judgment
abbrev Capability.Realization.FormulaCodec (C : Calculus) := CodeEncoding C.Formula

def Calculus.RawAccepted (C : Calculus) (P : Capability.Realization.ProofCodec C) (J : Capability.Realization.JudgmentCodec C)
    (p j : Nat) : Prop :=
  ∃ proof judgment, P.decode p = some proof ∧ J.decode j = some judgment ∧
    C.accepts proof judgment

/-- Separate executable encoder/decoder programs for a fixed proof
codec. Alternative source coding is an independent input; decoding
correctness covers every natural, including malformed codes. -/
abbrev Capability.Realization.ProofEncoderRealization (C : Calculus) (P : Capability.Realization.ProofCodec C)
    (N : NumericABI) (input : CodeEncoding C.Proof) :=
  Operational.FunctionRealization N input.encode id P.encode

abbrev Capability.Realization.ProofDecoderRealization (C : Calculus) (P : Capability.Realization.ProofCodec C)
    (N : NumericABI) (output : CodeEncoding (Option C.Proof)) :=
  Operational.FunctionRealization N id output.encode P.decode

abbrev Capability.Derivation.LiteralProofExists (C : Calculus) (j : C.Judgment) :=
  Nonempty (Capability.Derivation.LiteralProof C j)

/-- Complete literal raw proof-checker realization. Invalid pair, proof
or judgment codes must return zero; accepted proof/judgment pairs return
one. No quantifier restricted to valid encoded proof inputs. -/
structure Capability.Realization.RawProofCheck (C : Calculus) (P : Capability.Realization.ProofCodec C) (J : Capability.Realization.JudgmentCodec C)
    (N : NumericABI) (D : Capability.Realization.PairDecoding N) where
  index : Nat
  checked : N.check index = true
  bit : ∀ n, N.denote index n = 0 ∨ N.denote index n = 1
  exact : ∀ n, N.denote index n = 1 ↔
    ∃ p j, D.decode n = some (p,j) ∧ Calculus.RawAccepted C P J p j

/-- Independent formula and judgment translations. In particular this
asserts nothing about translating derivations. -/
abbrev Capability.Derivation.ClosedTranslation (S T : Calculus) (f : S.Formula → T.Formula)
    (j : S.Judgment → T.Judgment) :=
  ∀ a, j (S.closed a) = T.closed (f a)

abbrev Capability.Derivation.SyntacticPreservation (S T : Calculus) (map : S.Judgment → T.Judgment) :=
  ∀ j, S.Derivable j → T.Derivable (map j)

abbrev Capability.Derivation.SyntacticReflection (S T : Calculus) (map : S.Judgment → T.Judgment) :=
  ∀ j, T.Derivable (map j) → S.Derivable j

/-- Existential derivability transfer on a fragment is already useful
when no uniform proof compiler is supplied. -/
abbrev Capability.Derivation.FragmentConservation (S T : Calculus) (map : S.Judgment → T.Judgment)
    (fragment : S.Judgment → Prop) :=
  ∀ j, fragment j → T.Derivable (map j) → S.Derivable j

structure Capability.Derivation.SyntacticProofTranslation (S T : Calculus) (map : S.Judgment → T.Judgment) where
  transform : S.Proof → S.Judgment → T.Proof
  sound : ∀ p j, S.accepts p j → T.accepts (transform p j) (map j)

/-- Literal numerical proof translator, independently of whether the
target's semantics is stronger or weaker. -/
abbrev Capability.Realization.NumericProofTranslation {S T : Calculus} {map : S.Judgment → T.Judgment}
    (R : Capability.Derivation.SyntacticProofTranslation S T map) (N : NumericABI)
    (input : CodeEncoding (S.Proof × S.Judgment)) (result : CodeEncoding (Option T.Proof)) :=
  Capability.Realization.RawFunctionRealization N input result (fun x => R.transform x.1 x.2)

/-- A model map and pointwise semantic transfer are distinct from any
proof translation. Directions are separate capabilities. -/
abbrev Capability.Derivation.JudgmentSemanticPreservation {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Judgment → T.Judgment) :=
  ∀ m j, A.judgment m j → B.judgment (modelMap m) (map j)

abbrev Capability.Derivation.JudgmentSemanticReflection {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Judgment → T.Judgment) :=
  ∀ m j, B.judgment (modelMap m) (map j) → A.judgment m j

abbrev Capability.Derivation.FormulaSemanticPreservation {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Formula → T.Formula) :=
  ∀ m f, A.formula m f → B.formula (modelMap m) (map f)

abbrev Capability.Derivation.FormulaSemanticReflection {S T : Calculus}
    (A : CalculusSemantics S) (B : CalculusSemantics T)
    (modelMap : A.Model → B.Model) (map : S.Formula → T.Formula) :=
  ∀ m f, B.formula (modelMap m) (map f) → A.formula m f

/-- If both a proof-calculus soundness and suitable completeness theorem
are supplied, the independently specified host judgment can mediate
derivability comparison. No host-truth-to-provability inference alone. -/
theorem Capability.Derivation.syntacticPreservation_of_host {S T : Calculus}
    {map : S.Judgment → T.Judgment}
    {A : S.Judgment → Prop} {B : T.Judgment → Prop}
    (sound : Capability.Derivation.DerivationSound S A) (transfer : ∀ j, A j → B (map j))
    (complete : Capability.Derivation.HostCompleteness T B) : Capability.Derivation.SyntacticPreservation S T map :=
  fun j ⟨p,h⟩ => complete _ (transfer _ (sound p j h))

theorem Capability.Derivation.ofPresentation_exact (name : String) (W : Operational.WeakBasePresentation) :
    Capability.Derivation.CheckerExact (Calculus.ofPresentation name W) :=
  ⟨fun p f h => (W.checkExact p f).mp h, fun p f h => (W.checkExact p f).mpr h⟩

theorem Capability.Derivation.ofNamedBase_exact (B : NamedBase) : Capability.Derivation.CheckerExact (Calculus.ofNamedBase B) :=
  ⟨fun p f h => (B.presentation.checkExact p f).mp h,
   fun p f h => (B.presentation.checkExact p f).mpr h⟩

theorem Capability.Derivation.checkerSound_of_exact {C : Calculus} {host : C.Judgment → Prop}
    (E : Capability.Derivation.CheckerAccepts C) (S : Capability.Derivation.DerivationSound C host) : Capability.Derivation.CheckerHostSound C host :=
  fun p j h => S p j (E p j h)

theorem Capability.Derivation.literalProof_to_host {C : Calculus} {host : C.Judgment → Prop}
    (H : Capability.Derivation.CheckerHostSound C host) {j : C.Judgment} (p : Capability.Derivation.LiteralProof C j) : host j :=
  H p.proof j p.accepted

theorem Capability.Derivation.host_exists_literalProof {C : Calculus} {host : C.Judgment → Prop}
    (E : Capability.Derivation.CheckerRecognizes C) (H : Capability.Derivation.HostCompleteness C host) (j : C.Judgment) (h : host j) :
    Nonempty (Capability.Derivation.LiteralProof C j) := by
  obtain ⟨p,hp⟩ := H j h
  exact ⟨⟨p,E p j hp⟩⟩

theorem Capability.Derivation.HostReification.toCompleteness {C : Calculus} {host : C.Judgment → Prop}
    (R : Capability.Derivation.HostReification C host) : Capability.Derivation.HostCompleteness C host :=
  fun j h => ⟨R.reify j h, R.accepted j h⟩

/-- Classical choice explicitly supplies a noncomputable producer;
this is not an executable reifier or materialized proof artifact. -/
noncomputable def Capability.Derivation.HostReification.ofCompleteness {C : Calculus} {host : C.Judgment → Prop}
    (H : Capability.Derivation.HostCompleteness C host) : Capability.Derivation.HostReification C host where
  reify := fun j h => Classical.choose (H j h)
  accepted := fun j h => Classical.choose_spec (H j h)

def Capability.Derivation.HostReification.literalProof {C : Calculus} {host : C.Judgment → Prop}
    (R : Capability.Derivation.HostReification C host) (E : Capability.Derivation.CheckerRecognizes C) (j : C.Judgment) (h : host j) :
    Capability.Derivation.LiteralProof C j :=
  ⟨R.reify j h, E _ _ (R.accepted j h)⟩

theorem Capability.Derivation.SyntacticProofTranslation.preservation {S T : Calculus} {map : S.Judgment → T.Judgment}
    (R : Capability.Derivation.SyntacticProofTranslation S T map) : Capability.Derivation.SyntacticPreservation S T map :=
  fun j ⟨p,h⟩ => ⟨R.transform p j, R.sound p j h⟩

theorem Capability.Derivation.SyntacticReflection.conservation {S T : Calculus} {map : S.Judgment → T.Judgment}
    (R : Capability.Derivation.SyntacticReflection S T map) (fragment : S.Judgment → Prop) :
    Capability.Derivation.FragmentConservation S T map fragment :=
  fun j _ h => R j h

theorem Capability.Realization.RawProofCheck.rejectMalformedPair {C : Calculus} {P : Capability.Realization.ProofCodec C}
    {J : Capability.Realization.JudgmentCodec C} {N : NumericABI} {D : Capability.Realization.PairDecoding N}
    (R : Capability.Realization.RawProofCheck C P J N D) (n : Nat) (h : D.decode n = none) :
    N.denote R.index n = 0 := by
  rcases R.bit n with z|o
  · exact z
  · obtain ⟨p,j,hp,_⟩ := (R.exact n).mp o
    rw [h] at hp
    cases hp

theorem Capability.Realization.RawProofCheck.rejectUnaccepted {C : Calculus} {P : Capability.Realization.ProofCodec C}
    {J : Capability.Realization.JudgmentCodec C} {N : NumericABI} {D : Capability.Realization.PairDecoding N}
    (R : Capability.Realization.RawProofCheck C P J N D) (p j : Nat) (h : ¬ Calculus.RawAccepted C P J p j) :
    N.denote R.index (N.pairInput p j) = 0 := by
  rcases R.bit (N.pairInput p j) with z|o
  · exact z
  · obtain ⟨a,b,ab,ha⟩ := (R.exact _).mp o
    rw [D.roundTrip] at ab
    cases ab
    exact False.elim (h ha)

theorem Capability.Realization.RawProofCheck.encoded {C : Calculus} {P : Capability.Realization.ProofCodec C}
    {J : Capability.Realization.JudgmentCodec C} {N : NumericABI} {D : Capability.Realization.PairDecoding N}
    (R : Capability.Realization.RawProofCheck C P J N D) (p : C.Proof) (j : C.Judgment) :
    N.denote R.index (N.pairInput (P.encode p) (J.encode j)) = 1 ↔ C.accepts p j := by
  constructor
  · intro h
    obtain ⟨a,b,ab,q,k,hq,hk,accepted⟩ := (R.exact _).mp h
    rw [D.roundTrip] at ab
    cases ab
    rw [P.decodeEncode] at hq
    rw [J.decodeEncode] at hk
    cases hq
    cases hk
    exact accepted
  · intro h
    exact (R.exact _).mpr
      ⟨P.encode p,J.encode j,D.roundTrip _ _,p,j,P.decodeEncode _,J.decodeEncode _,h⟩

end OrdinalAnalysis
