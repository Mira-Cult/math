import OrdinalAnalysisAdaptersTransfer436.HilbertJustification
import OrdinalAnalysis.Scoped
import OrdinalAnalysis.CertificateCost
import OrdinalAnalysisAdaptersTransfer436.CodedCalculus
import OrdinalAnalysisAdaptersTransfer436.PRACompleteness
import OrdinalAnalysisAdaptersTransfer436.SubsystemTransfer

/-!
# Selecting the checked arithmetic source and its proof format

Search terms · Hilbert certificate | materialization | host reification |
bit spectrum | serialized checker | model valuation | proof family

The object predicate is the original inductive derivability relation.
In particular the reification from that proposition uses choice. Reading
an already supplied serialized certificate is a different operation, and
reconstructs the exact supplied code. Model validity is a third predicate.
-/
set_option autoImplicit false
namespace ArithmeticWitnesses.Selection
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability
open OrdinalAnalysis.Subsystems

/-- Syntax, semantics and an independently fixed family of conclusions. -/
structure Source where
  c : Calculus
  derives : c.Judgment → Prop
  raw : RawCertificates c
  formulas : Capability.Realization.FormulaCodec c
  model : CalculusSemantics c
  Index : Type
  goal : Index → c.Judgment

namespace Source
variable (s : Source)
def native : JudgmentPresentation :=
  ⟨s.c.name,s.c.Formula,s.c.Judgment,s.c.closed,s.derives⟩

class Evidence where
  check : Derivation.CheckerExact s.c
  sound : Derivation.DerivationSound s.c s.derives
  complete : Derivation.HostCompleteness s.c s.derives
  agreement : Derivation.ClosedFormulaMeaning s.c s.model (fun _ => True)
  valid : Derivation.SemanticSoundness s.c s.model (fun _ => True)
  produce : Derivation.UniformProofFamily s.c.accepts s.goal

end Source

open OrdinalAnalysisAdaptersPRA436.Certificates in
def pra : Source :=
  ⟨calculus, Aperture.PRA.Object.Certificates.Judgment.derivable, Primitive.raw, formulaCodec,
   semantics Nat, _, OrdinalAnalysisAdaptersPRA436.Discharge.selector⟩

open OrdinalAnalysisAdaptersPRA436.Certificates in
instance praEvidence : Source.Evidence pra :=
  ⟨checkerExact, derivationSound, hostCompleteness, closedFormulaMeaning Nat,
   semanticSoundness Nat, OrdinalAnalysisAdaptersPRA436.Discharge.producer⟩

open OrdinalAnalysisAdaptersPA436.Certificates in
def pa : Source :=
  ⟨calculus, presentation.derives, FirstOrder.raw, formulaCodec, semantics,
   PALogic.Spec.PA.Term, fun t => PALogic.Spec.PA.Form.eq t t⟩

open OrdinalAnalysisAdaptersPA436.Certificates in
instance paEvidence : Source.Evidence pa :=
  ⟨checkerExact, derivationSound, hostCompleteness, closedFormulaMeaning, semanticSoundness,
   ⟨fun t => PALogic.Spec.PA.Certificate.eqRefl t, fun _ => ⟨trivial, rfl⟩⟩⟩

open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates in
def small (wkl : Bool) : Source :=
  ⟨calculus wkl, (presentation wkl).derives, Restricted.raw wkl, formulaCodec wkl,
   semantics wkl, DeltaIndex, deltaSentence⟩

open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates in
instance smallEvidence (wkl : Bool) : Source.Evidence (small wkl) :=
  ⟨checkerExact wkl, derivationSound wkl, hostCompleteness wkl, formulaMeaning wkl,
   semanticSoundness wkl, restrictedProducer wkl⟩

open OrdinalAnalysisAdaptersACA0436.Certificates in
def comprehension : Source :=
  ⟨calculus, presentation.derives, Comprehension.raw, formulaCodec, semantics, DeltaIndex, deltaSentence⟩

open OrdinalAnalysisAdaptersACA0436.Certificates in
instance comprehensionEvidence : Source.Evidence comprehension :=
  ⟨checkerExact, derivationSound, hostCompleteness, formulaMeaning, semanticSoundness, acaProducer⟩

open OrdinalAnalysisAdaptersAnalytical436 in
def extension (T : Spec) : Source :=
  ⟨calculus T, (presentation T).derives, Analytical.raw T, formulaCodec T, semantics T,
   DeltaIndex, deltaSentence⟩

open OrdinalAnalysisAdaptersAnalytical436 in
instance extensionEvidence (T : Spec) : Source.Evidence (extension T) :=
  ⟨checkerExact T, derivationSound T, hostCompleteness T, formulaMeaning T,
   semanticSoundness T, extensionProducer T⟩

namespace Source
variable (s : Source)

def key : Adapters.AdapterKey := ⟨s.c.name, "Hilbert syntax and proof data", none⟩

abbrev Site := Scope Source (s.c.Proof → s.c.Judgment → Prop) Unmeasured
def source : s.Site :=
  ⟨.theory s.native, s, s.c.accepts, .unmeasured, .host, none⟩

abbrev Law (C : s.Site → Sort _) := At s.source s.key (Fixed s.source C)
abbrev Exact (x : s.Site) := Derivation.CheckerExact x.presentation.c
abbrev Accept (x : s.Site) := Derivation.CheckerAccepts x.presentation.c
abbrev Recognize (x : s.Site) := Derivation.CheckerRecognizes x.presentation.c
abbrev Checked (x : s.Site) := Derivation.CheckerHostSound x.presentation.c x.presentation.derives
abbrev Sound (x : s.Site) := Derivation.DerivationSound x.presentation.c x.presentation.derives
abbrev Complete (x : s.Site) := Derivation.HostCompleteness x.presentation.c x.presentation.derives
abbrev ToHost (x : s.Site) := Derivation.MaterializationSound x.presentation.c x.presentation.derives
abbrev ToProof (x : s.Site) := Derivation.MaterializationComplete x.presentation.c x.presentation.derives
abbrev Chosen (x : s.Site) := Derivation.HostReification x.presentation.c x.presentation.derives
abbrev ExistsProof (x : s.Site) :=
  ∀ j, x.presentation.derives j → Derivation.LiteralProofExists x.presentation.c j
abbrev Valid (x : s.Site) :=
  Derivation.SemanticSoundness x.presentation.c x.presentation.model (fun _ => True)
abbrev Pointwise (x : s.Site) :=
  ∀ m, Derivation.FixedModelSoundness x.presentation.c x.presentation.model m
abbrev Meaning (x : s.Site) :=
  Derivation.ClosedFormulaMeaning x.presentation.c x.presentation.model (fun _ => True)
abbrev Interpreted (x : s.Site) :=
  Derivation.ImplicitObjectSoundness x.presentation.native
    (fun j => ∀ m, x.presentation.model.judgment m j)

section
variable [e : Evidence s]
instance exactCheck : s.Law s.Exact := install _ _ _ e.check
instance accept : s.Law s.Accept := install _ _ _ e.check.sound
instance recognize : s.Law s.Recognize := install _ _ _ e.check.complete
instance checked : s.Law s.Checked := install _ _ _ (Derivation.checkerSound_of_exact e.check.sound e.sound)
instance sound : s.Law s.Sound := install _ _ _ e.sound
instance complete : s.Law s.Complete := install _ _ _ e.complete
instance toHost : s.Law s.ToHost := install _ _ _ e.sound
instance toProof : s.Law s.ToProof := install _ _ _ e.complete
noncomputable instance choose : s.Law s.Chosen :=
  install _ _ _ (Derivation.HostReification.ofCompleteness e.complete)
instance litExists : s.Law s.ExistsProof :=
  install _ _ _ (Derivation.host_exists_literalProof e.check.complete e.complete)
instance valid : s.Law s.Valid := install _ _ _ e.valid
instance pointwise : s.Law s.Pointwise :=
  install _ _ _ (fun m p j h => e.valid p j h m trivial)
instance meaning : s.Law s.Meaning := install _ _ _ e.agreement
instance interpreted : s.Law s.Interpreted :=
  install _ _ _ (fun j h m => (e.complete j h).elim fun p hp => e.valid p j hp m trivial)
end

/-! ## Grammar and serialized proofs -/

abbrev Syntax := Scope Source (Type × Type × Type) Unmeasured
def grammar : Syntax :=
  ⟨.theory s.native,s,(s.c.Formula,s.c.Judgment,s.c.Proof),.unmeasured,.host,none⟩
abbrev Codec (C : Syntax → Sort _) := At s.grammar s.key (Fixed s.grammar C)
abbrev Proofs (x : Syntax) := Capability.Realization.ProofCodec x.presentation.c
abbrev Formulas (x : Syntax) := Capability.Realization.FormulaCodec x.presentation.c
abbrev Judgments (x : Syntax) := Capability.Realization.JudgmentCodec x.presentation.c
abbrev RoundTrip (x : Syntax) :=
  Capability.Realization.CodecRoundTrip x.presentation.raw.proof.encode x.presentation.raw.proof.decode
abbrev Canonical (x : Syntax) :=
  Capability.Realization.CodecCanonical x.presentation.raw.proof.encode x.presentation.raw.proof.decode
instance proofs : s.Codec Proofs := install _ _ _ s.raw.proof
instance formulasAt : s.Codec Formulas := install _ _ _ s.formulas
instance judgments : s.Codec Judgments := install _ _ _ s.raw.judgment
instance roundTrip : s.Codec RoundTrip := install _ _ _ s.raw.proof.decodeEncode
instance canonical : s.Codec Canonical := install _ _ _ s.raw.proof.canonical

abbrev Input := Scope Source (s.c.Judgment → Type) Unmeasured
def supplied : s.Input :=
  ⟨.component s.native,s,s.raw.Input,.unmeasured,.host,none⟩
abbrev Rebuild (x : s.Input) := Derivation.DerivationReification s.c x.admitted
instance rebuild : At s.supplied s.key (Fixed s.supplied s.Rebuild) :=
  install _ _ _ s.raw.reifier

/-- A data reifier has no obligation to retain a particular proof.
The selected reader has this stronger property. -/
theorem exactReader (j : s.c.Judgment) (d : s.raw.Input j) :
    s.raw.proof.encode ((Scoped.read s.supplied s.key s.Rebuild).reify j d) = d.val :=
  s.raw.encode_reify j d

/-! ## Literal productions and exact bit costs -/

abbrev Family := Scope (s.Index → s.c.Judgment) Type Unmeasured
def schema : s.Family :=
  ⟨.component s.native,s.goal,s.Index,.unmeasured,.host,none⟩
abbrev Rule (C : s.Family → Sort _) := At s.schema s.key (Fixed s.schema C)
abbrev Uniform (x : s.Family) := Derivation.UniformProofFamily s.c.accepts x.presentation
abbrev Proved (x : s.Family) := Derivation.ProofFamily s.c.accepts x.presentation
abbrev Literal (x : s.Family) := ∀ i, Derivation.LiteralProof s.c (x.presentation i)
abbrev Serialized (x : s.Family) := ∀ i,
  Derivation.ObjectProof s.raw.check (s.raw.judgment.encode (x.presentation i))
abbrev Native (x : s.Family) := ∀ i, Derivation.LiteralObjectDerivation s.native (x.presentation i)

section
variable [e : Evidence s]
instance uniform : s.Rule s.Uniform := install _ _ _ e.produce
instance proved : s.Rule s.Proved := install _ _ _ e.produce.existsProof
instance literal : s.Rule s.Literal :=
  install _ _ _ (fun i => ⟨e.produce.produce i,e.check.complete _ _ (e.produce.accepted i)⟩)
instance serialized : s.Rule s.Serialized :=
  install _ _ _ (fun i => s.raw.serialize (j := s.goal i) _ (e.produce.accepted i))
instance nativeProof : s.Rule s.Native :=
  install _ _ _ (fun i => e.sound _ _ (e.produce.accepted i))
end

open CertificateCost
abbrev Cost := Scope (s.c.Judgment → s.c.Proof → Nat) (s.c.Judgment → s.c.Proof → Prop) Unmeasured
def costs : s.Cost :=
  ⟨.component s.native,typedCost s.raw,accepted,.unmeasured,.host,none⟩
abbrev Least (x : s.Cost) :=
  Resource.LeastWitnessCost x.admitted x.presentation (minimum x.admitted x.presentation)
abbrev Spectrum (x : s.Cost) :=
  Resource.FeasibleCostEquivalence x.admitted x.presentation (rawValid s.raw) (fun _ => bits)
instance leastBits : At s.costs s.key (Fixed s.costs s.Least) := install _ _ _ (least _ _)
instance sameSpectrum : At s.costs s.key (Fixed s.costs s.Spectrum) := install _ _ _ (spectrum s.raw)

/-! ## Translation to the original two-input raw proof checker

In the serialized calculus a formula is a code of its closed judgment.
In particular for PRA this code must include the empty context.
-/

def closedCode (p : s.c.Formula) := s.raw.judgment.encode (s.c.closed p)
def decoded : CalculusSemantics s.raw.coded where
  Model := s.model.Model
  judgment m n := ∃ j, s.raw.judgment.decode n = some j ∧ s.model.judgment m j
  formula m n := ∃ j, s.raw.judgment.decode n = some j ∧ s.model.judgment m j

theorem codeIff (m : s.model.Model) (j : s.c.Judgment) :
    s.decoded.judgment m (s.raw.judgment.encode j) ↔ s.model.judgment m j := by
  simp [decoded,s.raw.judgment.decodeEncode]

abbrev MapSite := Scope (s.c.Judgment → Nat) (s.c.Proof → s.c.Judgment → Prop) Unmeasured
def code : s.MapSite :=
  ⟨.component s.native,s.raw.judgment.encode,s.c.accepts,.unmeasured,.host,none⟩
abbrev Mapping (C : s.MapSite → Sort _) := At s.code s.key (Fixed s.code C)
abbrev Closed (x : s.MapSite) := Derivation.ClosedTranslation s.c s.raw.coded s.closedCode x.presentation
abbrev Translate (x : s.MapSite) := Derivation.SyntacticProofTranslation s.c s.raw.coded x.presentation
abbrev Preserves (x : s.MapSite) := Derivation.SyntacticPreservation s.c s.raw.coded x.presentation
abbrev Reflects (x : s.MapSite) := Derivation.SyntacticReflection s.c s.raw.coded x.presentation
abbrev Conserves (x : s.MapSite) := ∀ f, Derivation.FragmentConservation s.c s.raw.coded x.presentation f
abbrev Transform (x : s.MapSite) := ∀ j, Derivation.ProofTransformation s.c.Proof Nat
  (fun p => x.admitted p j) (fun n => s.raw.coded.accepts n (x.presentation j))
abbrev ExistsCode (x : s.MapSite) := Derivation.ProofExistence (s.c.Proof × s.c.Judgment) Nat
  (fun z => x.admitted z.1 z.2) (fun z n => s.raw.coded.accepts n (x.presentation z.2))
abbrev JudgmentForward (x : s.MapSite) :=
  Derivation.JudgmentSemanticPreservation s.model s.decoded id x.presentation
abbrev JudgmentBackward (x : s.MapSite) :=
  Derivation.JudgmentSemanticReflection s.model s.decoded id x.presentation
abbrev FormulaForward (_ : s.MapSite) :=
  Derivation.FormulaSemanticPreservation s.model s.decoded id s.closedCode
abbrev FormulaBackward (_ : s.MapSite) :=
  Derivation.FormulaSemanticReflection s.model s.decoded id s.closedCode

instance closed : s.Mapping s.Closed := install _ _ _ (fun _ => rfl)
instance translate : s.Mapping s.Translate := install _ _ _ s.raw.encodeProof
instance preserves : s.Mapping s.Preserves := install _ _ _ s.raw.encodeProof.preservation
instance reflects : s.Mapping s.Reflects := install _ _ _ s.raw.reflectProof
instance conserves : s.Mapping s.Conserves := install _ _ _ (fun _ j _ => s.raw.reflectProof j)
instance transform : s.Mapping s.Transform := install _ _ _ s.raw.encodeProof.transformation
instance existsCode : s.Mapping s.ExistsCode := install _ _ _ s.raw.encodeProof.proofExists
instance judgmentForward : s.Mapping s.JudgmentForward := install _ _ _ (fun m j => (s.codeIff m j).mpr)
instance judgmentBackward : s.Mapping s.JudgmentBackward := install _ _ _ (fun m j => (s.codeIff m j).mp)
instance formulaForward [e : Evidence s] : s.Mapping s.FormulaForward :=
  install _ _ _ (fun m p h => (s.codeIff m _).mpr ((e.agreement m p trivial).mp h))
instance formulaBackward [e : Evidence s] : s.Mapping s.FormulaBackward :=
  install _ _ _ (fun m p h => (e.agreement m p trivial).mpr ((s.codeIff m _).mp h))

end Source
end ArithmeticWitnesses.Selection

namespace ArithmeticWitnesses.Selection
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability
open OrdinalAnalysis.HilbertJustification

/-! ## Completeness only on the indicated arithmetic fragment -/
abbrev Fragment (s : Source) := Scope Source (s.c.Judgment → Prop) Unmeasured
def fragment (s : Source) (holds : s.c.Judgment → Prop) : Fragment s :=
  ⟨.component s.native,s,holds,.unmeasured,.host,none⟩
abbrev Converse (s : Source) (x : Fragment s) :=
  Derivation.ImplicitObjectCompleteness s.native x.admitted
abbrev RestrictedComplete {s : Source} (x : Fragment s) := At x s.key (Fixed x (Converse s))

def praPart := fragment pra OrdinalAnalysisAdaptersPRA436.Certificates.consequence
def paPart := fragment pa (truePositive id)
def smallPart (wkl : Bool) := fragment (small wkl)
  (fun f => ∃ m n : Nat, m < n ∧ f = L2Logic.L2.Form.lt (.num m) (.num n))
def comprehensionPart := fragment comprehension (truePositive L2Logic.L2.ofPA)
def extensionPart (T : OrdinalAnalysisAdaptersAnalytical436.Spec) :=
  fragment (extension T) (truePositive L2Logic.L2.ofPA)
instance praConverse : RestrictedComplete praPart :=
  install _ _ _ (fun j h => OrdinalAnalysisAdaptersPRA436.Certificates.derivationSound _ _
    (OrdinalAnalysisAdaptersPRA436.Certificates.consequenceComplete j h).choose_spec)
instance paConverse : RestrictedComplete paPart := install _ _ _ FirstOrder.positive
instance smallConverse (wkl : Bool) : RestrictedComplete (smallPart wkl) :=
  install _ _ _ (Restricted.comparisons wkl)
instance comprehensionConverse : RestrictedComplete comprehensionPart :=
  install _ _ _ Comprehension.positive
instance extensionConverse (T : OrdinalAnalysisAdaptersAnalytical436.Spec) :
    RestrictedComplete (extensionPart T) := install _ _ _ (Analytical.positive T)

/-! ## Actual closed checkers as named bases -/

structure ClosedBase where
  base : NamedBase
  valuation : Type
  holds : valuation → base.presentation.Formula → Prop
  term : Type
  premise : term → term → base.presentation.Formula
  conclusion : term → term → base.presentation.Formula

def primitiveBase : ClosedBase :=
  ⟨praBase, _, (OrdinalAnalysisAdaptersPRA436.Certificates.semantics Nat).formula,
   Aperture.PRA.Object.Tm, fun t u => .eq t.succ u.succ, .eq⟩
def firstBase : ClosedBase :=
  ⟨paBase, _, OrdinalAnalysisAdaptersPA436.Certificates.semantics.formula,
   PALogic.Spec.PA.Term, fun t u => .eq (.succ t) (.succ u), .eq⟩
def smallBase (wkl : Bool) : ClosedBase :=
  ⟨restrictedBase wkl, _, (OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.semantics wkl).formula,
   PALogic.Spec.PA.Term, fun t u => .eq (.succ t) (.succ u), .eq⟩
def arithmeticBase : ClosedBase :=
  ⟨acaBase, _, OrdinalAnalysisAdaptersACA0436.Certificates.semantics.formula,
   PALogic.Spec.PA.Term, fun t u => .eq (.succ t) (.succ u), .eq⟩
def strongBase (T : OrdinalAnalysisAdaptersAnalytical436.Spec) : ClosedBase :=
  ⟨analyticalBase T, _, (OrdinalAnalysisAdaptersAnalytical436.semantics T).formula,
   PALogic.Spec.PA.Term, fun t u => .eq (.succ t) (.succ u), .eq⟩

namespace ClosedBase
open Capability.Justification
class Evidence (b : ClosedBase) where
  sound : ∀ m, BaseSoundness b.base (b.holds m)
  injective : ∀ t u, BaseImplication b.base (b.premise t u) (b.conclusion t u)

instance primitive : Evidence primitiveBase := ⟨praSound Nat, praInjectivity⟩
instance first : Evidence firstBase := ⟨paSound, paInjectivity⟩
instance restricted (wkl : Bool) : Evidence (smallBase wkl) :=
  ⟨restrictedSound wkl, restrictedInjectivity wkl⟩
instance arithmetic : Evidence arithmeticBase :=
  ⟨acaSound, fun t u => ⟨L2Logic.ACA0.Certificate.ax (.pa2 t u),
      OrdinalAnalysisAdaptersACA0436.Certificates.checkerRecognizes (L2Logic.ACA0.Certificate.ax (.pa2 t u)) _ ⟨trivial,rfl⟩⟩⟩
instance strong (T : OrdinalAnalysisAdaptersAnalytical436.Spec) : Evidence (strongBase T) :=
  ⟨analyticalSound T, fun t u => ⟨L2Logic.ACA0.Certificate.ax (.pa2 t u),
      OrdinalAnalysisAdaptersAnalytical436.checkerRecognizes T (L2Logic.ACA0.Certificate.ax (.pa2 t u)) _ ⟨trivial,rfl⟩⟩⟩

abbrev Site := Scope ClosedBase Type Unmeasured
variable (b : ClosedBase)
def key : Adapters.AdapterKey := ⟨b.base.name,"Closed Hilbert certificate",some b.base.name⟩
def laws : Site :=
  ⟨.theory (.ofCalculus (.ofNamedBase b.base)),b,b.valuation,.unmeasured,.host,some b.base⟩
def terms : Site :=
  ⟨.component (.ofCalculus (.ofNamedBase b.base)),b,b.term × b.term,.unmeasured,.host,some b.base⟩
abbrev Accepted (x : Site) := ∀ m, ObjectCheckerSound x.presentation.base (x.presentation.holds m)
abbrev Arrow (x : Site) := ∀ m, ImplicationSemantics x.presentation.base (x.presentation.holds m)
abbrev Implication (x : Site) := ∀ t u, BaseImplication x.presentation.base
  (x.presentation.premise t u) (x.presentation.conclusion t u)
abbrev Proof (x : Site) := ∀ t u, BaseProof x.presentation.base
  (x.presentation.base.implies (x.presentation.premise t u) (x.presentation.conclusion t u))
variable [e : Evidence b]
instance accepted : At b.laws b.key (Fixed b.laws Accepted) :=
  install _ _ _ (fun m => (e.sound m).sound)
instance arrow : At b.laws b.key (Fixed b.laws Arrow) :=
  install _ _ _ (fun m => (e.sound m).implication)
instance implication : At b.terms b.key (Fixed b.terms Implication) :=
  install _ _ _ e.injective
instance proof : At b.terms b.key (Fixed b.terms Proof) := install _ _ _ e.injective
end ClosedBase
end ArithmeticWitnesses.Selection

namespace ArithmeticWitnesses.Selection.Controls
open OrdinalAnalysis OrdinalAnalysis.Scoped ArithmeticWitnesses.Selection
open OrdinalAnalysisAdaptersAnalytical436
open OrdinalAnalysis.Subsystems
variable (s : Source) [e : s.Evidence]

/-- Printing a proof from a uniform input then reading it back returns
the same tree. -/
theorem selected_round_trip (i : s.Index) :
    let p := (Scoped.read s.schema s.key s.Uniform).produce i
    ∃ d : s.raw.Input (s.goal i), d.val = s.raw.proof.encode p ∧
      (Scoped.read s.supplied s.key s.Rebuild).reify (s.goal i) d = p := by
  let fam := Scoped.read s.schema s.key s.Uniform
  let p := fam.produce i
  have ha : s.c.accepts p (s.goal i) := fam.accepted i
  let d : s.raw.Input (s.goal i) := ⟨s.raw.proof.encode p,(s.raw.serialize p ha).accepted⟩
  refine ⟨d, rfl, ?_⟩
  have eq := s.exactReader (s.goal i) d
  apply Option.some.inj
  rw [← s.raw.proof.decodeEncode,eq]
  exact s.raw.proof.decodeEncode _

theorem inhabited : Nonempty pra.Index ∧ Nonempty pa.Index ∧ Nonempty (small false).Index ∧
    Nonempty (small true).Index ∧ Nonempty comprehension.Index ∧
    Nonempty (extension atr).Index ∧ Nonempty (extension pi11).Index := by
  have d : Nonempty DeltaIndex :=
    ⟨⟨⟨0,1,.mem (.var 0) 0,.mem (.var 0) 0⟩, by
      apply (L2Logic.RCA0.DeltaData.validbExact _).mp
      decide⟩⟩
  exact ⟨⟨⟨[.bot],⟨0,by decide⟩⟩⟩,⟨.zero⟩,d,d,d,d,d⟩

omit e in
theorem parser_common (j : s.c.Judgment) (d : s.raw.Input j) :
    s.raw.proof.decode d.val = some ((Scoped.read s.supplied s.key s.Rebuild).reify j d) := by
  have eq := s.exactReader j d
  exact (congrArg s.raw.proof.decode eq.symm).trans (s.raw.proof.decodeEncode _)

end ArithmeticWitnesses.Selection.Controls
