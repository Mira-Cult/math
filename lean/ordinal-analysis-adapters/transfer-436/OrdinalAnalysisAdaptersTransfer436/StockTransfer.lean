import OrdinalAnalysisAdapters436.ArithmeticSource
import ArithmeticSemantics
import PrimitiveDescent.Internal.PRDescentReviewRead

/-!
# Stock derivations at finite sort bounds

Search terms · Stock admission | term-name diagrams | Henkin completeness |
implication introduction | closed proof transport | comprehension family

The source used by the clock, Laver and collapse presentations is shared.
See GradedClocks.Source.inputOfClosed, NativeLongAsk.FinitePlan.Numeric.hRootStock
and FiniteOrderCollapsing/FlatOriginalProofAdapter.lean. This module makes no
claim about the output of any of the three reductions. Only the source is
common. The model class below is exactly Diagram.Henkin, including its term
names, quantifier laws and arithmetic schemata. Scoping is checked before
interpreting a formula, even when the model class happens to be empty.
-/

set_option autoImplicit false
namespace OrdinalAnalysisAdapters.Stock
open OrdinalAnalysis Z3Source Z3Source.Diagram
open OrdinalAnalysisAdapters436.ArithmeticSource

abbrev Sentence (k : Nat) := {a : Fm // a.wf (Ctx.empty k) = true}

/-- Restrict the published checker to the fragment on which iffHenkin applies.
The proof grammar and proof acceptance are unchanged. -/
def stock (k : Nat) : Calculus where
  name := "Stock closed sentences"
  Formula := Sentence k
  Judgment := Sentence k
  Proof := Pf
  closed := id
  checks p a := (finitePresentation k).checks p a.val
  accepts p a := (finitePresentation k).proves p a.val

variable (k : Nat)

theorem checkerExact : Capability.Derivation.CheckerExact (stock k) :=
  ⟨fun p a => ((finitePresentation k).checkExact p a.val).mp,
   fun p a => ((finitePresentation k).checkExact p a.val).mpr⟩

theorem checkerAccepts : Capability.Derivation.CheckerAccepts (stock k) :=
  (checkerExact k).sound

theorem checkerRecognizes : Capability.Derivation.CheckerRecognizes (stock k) :=
  (checkerExact k).complete

def semantics : CalculusSemantics (stock k) where
  Model := Henkin k
  formula M a := M.truth a.val
  judgment M a := M.truth a.val

def valid (a : Sentence k) : Prop := ∀ M : Henkin k, M.truth a.val

theorem derivationSound : Capability.Derivation.DerivationSound (stock k) (valid k) :=
  fun p a h => (iffHenkin a.property).mp ⟨p,h⟩

theorem checkerHostSound : Capability.Derivation.CheckerHostSound (stock k) (valid k) :=
  Capability.Derivation.checkerSound_of_exact (checkerAccepts k) (derivationSound k)

theorem hostCompleteness : Capability.Derivation.HostCompleteness (stock k) (valid k) :=
  fun a => (iffHenkin a.property).mpr

theorem semanticSoundness :
    Capability.Derivation.SemanticSoundness (stock k) (semantics k) (fun _ => True) :=
  fun p a h M _ => derivationSound k p a h M

theorem semanticCompleteness :
    Capability.Derivation.SemanticCompleteness (stock k) (semantics k) (fun _ => True) :=
  fun a h => hostCompleteness k a (fun M => h M trivial)

theorem fixedModelSoundness (M : Henkin k) :
    Capability.Derivation.FixedModelSoundness (stock k) (semantics k) M :=
  fun p a h => derivationSound k p a h M

theorem implicitSound :
    Capability.Derivation.ImplicitObjectSoundness (.ofCalculus (stock k)) (valid k) :=
  fun a ⟨p,h⟩ => derivationSound k p a h

theorem implicitComplete :
    Capability.Derivation.ImplicitObjectCompleteness (.ofCalculus (stock k)) (valid k) :=
  hostCompleteness k

/-- This direction uses classical choice over proof existence. -/
noncomputable def hostReification :
    Capability.Derivation.HostReification (stock k) (valid k) :=
  Capability.Derivation.HostReification.ofCompleteness (hostCompleteness k)

theorem literalProofExists (a : Sentence k) (h : valid k a) :
    Capability.Derivation.LiteralProofExists (stock k) a :=
  Capability.Derivation.host_exists_literalProof (checkerRecognizes k) (hostCompleteness k) a h

/-- A second interface exposes a *single assumption* as part of the judgment.
The sequent remains literal Stock syntax. The closed case assumes ⊤. -/
def under : Calculus where
  name := "Stock single assumption"
  Formula := Sentence k
  Judgment := Sentence k × Sentence k
  Proof := Pf
  closed a := (⟨.truth, rfl⟩, a)
  checks p j := decide (infer (Ctx.empty k) p = some ⟨[j.1.val],[j.2.val]⟩)
  accepts p j := infer (Ctx.empty k) p = some ⟨[j.1.val],[j.2.val]⟩

theorem underExact : Capability.Derivation.CheckerExact (under k) := by
  constructor <;> intro p j <;> simp [under]

def conditional : CalculusSemantics (under k) where
  Model := Henkin k
  formula M a := M.truth a.val
  judgment M j := M.truth j.1.val → M.truth j.2.val

theorem closedMeaning :
    Capability.Derivation.ClosedFormulaMeaning (under k) (conditional k) (fun _ => True) := by
  intro M a _
  have L := M.laws (c := Ctx.empty k) (by simp [Ctx.empty])
  exact ⟨fun h _ => h, fun h => h ((L.neg (x := .bot) rfl).mpr L.zero)⟩

def discharge (j : Sentence k × Sentence k) : Sentence k :=
  ⟨.imp j.1.val j.2.val, by simp [Fm.wf,j.1.property,j.2.property]⟩

def introduce (a : Sentence k) : Sentence k := discharge k ((under k).closed a)

theorem closedTranslation :
    Capability.Derivation.ClosedTranslation (under k) (stock k) (introduce k) (discharge k) :=
  fun _ => rfl

theorem dischargeMeaning (M : Henkin k) (j : Sentence k × Sentence k) :
    M.truth (discharge k j).val ↔ (M.truth j.1.val → M.truth j.2.val) :=
  (M.laws (c := Ctx.empty k) (by simp [Ctx.empty])).arr j.1.property j.2.property

theorem judgmentForward :
    Capability.Derivation.JudgmentSemanticPreservation (conditional k) (semantics k)
      id (discharge k) := fun M j => (dischargeMeaning k M j).mpr

theorem judgmentBackward :
    Capability.Derivation.JudgmentSemanticReflection (conditional k) (semantics k)
      id (discharge k) := fun M j => (dischargeMeaning k M j).mp

theorem formulaForward :
    Capability.Derivation.FormulaSemanticPreservation (conditional k) (semantics k)
      id (introduce k) :=
  fun M a h => judgmentForward k M _ ((closedMeaning k M a trivial).mp h)

theorem formulaBackward :
    Capability.Derivation.FormulaSemanticReflection (conditional k) (semantics k)
      id (introduce k) :=
  fun M a h => (closedMeaning k M a trivial).mpr (judgmentBackward k M _ h)

def translate :
    Capability.Derivation.SyntacticProofTranslation (under k) (stock k) (discharge k) where
  transform p _ := .impR p
  sound p j h := by
    change infer (Ctx.empty k) p = some ⟨[j.1.val],[j.2.val]⟩ at h
    change infer (Ctx.empty k) (.impR p) = some ⟨[],[.imp j.1.val j.2.val]⟩
    simp only [infer,h]

theorem preserve :
    Capability.Derivation.SyntacticPreservation (under k) (stock k) (discharge k) :=
  (translate k).preservation

/-- Eliminate an implication theorem in a one-assumption sequent. The cut
is on the actual implication. Both premises have the very same side. -/
def applyProof (x y : Fm) (p : Pf) : Pf :=
  .cut (.imp x y) (.wkL x (.unfocusR 1 (.wkR y p)))
    (.impL (.unfocusR 1 (.wkR y (.id x))) (.unfocusL 1 (.wkL x (.id y))))

def eliminate (j : Sentence k × Sentence k) :
    Capability.Derivation.ProofTransformation Pf Pf
      (fun p => (stock k).accepts p (discharge k j)) (fun q => (under k).accepts q j) where
  transform := applyProof j.1.val j.2.val
  sound p h := by
    change infer (Ctx.empty k) p = some ⟨[],[.imp j.1.val j.2.val]⟩ at h
    change infer (Ctx.empty k) (applyProof _ _ p) = some ⟨[j.1.val],[j.2.val]⟩
    simp [applyProof,infer,insertAt?,Fm.wf,h,j.1.property,j.2.property]

theorem reflect :
    Capability.Derivation.SyntacticReflection (under k) (stock k) (discharge k) :=
  fun j ⟨p,h⟩ => ⟨_,(eliminate k j).sound p h⟩

theorem conserve (fragment : (under k).Judgment → Prop) :
    Capability.Derivation.FragmentConservation (under k) (stock k) (discharge k) fragment :=
  (reflect k).conservation fragment

/-- Reify by cutting the supplied closed implication derivation, without
invoking completeness or choice. -/
def reify :
    Capability.Derivation.DerivationReification (under k)
      (fun j => ArithmeticCalculus.ClosedDerivation k (discharge k j).val) where
  reify j d := (eliminate k j).transform d.proof
  accepted j d := (eliminate k j).sound d.proof d.checked

/-- Compare the exposed sequent with the independent closed proof judgment.
The two directions require different Stock proof trees. -/
def implicationProvable (j : Sentence k × Sentence k) :=
  (stock k).Derivable (discharge k j)

theorem materializeSound :
    Capability.Derivation.MaterializationSound (under k) (implicationProvable k) :=
  fun p j h => preserve k j ⟨p,h⟩

theorem materializeComplete :
    Capability.Derivation.MaterializationComplete (under k) (implicationProvable k) :=
  reflect k

theorem proofExistence :
    Capability.Derivation.ProofExistence (Sentence k × Sentence k) Pf
      (implicationProvable k) (fun j p => (under k).accepts p j) :=
  ⟨materializeComplete k⟩

/-- All syntactically admissible closed comprehension instances, including
impredicative bodies. The input contains no proof of the requested sentence. -/
abbrev InstanceAt :=
  {i : SortTy × Fm // (Ctx.empty k).allows (.set i.1) = true ∧
    i.2.wf ((Ctx.empty k).push i.1) = true}

def comprehension (i : InstanceAt k) : Sentence k :=
  ⟨compFormula i.val.1 i.val.2, by
    simp only [compFormula,Fm.wf,Bool.and_eq_true]
    exact ⟨i.property.1,specFits i.property.1 i.property.2⟩⟩

def produce :
    Capability.Derivation.UniformProofFamily (stock k).accepts (comprehension k) where
  produce i := .comp i.val.1 i.val.2
  accepted i := by
    change infer (Ctx.empty k) (.comp i.val.1 i.val.2) =
      some ⟨[],[compFormula i.val.1 i.val.2]⟩
    simp [infer,i.property.1,i.property.2]

theorem family : Capability.Derivation.ProofFamily (stock k).accepts (comprehension k) :=
  (produce k).existsProof

def literal (i : InstanceAt k) :
    Capability.Derivation.LiteralProof (stock k) (comprehension k i) :=
  ⟨_, checkerRecognizes k _ _ ((produce k).accepted i)⟩

def object (i : InstanceAt k) :
    Capability.Derivation.ObjectProof (finitePresentation k).checks (comprehension k i).val :=
  ⟨(literal k i).proof, (literal k i).accepted⟩

theorem objectDerivation (i : InstanceAt k) :
    Capability.Derivation.LiteralObjectDerivation (.ofCalculus (stock k)) (comprehension k i) :=
  (family k).existsProof i

/-- At three sorts the body can quantify over classes. At two sorts
the same emitted proof fails the source check. -/
def classInstance : InstanceAt 3 :=
  ⟨(.real, .all .cls (.memR 0 0)), by decide⟩

example : (stock 3).checks ((produce 3).produce classInstance)
    (comprehension 3 classInstance) = true := by decide

example : infer (Ctx.empty 2) ((produce 3).produce classInstance) = none := by decide

open Adapters

def profile : Profile ⟨"Z_k", "Stock closed sentences", none⟩ Calculus := ⟨stock k⟩

instance providesChecker : Provides (profile k) Capability.Derivation.CheckerExact :=
  provide _ _ (checkerExact k)

example : Capability.Derivation.CheckerExact (stock k) :=
  evidence (profile k) Capability.Derivation.CheckerExact

open Aperture.Graded.PrimitiveDescent.Walk (proof form)
open DescentReview

/-- The exact published Stock parser. In particular, this decoder rejects
noncanonical proof encodings. -/
def proofCodec : Capability.Realization.ProofCodec (stock k) where
  encode := proof
  decode := Read.parse
  decodeEncode p := (Read.parse_ok p _).mpr rfl
  canonical n p := (Read.parse_ok p n).mp

/-- The total auxiliary reader alone would silently accept malformed
formulas. Require both canonical re-encoding and the scope check. -/
def decodeSentence (n : Nat) : Option (Sentence k) :=
  if h : (Read.readForm n).wf (Ctx.empty k) = true then
    if form (Read.readForm n) = n then some ⟨Read.readForm n,h⟩ else none
  else none

def formulaCodec : Capability.Realization.FormulaCodec (stock k) where
  encode a := form a.val
  decode := decodeSentence k
  decodeEncode a := by
    change decodeSentence k (form a.val) = some a
    simp [decodeSentence, Read.readForm_ok, a.property]
    rfl
  canonical n a h := by
    change decodeSentence k n = some a at h
    unfold decodeSentence at h
    split at h
    · split at h
      · cases h
        assumption
      · contradiction
    · contradiction

def judgmentCodec : Capability.Realization.JudgmentCodec (stock k) := formulaCodec k

theorem roundTrip :
    Capability.Realization.CodecRoundTrip (proofCodec k).encode (proofCodec k).decode :=
  (proofCodec k).decodeEncode

theorem canonical :
    Capability.Realization.CodecCanonical (proofCodec k).encode (proofCodec k).decode :=
  (proofCodec k).canonical

end OrdinalAnalysisAdapters.Stock
