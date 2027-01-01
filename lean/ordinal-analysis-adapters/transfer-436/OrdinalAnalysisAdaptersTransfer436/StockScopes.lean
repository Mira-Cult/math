import OrdinalAnalysis.ScopedNumerical
import OrdinalAnalysisAdaptersTransfer436.StockParser
import OrdinalAnalysisAdaptersTransfer436.StockWellOrders

/-!
# Source operations shared by the three finite-order analyses

Search terms · Stock closed checker | finite-order arithmetic | term-name
Henkin models | comprehension instance | primitive recursive proof generation |
one-assumption deduction theorem

The sort ceiling is g+2. No order, run, compiler or output of a reduction
is attached to these witnesses. The numerical family uses only a body and a
sort. It does not read a derivation or an assertion of provability.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.Stock
open OrdinalAnalysis Z3Source DescentReview
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysis.Scoped OrdinalAnalysis.Scoped.Numerical

namespace Comprehension
open Aperture.Batch
open Aperture.Graded.PrimitiveDescent.Walk (proof form node arg argE)
open Aperture.Graded.PrimitiveDescent.Index (serialFast)
open Aperture.Code (E unary left right pair inc constant)
variable (k : Nat)

/-- The pair is in body-first order. The second field gives the level
of the variable bound by comprehension, starting at 0 for numbers. -/
def encodeRequest (i : InstanceAt k) := encode (form i.val.2) i.val.1.level

def readRequest (n : Nat) : Option (InstanceAt k) :=
  let b := Read.readForm (decode n).1
  let s := SortTy.ofLevel (decode n).2
  if form b = (decode n).1 then
    if h : (Ctx.empty k).allows (.set s) && b.wf ((Ctx.empty k).push s) then
      some ⟨(s,b), Bool.and_eq_true _ _ |>.mp h⟩
    else none
  else none

def requestCode : CodeEncoding (InstanceAt k) where
  encode := encodeRequest k
  decode := readRequest k
  decodeEncode i := by
    simp [readRequest, encodeRequest, decoded, Read.readForm_ok, Read.sort_ok,
      i.property.1, i.property.2]
  canonical n i h := by
    unfold readRequest at h
    dsimp only at h
    split at h
    · rename_i e
      split at h
      · cases h
        simp only [encodeRequest,e,SortTy.level_ofLevel,encoded]
      · contradiction
    · contradiction

/-- Compare to the canonical body, check sort availability and the
body in its extended context, then emit the actual Stock comp node. -/
def program : E :=
  let b := left arg
  let s := right arg
  let c := Q.emptyCtx (constant k)
  Q.same (Q.normalized b) b
    (Q.g (Q.andB (Q.allowed c (inc s)) (Q.wf (Q.push c s) b))
      (inc (pair (constant 24) (pair (pair s b) (pair Q.fail Q.fail)))))

theorem program_exact (n : Nat) :
    unary (program k) n = (proofCodec k).withFailure.encode
      (((requestCode k).decode n).map (produce k).produce) := by
  have c : unary (Q.emptyCtx (constant k)) n = Q.context (Ctx.empty k) := by
    rw [Q.emptyCtx_ok,Aperture.Code.constEq]
  have s : unary (right arg) n = (SortTy.ofLevel (decode n).2).level := by
    rw [Aperture.Code.rightEq,argE,SortTy.level_ofLevel]
  simp only [program,Q.same_ok,Q.normalized_ok,requestCode,readRequest]
  have b : unary (left arg) n = (decode n).1 := by rw [Aperture.Code.leftEq,argE]
  rw [b]
  split
  · rename_i e
    have f := b.trans e.symm
    rw [Q.if_ok (Q.andB_ok (Q.allowed_ok c (Q.target_ok s)) (Q.wf_ok (Q.push_ok c s) f))]
    split
    · simp only [stock, produce, proofCodec, CodeEncoding.withFailure, Option.map_some,
        proof,node, clock_code, SortTy.level_ofLevel,e]
    · rfl
  · rfl

def generator : Capability.Realization.NumericProofFamily (produce k) abi (requestCode k)
    (proofCodec k).withFailure where
  index := serialFast (program k)
  checked := check_fastSerial _
  exact n := (denote_fastSerial _ n).trans (program_exact k n)

/-- Nonzero outputs are canonical proofs accepted at the requested
instance. This uses the independent checker on proof and sentence codes. -/
theorem checkedOutput (n : Nat) :
    let out := abi.denote (generator k).index n
    ((requestCode k).decode n = none ∧ out = 0) ∨
    ∃ i, (requestCode k).decode n = some i ∧ 0 < out ∧
      Calculus.RawAccepted (stock k) (proofCodec k) (judgmentCodec k)
        (out-1) ((judgmentCodec k).encode (comprehension k i)) := by
  dsimp only
  rw [(generator k).exact]
  cases e : (requestCode k).decode n with
  | none => exact .inl ⟨rfl,rfl⟩
  | some i =>
    exact .inr ⟨i,rfl,Nat.succ_pos _, (produce k).produce i, comprehension k i,
      (proofCodec k).decodeEncode _, (judgmentCodec k).decodeEncode _, (produce k).accepted i⟩

theorem outputs (n : Nat) (i : InstanceAt k) (h : (requestCode k).decode n = some i) :
    0 < abi.denote (generator k).index n := by
  rw [(generator k).exact,h]
  exact Nat.succ_pos _

theorem rejects (n : Nat) (h : (requestCode k).decode n = none) :
    abi.denote (generator k).index n = 0 := by
  rw [(generator k).exact,h]
  rfl

/-- The same input can be a request at grade three and be rejected at
grade two. The judgment restriction is substantive. -/
theorem ceilingSensitive :
    let n := encodeRequest 3 classInstance
    0 < abi.denote (generator 3).index n ∧ abi.denote (generator 2).index n = 0 := by
  dsimp only
  have ok : (requestCode 3).decode (encodeRequest 3 classInstance) = some classInstance :=
    (requestCode 3).decodeEncode _
  have bad : (requestCode 2).decode (encodeRequest 3 classInstance) = none := by
    simp [requestCode, readRequest, encodeRequest, decoded, Read.readForm_ok, Read.sort_ok]
    decide
  exact ⟨outputs 3 _ _ ok, rejects 2 _ bad⟩

end Comprehension

namespace Selection
open Capability
variable (g : Nat)
abbrev k := g + 2

def key : Adapters.AdapterKey :=
  ⟨"Z_" ++ toString (k g), "Stock source",none⟩

/-- All closed derivation checks and all term-name Henkin diagrams.
The domain of validity comes from the diagrams rather than the checker. -/
abbrev Closed := Scope (CalculusSemantics (stock (k g)))
  (Pf → Sentence (k g) → Prop) Unmeasured
def closed : Closed g :=
  ⟨.theory (.ofCalculus (stock (k g))), semantics (k g), (stock (k g)).accepts,
    .unmeasured, .host, none⟩
abbrev Law (C : Closed g → Sort _) := At (closed g) (key g) (Fixed (closed g) C)
abbrev Exact (_ : Closed g) := Derivation.CheckerExact (stock (k g))
abbrev Accepts (_ : Closed g) := Derivation.CheckerAccepts (stock (k g))
abbrev Recognizes (_ : Closed g) := Derivation.CheckerRecognizes (stock (k g))
abbrev Valid (s : Closed g) (j : Sentence (k g)) := ∀ M, s.presentation.judgment M j
abbrev Checked (s : Closed g) := Derivation.CheckerHostSound (stock (k g)) (Valid g s)
abbrev Derives (s : Closed g) := Derivation.DerivationSound (stock (k g)) (Valid g s)
abbrev Completes (s : Closed g) := Derivation.HostCompleteness (stock (k g)) (Valid g s)
abbrev Choose (s : Closed g) := Derivation.HostReification (stock (k g)) (Valid g s)
abbrev ExistsProof (s : Closed g) := ∀ j, Valid g s j → Derivation.LiteralProofExists (stock (k g)) j
abbrev Sound (s : Closed g) := Derivation.SemanticSoundness (stock (k g)) s.presentation (fun _ => True)
abbrev Complete (s : Closed g) := Derivation.SemanticCompleteness (stock (k g)) s.presentation (fun _ => True)
abbrev Pointwise (s : Closed g) := ∀ M, Derivation.FixedModelSoundness (stock (k g)) s.presentation M
abbrev ISound (s : Closed g) :=
  Derivation.ImplicitObjectSoundness (.ofCalculus (stock (k g))) (Valid g s)
abbrev IComplete (s : Closed g) :=
  Derivation.ImplicitObjectCompleteness (.ofCalculus (stock (k g))) (Valid g s)

instance exactCheck : Law g (Exact g) := install _ _ _ (checkerExact _)
instance accepts : Law g (Accepts g) := install _ _ _ (checkerAccepts _)
instance recognizes : Law g (Recognizes g) := install _ _ _ (checkerRecognizes _)
instance checked : Law g (Checked g) := install _ _ _ (checkerHostSound _)
instance derives : Law g (Derives g) := install _ _ _ (derivationSound _)
instance completes : Law g (Completes g) := install _ _ _ (hostCompleteness _)
noncomputable instance choose : Law g (Choose g) := install _ _ _ (hostReification _)
instance existsProof : Law g (ExistsProof g) := install _ _ _ (literalProofExists _)
instance sound : Law g (Sound g) := install _ _ _ (semanticSoundness _)
instance complete : Law g (Complete g) := install _ _ _ (semanticCompleteness _)
instance pointwise : Law g (Pointwise g) := install _ _ _ (fixedModelSoundness _)
instance derived : Law g (ISound g) := install _ _ _ (implicitSound _)
instance reflected : Law g (IComplete g) := install _ _ _ (implicitComplete _)

/-- Host codecs cover all raw proof trees, including invalid inferences. -/
abbrev Grammar := Scope Calculus (Type × Type) Unmeasured
def grammar : Grammar :=
  ⟨.theory (.ofCalculus (stock (k g))),stock (k g),(Pf,Sentence (k g)),.unmeasured,.host,none⟩
abbrev Codec (C : Grammar → Sort _) := At (grammar g) (key g) (Fixed (grammar g) C)
abbrev Proofs (s : Grammar) := Realization.ProofCodec s.presentation
abbrev Formulas (s : Grammar) := Realization.FormulaCodec s.presentation
abbrev Judgments (s : Grammar) := Realization.JudgmentCodec s.presentation
abbrev RoundTrip (_ : Grammar) :=
  Realization.CodecRoundTrip (proofCodec (k g)).encode (proofCodec (k g)).decode
abbrev Canonical (_ : Grammar) :=
  Realization.CodecCanonical (proofCodec (k g)).encode (proofCodec (k g)).decode

instance proofs : Codec g Proofs := install _ _ _ (proofCodec _)
instance formulas : Codec g Formulas := install _ _ _ (formulaCodec _)
instance judgments : Codec g Judgments := install _ _ _ (judgmentCodec _)
instance round : Codec g (RoundTrip g) := install _ _ _ (roundTrip _)
instance canon : Codec g (Canonical g) := install _ _ _ (canonical _)

/-- Both PR operations act on all natural numbers, in particular all
malformed inputs. The second operation uses a variable sentence code. -/
abbrev Raw := Scope (CodeEncoding Pf × CodeEncoding (Sentence (k g))) Type Unmeasured
def raw : Raw g :=
  ⟨.theory (.ofCalculus (stock (k g))), (proofCodec (k g),judgmentCodec (k g)),
    Nat,.unmeasured,.numeric abi,none⟩
abbrev Parse (s : Raw g) :=
  Realization.ProofDecoderRealization (stock (k g)) s.presentation.1 abi s.presentation.1.withFailure
abbrev Test (s : Raw g) :=
  Realization.RawProofCheck (stock (k g)) s.presentation.1 s.presentation.2 abi pairDecode
instance parse : At (raw g) (key g) (Fixed (raw g) (Parse g)) := install _ _ _ (decoder _)
instance test : At (raw g) (key g) (Fixed (raw g) (Test g)) := install _ _ _ (rawChecker _)

/-- Closed comprehension instances. The family includes impredicative
bodies and does not restrict the proofs to a given reduction. -/
abbrev Schema := Scope (InstanceAt (k g) → Sentence (k g)) Type Unmeasured
def schema : Schema g :=
  ⟨.component (.ofCalculus (stock (k g))), comprehension (k g),InstanceAt (k g),
    .unmeasured,.host,none⟩
abbrev Rule (C : Schema g → Sort _) := At (schema g) (key g) (Fixed (schema g) C)
abbrev Uniform (s : Schema g) := Derivation.UniformProofFamily (stock (k g)).accepts s.presentation
abbrev Proved (s : Schema g) := Derivation.ProofFamily (stock (k g)).accepts s.presentation
abbrev Literal (s : Schema g) := ∀ i, Derivation.LiteralProof (stock (k g)) (s.presentation i)
abbrev Object (s : Schema g) := ∀ i, Derivation.ObjectProof
  (OrdinalAnalysisAdapters436.ArithmeticSource.finitePresentation (k g)).checks (s.presentation i).val
abbrev Derivable (s : Schema g) :=
  ∀ i, Derivation.LiteralObjectDerivation (.ofCalculus (stock (k g))) (s.presentation i)

instance uniform : Rule g (Uniform g) := install _ _ _ (produce _)
instance proved : Rule g (Proved g) := install _ _ _ (family _)
instance literalAt : Rule g (Literal g) := install _ _ _ (literal _)
instance objectAt : Rule g (Object g) := install _ _ _ (object _)
instance derivable : Rule g (Derivable g) := install _ _ _ (objectDerivation _)

def requests := familyPort (stock (k g)) (proofCodec (k g)) abi (Comprehension.requestCode (k g))
def derivations := familyPort (stock (k g)) (proofCodec (k g)) abi
  (input (stock (k g)) (comprehension (k g)) (Comprehension.requestCode (k g)))
abbrev Generate := Family (stock (k g)) (produce (k g))
abbrev Reify := Reification (stock (k g)) (reifier (stock (k g)) (produce (k g)))

instance generate : At (requests g) (key g) (Fixed (requests g) (Generate g)) :=
  install _ _ _ (Comprehension.generator (k g))
instance reifyAt : At (derivations g) (key g) (Fixed (derivations g) (Reify g)) :=
  install _ _ _ (reifyFamily (stock (k g)) (produce (k g)) (Comprehension.generator (k g)))

/-- Derivations of A ⊢ B versus closed derivations of A → B.
This changes the actual sequent. Both proof transformations are explicit. -/
abbrev Step := Scope ((under (k g)).Judgment → Sentence (k g))
  (Pf → (under (k g)).Judgment → Prop) Unmeasured
def deduction : Step g :=
  ⟨.component (.ofCalculus (stock (k g))), discharge (k g), (under (k g)).accepts,
    .unmeasured,.host,none⟩
abbrev Deduct (C : Step g → Sort _) := At (deduction g) (key g) (Fixed (deduction g) C)
abbrev ClosedMeaning (_ : Step g) :=
  Derivation.ClosedFormulaMeaning (under (k g)) (conditional (k g)) (fun _ => True)
abbrev Translates (s : Step g) :=
  Derivation.ClosedTranslation (under (k g)) (stock (k g)) (introduce (k g)) s.presentation
abbrev Translate (s : Step g) :=
  Derivation.SyntacticProofTranslation (under (k g)) (stock (k g)) s.presentation
abbrev Preserves (s : Step g) :=
  Derivation.SyntacticPreservation (under (k g)) (stock (k g)) s.presentation
abbrev Reflects (s : Step g) :=
  Derivation.SyntacticReflection (under (k g)) (stock (k g)) s.presentation
abbrev Conserves (s : Step g) := ∀ fragment,
  Derivation.FragmentConservation (under (k g)) (stock (k g)) s.presentation fragment
abbrev Cut (s : Step g) := ∀ j, Derivation.ProofTransformation Pf Pf
  (fun p => (stock (k g)).accepts p (s.presentation j)) (fun q => s.admitted q j)
abbrev Rebuild (s : Step g) := Derivation.DerivationReification (under (k g))
  (fun j => ArithmeticCalculus.ClosedDerivation (k g) (s.presentation j).val)
abbrev FromProof (s : Step g) := Derivation.MaterializationSound (under (k g))
  (fun j => (stock (k g)).Derivable (s.presentation j))
abbrev ToProof (s : Step g) := Derivation.MaterializationComplete (under (k g))
  (fun j => (stock (k g)).Derivable (s.presentation j))
abbrev Materialize (s : Step g) := Derivation.ProofExistence (under (k g)).Judgment Pf
  (fun j => (stock (k g)).Derivable (s.presentation j)) (fun j p => s.admitted p j)
abbrev FormulaForward (_ : Step g) := Derivation.FormulaSemanticPreservation
  (conditional (k g)) (semantics (k g)) id (introduce (k g))
abbrev FormulaBackward (_ : Step g) := Derivation.FormulaSemanticReflection
  (conditional (k g)) (semantics (k g)) id (introduce (k g))
abbrev JudgmentForward (s : Step g) := Derivation.JudgmentSemanticPreservation
  (conditional (k g)) (semantics (k g)) id s.presentation
abbrev JudgmentBackward (s : Step g) := Derivation.JudgmentSemanticReflection
  (conditional (k g)) (semantics (k g)) id s.presentation

instance meaning : Deduct g (ClosedMeaning g) := install _ _ _ (closedMeaning _)
instance translates : Deduct g (Translates g) := install _ _ _ (closedTranslation _)
instance transformation : Deduct g (Translate g) := install _ _ _ (translate _)
instance preserves : Deduct g (Preserves g) := install _ _ _ (preserve _)
instance reflects : Deduct g (Reflects g) := install _ _ _ (reflect _)
instance conserves : Deduct g (Conserves g) := install _ _ _ (conserve _)
instance cut : Deduct g (Cut g) := install _ _ _ (eliminate _)
instance rebuild : Deduct g (Rebuild g) := install _ _ _ (reify _)
instance fromProof : Deduct g (FromProof g) := install _ _ _ (materializeSound _)
instance toProof : Deduct g (ToProof g) := install _ _ _ (materializeComplete _)
instance materialize : Deduct g (Materialize g) := install _ _ _ (proofExistence _)
instance formulaOn : Deduct g (FormulaForward g) := install _ _ _ (formulaForward _)
instance formulaBack : Deduct g (FormulaBackward g) := install _ _ _ (formulaBackward _)
instance judgmentOn : Deduct g (JudgmentForward g) := install _ _ _ (judgmentForward _)
instance judgmentBack : Deduct g (JudgmentBackward g) := install _ _ _ (judgmentBackward _)

def coded :=
  familyPort (stock (k g)) (proofCodec (k g)) abi (dischargeInput (k g))
abbrev Discharge (s : Port (stock (k g)) ((under (k g)).Proof × (under (k g)).Judgment)) :=
  Realization.NumericProofTranslation (translate (k g)) abi s.admitted s.presentation.withFailure
instance discharges : At (coded g) (key g) (Fixed (coded g) (Discharge g)) :=
  install _ _ _ (numericalDischarge _)

end Selection
end OrdinalAnalysisAdapters.Stock

namespace OrdinalAnalysisAdapters.Stock.Comprehension
open OrdinalAnalysis
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
variable (k : Nat)

/-- Against the independently serialized Stock checker, the nonzero
output of the generator checks for exactly one numerical judgment. -/
theorem checkedExactly (n j : Nat) :
    let out := abi.denote (generator k).index n
    (0 < out ∧ abi.denote (rawChecker k).index (abi.pairInput (out-1) j) = 1) ↔
    ∃ i, (requestCode k).decode n = some i ∧
      (judgmentCodec k).encode (comprehension k i) = j := by
  dsimp only
  rw [(rawChecker k).exact]
  cases h : (requestCode k).decode n with
  | none =>
    rw [rejects k n h]
    simp
  | some i =>
    have accepted := (produce k).accepted i
    constructor
    · rintro ⟨_,p,a,e,q,b,eq,eb,hb⟩
      rw [pairDecode.roundTrip] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rw [(generator k).exact,h] at eq
      change (proofCodec k).decode ((proofCodec k).encode ((produce k).produce i)) = some q at eq
      rw [(proofCodec k).decodeEncode] at eq
      cases eq
      change Z3Source.infer _ _ = some _ at hb accepted
      have same : comprehension k i = b := by
        apply Subtype.ext
        exact (List.cons.inj (congrArg Z3Source.Seq.suc
          (Option.some.inj (accepted.symm.trans hb)))).1
      exact ⟨i,rfl,same.symm ▸ (judgmentCodec k).canonical _ _ eb⟩
    · rintro ⟨l,h',rfl⟩
      cases h'
      refine ⟨outputs k _ _ h,_,_,pairDecode.roundTrip _ _,(produce k).produce i,
        comprehension k i,?_,(judgmentCodec k).decodeEncode _,accepted⟩
      rw [(generator k).exact,h]
      exact (proofCodec k).decodeEncode _
end OrdinalAnalysisAdapters.Stock.Comprehension

namespace OrdinalAnalysisAdapters.Stock
open OrdinalAnalysis Z3Source
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

/-- Every installed Henkin model class is inhabited. Otherwise the
completeness theorem would yield a Stock proof of the false singleton,
contradicting the independent standard semantics. -/
theorem hasDiagram (k : Nat) : Nonempty (Diagram.Henkin k) := by
  let f : Sentence k := ⟨.bot,rfl⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨p,hp⟩ := hostCompleteness k f (fun M => False.elim (h ⟨M⟩))
  exact Aperture.Model.singleton hp Aperture.Model.initial

/-- At every installed sort ceiling this instance makes the numerical
generator produce a nonzero output. -/
theorem productive (g : Nat) :
    ∃ n, 0 < abi.denote (Comprehension.generator (g+2)).index n := by
  let i : InstanceAt (g+2) :=
    ⟨(.nat,.bot),by simp [Ctx.empty,Ctx.allows,SortTy.level,Fm.wf]⟩
  exact ⟨_, Comprehension.outputs _ _ i ((Comprehension.requestCode _).decodeEncode i)⟩

end OrdinalAnalysisAdapters.Stock
