import OrdinalAnalysis.DecisionTransfer
import OrdinalAnalysisAdaptersPA436.Cutoffs
import PAAnalysis.ProofTheory.OrdinalProps
import OrdinalAnalysis.Capability

/-!
# PR embeddings from classical CNF profiles
Search terms · Cantor normal form | epsilon zero | omega power |
typed comparator | rejection of malformed ordinal codes | Buchholz–Wainer descent

The source is either the full ε₀ notation of PA and ACA₀ or one of
its cuts, including ω^ω for RCA₀ and WKL₀. The target is always the
full notation. The map is α ↦ ω^α. These are notation operations in
Lean with serialized PR syntax. They transfer no object derivations.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPA436.CNF
open OrdinalAnalysis
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent.Index

def source : Option RawE0 → Order RawE0
  | none => e0Order
  | some b => cutOrder b

def decision (b : Option RawE0) :
    Capability.Realization.RawArithmeticDecision (source b) e0Encoding abi pairDecode :=
  match b with
  | none => e0RawDecision
  | some bound => cutRawDecision bound

variable (b : Option RawE0)

theorem legality :
    Capability.Realization.NumericalLegality (source b) e0Encoding abi (decision b).legalIndex :=
  (decision b).toArithmeticDecision.legalPR

theorem comparison :
    Capability.Realization.NumericalComparison (source b) e0Encoding abi (decision b).compareIndex :=
  (decision b).toArithmeticDecision.comparePR

def recognizes :
    Capability.Realization.PredicateRealization abi code (source b).legal :=
  ⟨_, legality b⟩

theorem compareMeaning :
    Capability.Realization.NumericalCompareMeaning (source b) RawE0.ltb := by
  cases b <;> exact fun _ _ => Iff.rfl

def valid : Option RawE0 → PR 1
  | none => validCode
  | some bound => cutValid bound

def testCNF : Option RawE0 → RawE0 → Bool
  | none, a => a.isCNF
  | some bound, a => a.isCNF && a.ltb bound

theorem validAt (a : RawE0) :
    unary (valid b) (code a) = if testCNF b a then 1 else 0 := by
  cases b with
  | none => exact valid_exact a
  | some bound => exact cutValid_exact bound a

theorem legalAt (a : RawE0) : testCNF b a = true ↔ (source b).legal a := by
  cases b with
  | none => exact Iff.rfl
  | some bound => exact Iff.of_eq (Bool.and_eq_true _ _)

def typedLegal :
    Capability.Realization.TypedLegalityProgram (source b) PR (@PR.eval) code where
  program := valid b
  exact x := by
    have h : (fun _ : Fin 1 => code x) = cons (code x) Fin.elim0 := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [h]
    change unary _ _ = 1 ↔ _
    rw [validAt, ← legalAt]
    simp

def typedComparison :
    Capability.Realization.TypedComparisonProgram (source b) PR (@PR.eval) code where
  program := rawLess
  exact x y _ _ := by
    have h : (fun i : Fin 2 => if i.val = 0 then code x else code y) =
        cons (code x) (cons (code y) Fin.elim0) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun k => Fin.elim0 k) j
    rw [h]
    change test rawLess _ _ = 1 ↔ _
    rw [rawLess_exact, ← compareMeaning]
    simp

/-- Restrict the published total tree codec to legal CNF names. -/
def names : CodeEncoding (source b).Carrier where
  encode a := code a.val
  decode n := if h : testCNF b (read n) then
    some ⟨read n, (legalAt b _).mp h⟩ else none
  decodeEncode a := by
    simp [read_code, (legalAt b a.val).mpr a.property]
    rfl
  canonical n a h := by
    split at h
    · cases Option.some.inj h
      exact code_read n
    · contradiction

theorem roundTrip :
    Capability.Realization.CodecRoundTrip (names b).encode (names b).decode :=
  (names b).decodeEncode

theorem canonical :
    Capability.Realization.CodecCanonical (names b).encode (names b).decode :=
  (names b).canonical

/-- Use the published CNF power constructor at every legal exponent. -/
def power : Capability.Notation.OrderEmbedding (source b) e0Order where
  map a := .cons a .zero
  legal a ha := by
    cases b with
    | none => exact ha
    | some bound => exact ha.1
  injective _ _ _ _ h := (RawE0.cons.inj h).1
  exact a c _ _ := by
    rw [← compareMeaning]
    change _ ↔ RawE0.ltb (.cons a .zero) (.cons c .zero) = true
    by_cases h : a = c
    · subst c
      simp [RawE0.ltb_irrefl]
    · simp [RawE0.ltb, beq_false_of_ne h]

def strict : StrictEmbedding (source b).lt e0Order.lt where
  embed a := ⟨(power b).map a.val, (power b).legal a.val a.property⟩
  injective a c h := Subtype.ext ((power b).injective _ _ a.property c.property
    (congrArg Subtype.val h))
  exact a c := ((power b).exact _ _ a.property c.property).symm

/-- At the full source the exponentiation embedding is cofinal. -/
def cofinalPower : Capability.Notation.CofinalEmbedding e0Order.lt e0Order.lt :=
  ⟨strict none, fun a => ⟨a, Or.inr (BeeperPA.CutElim.lt_omegaPow_self a)⟩⟩

/-- Even the cofinal case admits no right inverse. -/
theorem missesZero (a : (source b).Carrier) :
    (strict b).embed a ≠ (⟨.zero, rfl⟩ : e0Order.Carrier) := by
  intro h
  have eq : RawE0.cons a.val .zero = .zero := congrArg Subtype.val h
  contradiction

/-- A proper initial cut even loses cofinality. The missing upper bound
for the conventional ω^ω source is the tower of height three. -/
theorem cutBound (c : E0) (a : (source (some c.val)).Carrier) :
    e0Order.lt ((strict (some c.val)).embed a) (E0.omegaPow c) :=
  BeeperPA.CutElim.omegaPow_lt_omegaPow (a := ⟨a.val, a.property.1⟩) (b := c) a.property.2

theorem cutNotCofinal (c : E0) :
    ¬ Capability.Notation.MapCofinal e0Order.lt (strict (some c.val)).embed := by
  intro h
  obtain ⟨a, eq | lt⟩ := h (E0.omegaPow c)
  · have bad := cutBound c a
    rw [eq] at bad
    exact E0.lt_irrefl _ bad
  · exact E0.lt_asymm (cutBound c a) lt

/-- The raw code of the image is a single Cantor pairing followed by successor. -/
def powerPR : PR 1 := inc (pair (.proj 0) .zero)

theorem powerAt (a : RawE0) :
    unary powerPR (code a) = code (.cons a .zero) := by
  unfold unary powerPR
  rw [runInc, runPair, code_cons]
  rfl

def numerical :
    Capability.Realization.NumericalEmbedding (strict b) abi (names b) (names none) where
  index := serialFast powerPR
  checked := check_fastSerial _
  exact a := by
    rw [denote_fastSerial]
    exact powerAt a.val

def typedPower :
    Capability.Realization.TypedNumericalRealization abi (names b) (names none) (strict b).embed :=
  numerical b

def computesPower :
    Capability.Realization.FunctionRealization abi (names b).encode (names none).encode
      (strict b).embed :=
  ⟨_, (numerical b).checked, (numerical b).exact⟩

def effective :
    Capability.Realization.EffectiveEmbedding (strict b) (abi.asComputation "PR")
      (names b) (names none) :=
  Capability.Realization.GraphFunctionRealization.ofNumerical
    (abi.asComputationTranslation "PR") (numerical b)

def powerGraph :
    Capability.Realization.GraphFunctionRealization (abi.asComputation "PR")
      (names b) (names none) (strict b).embed :=
  effective b

theorem deterministic :
    Capability.Realization.ComputationDeterministic (abi.asComputation "PR") :=
  abi.asComputation_deterministic "PR"

abbrev result := (names none).withFailure

def guardedPR : PR 1 := chooseZero (valid b) .zero (inc powerPR)

def raw :
    Capability.Realization.RawNumericalEmbedding (strict b) abi (names b) result where
  index := serialFast (guardedPR b)
  checked := check_fastSerial _
  exact n := by
    rw [denote_fastSerial, ← code_read n]
    generalize read n = a
    unfold guardedPR unary
    rw [runChoose, runInc]
    change (if unary (valid b) (code a) = 0 then 0 else unary powerPR (code a) + 1) = _
    rw [validAt, powerAt]
    by_cases h : testCNF b a = true
    · simp [h, names, read_code, result, CodeEncoding.withFailure, strict, power]
      rfl
    · simp [h, names, read_code, result, CodeEncoding.withFailure]

def checkedPower :
    Capability.Realization.RawFunctionRealization abi (names b) result (strict b).embed :=
  raw b

/-! ## Fundamental-sequence reduction on ordinal names

These transitions are the published transitive fixed-index steps used
in the PA bounding proof. The family also allows a fresh index on each
move. No step here is a proof edit. -/
open BeeperPA.CutElim

def admissible (a : E0) := (source b).legal a.val

def move (t s : E0) := ∃ k, Step k t s

theorem move_lt {t s : E0} (h : move t s) : t < s := by
  obtain ⟨k, h⟩ := h
  induction h with
  | single hn => exact E0.fund_lt hn k
  | trans _ _ h₁ h₂ => exact E0.lt_trans h₁ h₂

def descent : Capability.Reduction.DescentSpec (admissible b) move e0Order where
  quote a := (E0.omegaPow a).val
  legal a _ := a.property
  strict _ _ _ _ h := omegaPow_lt_omegaPow (move_lt h)

theorem labelLegal :
    Capability.Reduction.DescentLegal (admissible b) e0Order (descent b).quote :=
  (descent b).legal

theorem decreases :
    Capability.Reduction.DescentStrict (admissible b) move e0Order (descent b).quote :=
  (descent b).strict

theorem existsLabel :
    Capability.Reduction.HostDescentLabelExists (admissible b) move e0Order :=
  ⟨descent b⟩

def numericalLabel :
    Capability.Realization.NumericalDescentLabel (descent b) abi (names none) e0Encoding :=
  ⟨_, (numerical none).checked, (numerical none).exact⟩

def effectiveLabel :
    Capability.Realization.EffectiveDescentLabel (descent b) (abi.asComputation "PR")
      (names none) e0Encoding :=
  Capability.Realization.GraphFunctionRealization.ofNumerical
    (abi.asComputationTranslation "PR") (numericalLabel b)

/-- The state type is all of E₀. The cut restricts valid steps independently
of the encoder, so well-formed names outside it are still labelled. -/
def rawLabel :
    Capability.Realization.RawNumericalDescentLabel (descent b) abi (names none)
      (e0Encoding.withFailure) where
  index := (raw none).index
  checked := (raw none).checked
  exact n := by
    rw [(raw none).exact]
    cases (names none).decode n <;> rfl

def family : RuleFamily {x : E0 // admissible b x} E0 where
  root i := i.val
  legal _ := admissible b
  step _ := move

theorem rootLegal : Capability.Reduction.FamilyRootLegal (family b) :=
  fun i => i.property

theorem closed : Capability.Reduction.FamilyMoveClosed (family b) := by
  intro _ s t hs h
  cases b with
  | none => exact t.property
  | some c => exact ⟨t.property, RawE0.ltb_trans _ _ _ (move_lt h) hs.2⟩

theorem familyWF : Capability.Reduction.FamilyAllStatesWF (family b) := by
  intro i
  exact Subrelation.wf (fun {_ _} h => move_lt h)
    (InvImage.wf (fun x : (family b).Carrier i => x.val) E0.wf_lt)

theorem allLegal : Capability.Reduction.AllLegalFamily (family b) :=
  ⟨rootLegal b, closed b, familyWF b⟩

/-- Keep the root, restrict to its lower cone, and commit once to the
index in the published step relation. -/
def fixed (k : Nat) : RuleFamily {x : E0 // admissible b x} E0 where
  root i := i.val
  legal i a := a ≤ i.val
  step _ := Step k

variable (k : Nat)

theorem sameRoot :
    Capability.Reduction.RestrictionSameRoot (family b) (fixed b k) :=
  fun _ => rfl

theorem lowerCone :
    Capability.Reduction.RestrictionLegalSubset (family b) (fixed b k) := by
  intro i s hs
  rcases E0.le_iff_lt_or_eq.mp hs with lt | rfl
  · cases b with
    | none => exact s.property
    | some c => exact ⟨s.property, RawE0.ltb_trans _ _ _ lt i.property.2⟩
  · exact i.property

theorem stepSubset :
    Capability.Reduction.RestrictionStepSubset (family b) (fixed b k) :=
  fun _ _ _ _ _ h => ⟨k, h⟩

theorem restriction :
    Capability.Reduction.StructuralRestriction (family b) (fixed b k) :=
  ⟨sameRoot b k, lowerCone b k, stepSubset b k⟩

theorem fixedLegal : Capability.Reduction.AllLegalFamily (fixed b k) where
  rootLegal i := le_refl_e0 i.val
  closed i s t hs h := by
    have hts : t < s := move_lt ⟨k, h⟩
    exact le_of_lt_e0 (lt_of_lt_of_le_e0 hts hs)
  wf i := Subrelation.wf (fun {_ _} h => move_lt ⟨k, h⟩)
    (InvImage.wf (fun x : (fixed b k).Carrier i => x.val) E0.wf_lt)

/-- The canonical cut and the full notation both admit a genuine step. -/
theorem exampleStep :
    admissible none 1 ∧ admissible (some (tower 2)) 1 ∧ Step k 0 1 :=
  ⟨rfl, ⟨rfl, rfl⟩, zero_step_of_ne_zero k 1 (fun h => by cases h)⟩

/-- Family closure is essential here. The conclusion ranges over the
full union of fixed-index step relations on E₀, including any choice of index at
the next move. The legal cut is required only for the initial name. -/
theorem rooted (i : {x : E0 // admissible b x}) :
    Capability.Reduction.RootedAccessibility move ((family b).root i) :=
  ⟨(allLegal b).accessible i _ (rootLegal b i)⟩

end OrdinalAnalysisAdaptersPA436.CNF
