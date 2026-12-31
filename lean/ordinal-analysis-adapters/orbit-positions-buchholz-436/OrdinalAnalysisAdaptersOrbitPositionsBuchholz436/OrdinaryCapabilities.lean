import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.RawOrdinaryValue
import OrdinalAnalysis.VerifiedNotation
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open OrdinalAnalysis ClassicalBuchholz Generalized Ordinal

/-- The exact numerical tree carrier already interpreted by the ordinary
Buchholz theorem. All malformed or non-countable terms are excluded. -/
def rawCountableOrder (I : Index) : OrdinalAnalysis.Order RawTerm where
  legal a := rawLegal I a = true ∧ countable I a = true
  before a b := rawBefore I a b = true

def rawCountableNotation (I : Index) : OrdinalNotation := .ofOrder (rawCountableOrder I)

noncomputable section
variable {I : Index} {κ : Ord} [Fact (0 < κ)] [Countable (Generalized.Index κ)]

def ordinaryBenchmarkOrder (κ : Ord) [Fact (0 < κ)] [Countable (Generalized.Index κ)] : OrdinalAnalysis.Order Ord where
  legal a := a < Generalized.benchmark κ
  before a b := a < b

/-- Bind the existing interpretation and its exact order-preservation
proof to the neutral capability, on the same raw source terms. The
tag-isomorphism hypothesis specifies the actual countable alphabet. -/
noncomputable def rawOrdinaryDictionary (A : OrdinalTags I κ) (C : CoherentTags I) :
    Capability.Notation.OrderIsomorphism (rawCountableOrder I) (ordinaryBenchmarkOrder κ) where
  forward := {
    embed := rawOrdinalIso A C
    injective := fun _ _ h => (rawOrdinalIso A C).injective h
    exact := fun a b => (rawOrdinal_before A C a b).symm
  }
  inverse := (rawOrdinalIso A C).symm
  leftInverse := (rawOrdinalIso A C).left_inv
  rightInverse := (rawOrdinalIso A C).right_inv

/-- Conditional on the specified ordinal tag interpretation, these are
actual well-ordered notation laws for all legal countable terms. This is
host well-foundedness, not an object-theoretic Z₂ proof. -/
theorem rawOrdinaryWellOrdered (A : OrdinalTags I κ) (C : CoherentTags I) :
    WellOrderedNotation (rawCountableNotation I) where
  irrefl a ha h := by
    let x : RawCountable I := ⟨a,ha⟩
    exact (lt_irrefl _) ((rawOrdinal_before A C x x).mp h)
  trans a b c ha hb hc h1 h2 := by
    let x : RawCountable I := ⟨a,ha⟩
    let y : RawCountable I := ⟨b,hb⟩
    let z : RawCountable I := ⟨c,hc⟩
    exact (rawOrdinal_before A C x z).mpr
      (((rawOrdinal_before A C x y).mp h1).trans ((rawOrdinal_before A C y z).mp h2))
  total a b ha hb := by
    let x : RawCountable I := ⟨a,ha⟩
    let y : RawCountable I := ⟨b,hb⟩
    rcases lt_trichotomy (rawOrdinalIso A C x).val (rawOrdinalIso A C y).val with h|h|h
    · exact Or.inr (Or.inl ((rawOrdinal_before A C x y).mpr h))
    · exact Or.inl (congrArg Subtype.val ((rawOrdinalIso A C).injective (Subtype.ext h)))
    · exact Or.inr (Or.inr ((rawOrdinal_before A C y x).mpr h))
  wf := WellFoundedSpec.ofIsomorphism (rawOrdinaryDictionary A C)
    ⟨InvImage.wf (fun a : (ordinaryBenchmarkOrder κ).Carrier => a.val) wellFounded_lt⟩

#print axioms rawOrdinaryDictionary
#print axioms rawOrdinaryWellOrdered
end
end NativeLongAsk.OrderSemantic.OrbitPosition
