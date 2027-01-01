import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses
import L2Logic.Pi11CABI.Certificate
import OrdinalAnalysis.Scoped

/-!
# Checked proof data for Π¹₁-CA + BI

Search terms · full Hilbert derivations | BI numerical certificate |
host completeness | checker soundness | comprehension | bar induction

The library's BI derivability predicate has no proof-data argument. This
adapter uses the same two-sorted tree and numerical codecs as ACA₀ with
the new BI rule guards. Equivalence to the original inductive predicate
is required at every formula. The raw check here is executable in Lean.
Its primitive recursive realization remains a separate question.
-/
set_option autoImplicit false
namespace ArithmeticWitnesses.BarInduction
open OrdinalAnalysis Capability.Derivation Capability.Realization OrdinalAnalysis.Scoped
open L2Logic L2Logic.L2 L2Logic.Pi11CABI L2Logic.Pi11CABI.Certificates

def calculus : Calculus where
  name := presentation.name
  Formula := Form
  Judgment := Form
  Proof := ACA0.Certificate
  closed := id
  accepts := Accepts
  checks := check

theorem checker : CheckerExact calculus :=
  ⟨fun c p => (exactCheck c p).mp,fun c p => (exactCheck c p).mpr⟩

theorem fromProof : DerivationSound calculus Derives := fun _ _ h => sound h
theorem toProof : HostCompleteness calculus Derives := fun _ => complete

theorem host (p : Form) : calculus.Derivable p ↔ Pi11CABI.Derives p :=
  ⟨fun ⟨c,h⟩ => fromProof c p h,toProof p⟩

def proof : ProofCodec calculus := OrdinalAnalysisAdaptersACA0436.Certificates.proofCodec
def judgment : JudgmentCodec calculus := OrdinalAnalysisAdaptersACA0436.Certificates.judgmentCodec

def rawCheck (p j : Nat) : Bool :=
  match proof.decode p,judgment.decode j with
  | some c,some f => calculus.checks c f
  | _,_ => false

theorem rawExact (p j : Nat) :
    rawCheck p j = true ↔ calculus.RawAccepted proof judgment p j := by
  unfold rawCheck Calculus.RawAccepted
  cases hp : proof.decode p <;> cases hj : judgment.decode j <;> simp [hp,hj] at *
  rename_i c f
  exact ⟨checker.sound c f,checker.complete c f⟩

def raw : RawCertificates calculus := ⟨proof,judgment,rawCheck,rawExact,checker.complete⟩

/-- An actual BI instance goes through both the structural and raw checks. -/
def literal (d : Bar) (h : d.Guard) : LiteralProof calculus d.formula :=
  ⟨ACA0.Certificate.extra d.formula,checker.complete _ _ ⟨⟨d,h,rfl⟩,rfl⟩⟩

def serialized (d : Bar) (h : d.Guard) :
    Capability.Derivation.ObjectProof rawCheck (judgment.encode d.formula) :=
  raw.serialize (j := d.formula) (.extra d.formula) ⟨⟨d,h,rfl⟩,rfl⟩

abbrev Site := Scope (Form → Prop) (ACA0.Certificate → Form → Prop) Unmeasured

def site : Site := ⟨.theory presentation,Derives,Accepts,.unmeasured,.host,none⟩

def object (s : Site) : Calculus := { calculus with accepts := s.admitted }
def key : Adapters.AdapterKey := ⟨presentation.name,"Full Hilbert certificate checker",none⟩

def standard (s : Site) : CalculusSemantics (object s) where
  Model := PALogic.Spec.PA.Env × L2.SetEnv
  formula m p := p.holds m.1 m.2
  judgment m p := p.holds m.1 m.2

abbrev Accepting (s : Site) := CheckerAccepts (object s)
abbrev Recognizing (s : Site) := CheckerRecognizes (object s)
abbrev Semantic (s : Site) := SemanticSoundness (object s) (standard s) (fun _ => True)
abbrev ModelSound (s : Site) := ∀ m, FixedModelSoundness (object s) (standard s) m
abbrev Exact (s : Site) := CheckerExact (object s)
abbrev Sound (s : Site) := DerivationSound (object s) s.presentation
abbrev Complete (s : Site) := HostCompleteness (object s) s.presentation
abbrev Checked (s : Site) := CheckerHostSound (object s) s.presentation

instance providesAccepting : At site key (Fixed site Accepting) :=
  Scoped.install _ _ _ checker.sound
instance providesRecognizing : At site key (Fixed site Recognizing) :=
  Scoped.install _ _ _ checker.complete
instance providesSemantic : At site key (Fixed site Semantic) :=
  Scoped.install _ _ _ (fun c p h m _ => pi11_cabi_sound (fromProof c p h) m.1 m.2)
instance providesModelSound : At site key (Fixed site ModelSound) :=
  Scoped.install _ _ _ (fun m c p h => pi11_cabi_sound (fromProof c p h) m.1 m.2)
instance providesExact : At site key (Fixed site Exact) :=
  Scoped.install _ _ _ checker
instance providesDerivation : At site key (Fixed site Sound) :=
  Scoped.install _ _ _ fromProof
instance providesMaterialization : At site key (Fixed site Complete) :=
  Scoped.install _ _ _ toProof
instance providesChecked : At site key (Fixed site Checked) :=
  Scoped.install _ _ _ (fun c p h => fromProof c p (checker.sound c p h))

/-- The parameter family consists exactly of bar-induction schema data
satisfying the original capture and arithmetic guards. -/
abbrev FamilySite := Scope (RawCertificates calculus) (Bar → Prop) Unmeasured

def instances : FamilySite :=
  ⟨.component presentation,raw,Bar.Guard,.unmeasured,.host,none⟩

abbrev Typed (s : FamilySite) := ∀ d, s.admitted d → LiteralProof calculus d.formula
abbrev Serialized (s : FamilySite) := ∀ d, s.admitted d →
  Capability.Derivation.ObjectProof s.presentation.check
    (s.presentation.judgment.encode d.formula)

instance providesLiteral : At instances key (Fixed instances Typed) :=
  Scoped.install _ _ _ literal
instance providesSerialized : At instances key (Fixed instances Serialized) :=
  Scoped.install _ _ _ serialized

end ArithmeticWitnesses.BarInduction

namespace ArithmeticWitnesses.BarInduction
open L2Logic L2Logic.L2 L2Logic.Pi11CABI.Certificates

/-- Numerical less-than and a body with a genuine universal set quantifier
give an inhabited bar-induction family outside the arithmetic fragment. -/
def exampleBar : Bar :=
  ⟨.lt (.var 1) (.var 0),1,0,0,.all1 1 (.mem (.var 0) 1)⟩

theorem exampleGuard : exampleBar.Guard := by
  simp [Bar.Guard,exampleBar,IsArith,Form.freeSetVars,Form.freeNumVars,SafeSubst0,
    PALogic.Spec.PA.Term.vars]

theorem checkedExample :
    ∃ n, rawCheck n (judgment.encode exampleBar.formula) = true :=
  ⟨_,(serialized exampleBar exampleGuard).accepted⟩

end ArithmeticWitnesses.BarInduction

namespace ArithmeticWitnesses.BarInduction
open L2Logic L2Logic.L2 L2Logic.Pi11CABI L2Logic.Pi11CABI.Certificates

theorem rawCompleteIff (p : Form) :
    Pi11CABI.Derives p ↔ ∃ n, rawCheck n (judgment.encode p) = true := by
  constructor
  · intro d
    obtain ⟨t,h⟩ := complete d
    exact ⟨proof.encode t,(rawExact _ _).mpr ⟨t,p,proof.decodeEncode t,judgment.decodeEncode p,h⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨t,q,_,eq,ht⟩ := (rawExact _ _).mp h
    have eq' : p = q := Option.some.inj ((judgment.decodeEncode p).symm.trans eq)
    exact eq'.symm ▸ fromProof _ _ ht

theorem rejectsNonInstance (p : Form) (h : ¬ Bar.Instance p) :
    rawCheck (proof.encode (.extra p)) (judgment.encode p) = false := by
  erw [rawCheck, proof.decodeEncode (.extra p),judgment.decodeEncode p]
  change (Bar.check p && decide (p = p)) = false
  simp [← Bool.not_eq_true,Bar.exactCheck,h]

theorem noCapture (r b : Form) (y x X : Nat) (h : y ∈ b.freeNumVars) :
    rawCheck (proof.encode (.extra (biAx r y x X b))) (judgment.encode (biAx r y x X b)) = false := by
  apply rejectsNonInstance
  intro fake
  have chk := (Bar.exactCheck _).mpr fake
  exact ((Bar.check_formula ⟨r,y,x,X,b⟩).mp chk).2.2.2.1 h

end ArithmeticWitnesses.BarInduction
