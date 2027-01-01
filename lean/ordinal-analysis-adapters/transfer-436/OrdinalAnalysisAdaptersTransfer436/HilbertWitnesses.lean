import L2Logic.Pi11CABI.Soundness
import OrdinalAnalysis.RawCertificates
import OrdinalAnalysisAdaptersPRA436
import OrdinalAnalysisAdaptersPA436.Codecs
import OrdinalAnalysisAdaptersRCA0WKL0436.Codecs
import OrdinalAnalysisAdaptersACA0436.Codecs
import OrdinalAnalysisAdaptersAnalytical436.Systems
import L2Logic.ACA0PAEmbedding
import PALogic.DerivationBuilders

/-! # Arithmetic proof data and restricted semantic completeness

Search terms · raw proof reification | checked numeral comparisons | positive completeness | serialized certificates

The `reifier`, `literal` and `serialize` projections use the installed raw
checkers. The semantic results below use no hypothesis of acceptance.
The positive fragment has precisely the scope of the PA derivation
builders. In particular no inversion of coded-model soundness is used. -/

set_option autoImplicit false
namespace ArithmeticWitnesses
open OrdinalAnalysis
open PALogic.PAControls L2Logic

namespace Restricted
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
open L2Logic.RCA0

def raw (wkl : Bool) : RawCertificates (calculus wkl) :=
  ⟨proofCodec wkl, judgmentCodec wkl, rawCheck wkl, rawCheckExact wkl, checkerRecognizes wkl⟩

/-- RCA₀ and WKL₀ share the common classical propositional fragment.
All the axiom certificates satisfy the restricted axiom guard. -/
def hilbert (wkl : Bool) : LogicCommon.Hilbert L2.Form where
  derives := Derives wkl
  imp := L2.Form.imp
  neg := L2.Form.neg
  mp := @Derives.mp wkl
  k1 p q := .ax (.k1 p q) trivial trivial
  k2 p q r := .ax (.k2 p q r) trivial trivial
  k3 p q := .ax (.k3 p q) trivial trivial

/-- The argument of `PALogic.PAControls.num_lt` uses only the propositional
fragment, reflexivity and the successor axiom for less-than. -/
theorem numeralLt (wkl : Bool) {m n : Nat} (h : m < n) :
    Capability.Derivation.LiteralObjectDerivation (presentation wkl)
      (L2.Form.lt (.num m) (.num n)) := by
  change Derives wkl (.lt (.num m) (.num n))
  induction n with
  | zero => omega
  | succ n ih =>
    let p := L2.Form.lt (.num m) (.num n)
    let q := L2.Form.eq (.num m) (.num n)
    have step := (hilbert wkl).iff_mpr
      (p := L2.Form.lt (.num m) (.num (n+1))) (q := p.or q)
      (Derives.ax (.ltSucc (.num m) (.num n)) trivial trivial)
    apply Derives.mp step
    by_cases he : m = n
    · apply (hilbert wkl).or_inr (p := p) (q := q)
      unfold q
      rw [he]
      exact Derives.ax (.eqRefl (.num n)) trivial trivial
    · exact (hilbert wkl).or_inl (p := p) (q := q) (ih (by omega))

theorem comparisons (wkl : Bool) :
    Capability.Derivation.ImplicitObjectCompleteness (presentation wkl)
      (fun f => ∃ m n : Nat, m < n ∧ f = L2.Form.lt (.num m) (.num n)) := by
  rintro _ ⟨m,n,h,rfl⟩
  exact numeralLt wkl h

def reifier (wkl : Bool) :
    Capability.Derivation.DerivationReification (calculus wkl) (raw wkl).Input :=
  (raw wkl).reifier

def extraLiteral (wkl : Bool) (f : L2.Form) (h : Extra wkl f) :
    Capability.Derivation.LiteralProof (calculus wkl) f :=
  ⟨ACA0.Certificate.extra f, checkerRecognizes wkl _ f ⟨trivial, h, rfl⟩⟩

def extraRaw (wkl : Bool) (f : L2.Form) (h : Extra wkl f) :
    Capability.Derivation.ObjectProof (rawCheck wkl) ((judgmentCodec wkl).encode f) :=
  (raw wkl).serialize (j := f) (ACA0.Certificate.extra f) ⟨trivial, h, rfl⟩

example (d : DeltaData) (h : d.Valid) :
    Capability.Derivation.LiteralProof (calculus false) d.formula :=
  extraLiteral false _ (.inl ⟨d,h,rfl⟩)

example : Capability.Derivation.LiteralProof (calculus true) WKL0.sentence :=
  extraLiteral true _ (.inr ⟨rfl,rfl⟩)

end Restricted

/-- The host statement asks for actual truth of a closed well-scoped
positive formula, under its original PA interpretation. -/
def truePositive {F : Type} (embed : PALogic.Spec.PA.Form → F) (f : F) : Prop :=
  ∃ P : PosForm, P.toForm.freeVars = [] ∧ P.WellScoped ∧ P.toForm.holds env0 ∧ f = embed P.toForm

theorem positiveL2 {T : L2.Form → Prop} {f : L2.Form} (h : truePositive L2.ofPA f) :
    ACA0.Derives T f := by
  obtain ⟨P,hc,hw,ht,rfl⟩ := h
  exact pa_embeds_in_aca0 (P.sigma1_complete hc hw ht)

namespace Comprehension
open OrdinalAnalysisAdaptersACA0436.Certificates

def raw : RawCertificates calculus :=
  ⟨proofCodec, judgmentCodec, rawCheck, rawCheckExact, checkerRecognizes⟩

theorem positive :
    Capability.Derivation.ImplicitObjectCompleteness presentation (truePositive L2.ofPA) :=
  fun _ h => positiveL2 (T := noExtra) h

theorem derivation {f : L2.Form} (h : truePositive L2.ofPA f) :
    Capability.Derivation.LiteralObjectDerivation presentation f :=
  positive f h

def reifier : Capability.Derivation.DerivationReification calculus raw.Input := raw.reifier

def comprehensionLiteral (x X : Nat) (p : L2.Form) (ha : L2.IsArith p) (hf : X ∉ p.freeSetVars) :
    Capability.Derivation.LiteralProof calculus (CodedOmega.arithCA x X p) :=
  ⟨ACA0.Certificate.ax (.arithComp x X p), checkerRecognizes _ _ ⟨⟨ha, hf⟩, rfl⟩⟩

def comprehensionRaw (x X : Nat) (p : L2.Form) (ha : L2.IsArith p) (hf : X ∉ p.freeSetVars) :
    Capability.Derivation.ObjectProof rawCheck (judgmentCodec.encode (CodedOmega.arithCA x X p)) :=
  raw.serialize (j := CodedOmega.arithCA x X p)
    (ACA0.Certificate.ax (.arithComp x X p)) ⟨⟨ha, hf⟩, rfl⟩

end Comprehension

namespace Analytical
open OrdinalAnalysisAdaptersAnalytical436

def raw (T : Spec) : RawCertificates (calculus T) :=
  ⟨proofCodec T, judgmentCodec T, rawCheck T, rawCheckExact T, checkerRecognizes T⟩

theorem positive (T : Spec) :
    Capability.Derivation.ImplicitObjectCompleteness (presentation T) (truePositive L2.ofPA) :=
  fun _ h => positiveL2 (T := T.extra) h

theorem derivation (T : Spec) {f : L2.Form} (h : truePositive L2.ofPA f) :
    Capability.Derivation.LiteralObjectDerivation (presentation T) f :=
  positive T f h

def reifier (T : Spec) : Capability.Derivation.DerivationReification (calculus T) (raw T).Input :=
  (raw T).reifier

def extraLiteral (T : Spec) (f : L2.Form) (h : T.extra f) :
    Capability.Derivation.LiteralProof (calculus T) f :=
  ⟨ACA0.Certificate.extra f, checkerRecognizes T _ f ⟨h, rfl⟩⟩

def extraRaw (T : Spec) (f : L2.Form) (h : T.extra f) :
    Capability.Derivation.ObjectProof (rawCheck T) ((judgmentCodec T).encode f) :=
  (raw T).serialize (j := f) (ACA0.Certificate.extra f) ⟨h, rfl⟩

end Analytical

namespace FirstOrder
open OrdinalAnalysisAdaptersPA436.Certificates
open PALogic.Spec.PA

def raw : RawCertificates calculus :=
  ⟨proofCodec, judgmentCodec, rawCheck, rawCheckExact, checkerRecognizes⟩

def reifier : Capability.Derivation.DerivationReification calculus raw.Input := raw.reifier

theorem positive :
    Capability.Derivation.ImplicitObjectCompleteness presentation (truePositive id) := by
  rintro _ ⟨P,hc,hw,ht,rfl⟩
  exact P.sigma1_complete hc hw ht

theorem derivation {f : Form} (h : truePositive id f) :
    Capability.Derivation.LiteralObjectDerivation presentation f :=
  positive f h

def inductionLiteral (x : Nat) (p : Form) (h : SafeSubst x .zero p)
    (s : SafeSubst x (.succ (.var x)) p) :
    Capability.Derivation.LiteralProof calculus (inductionAx x p) :=
  ⟨Certificate.ind x p, checkerRecognizes _ _ ⟨⟨h,s⟩,rfl⟩⟩

def inductionRaw (x : Nat) (p : Form) (h : SafeSubst x .zero p)
    (s : SafeSubst x (.succ (.var x)) p) :
    Capability.Derivation.ObjectProof rawCheck (judgmentCodec.encode (inductionAx x p)) :=
  raw.serialize (j := inductionAx x p) (Certificate.ind x p) ⟨⟨h,s⟩,rfl⟩

end FirstOrder

namespace BarInduction

/-- The separate Hilbert source with bar induction has only Prop-valued
derivability here. No certificate codec from another system applies. -/
def presentation : JudgmentPresentation where
  name := "Π¹₁-CA + BI"
  Formula := L2.Form
  Judgment := L2.Form
  closed := id
  derives := Pi11CABI.Derives

theorem positive :
    Capability.Derivation.ImplicitObjectCompleteness presentation (truePositive L2.ofPA) := by
  rintro _ ⟨P,hc,hw,ht,rfl⟩
  exact pa_embeds_in_pi11_cabi (P.sigma1_complete hc hw ht)

theorem derivation {f : L2.Form} (h : truePositive L2.ofPA f) :
    Capability.Derivation.LiteralObjectDerivation presentation f :=
  positive f h

theorem fullSound :
    Capability.Derivation.ImplicitObjectSoundness presentation L2.SentenceTrue :=
  fun _ => pi11_cabi_sound

theorem universalEquality (t u : PALogic.Spec.PA.Term) :
    Capability.Justification.FormulaMeaning L2.SentenceTrue (.eq t u)
      (∀ ν, t.eval ν = u.eval ν) := by
  exact ⟨fun h ν => h ν (fun _ _ => False), fun h ν _ => h ν⟩

end BarInduction

namespace Primitive
open OrdinalAnalysisAdaptersPRA436 OrdinalAnalysisAdaptersPRA436.Certificates
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Object.Certificates

def pairedCheck (p j : Nat) : Bool := rawCheck (Aperture.Batch.encode p j)

def raw : RawCertificates calculus where
  proof := proofCodec
  judgment := judgmentCodec
  check := pairedCheck
  exactCheck p j := by
    unfold pairedCheck
    rw [rawCheckerExact, Aperture.Batch.decodeFast_eq, Aperture.Batch.decoded]
    simp [and_assoc]
  recognizes := checkerRecognizes

def reifier : Capability.Derivation.DerivationReification calculus raw.Input := raw.reifier

variable (Γ : List Fm) (p : Fm) (t : Tm) (k : Nat) (fresh : cut Γ p ≤ k)
  (base : Checked ⟨Γ,p.plug .zero⟩)
  (step : Checked ⟨p.plug (.var k)::Γ,p.plug (.succ (.var k))⟩)
include fresh base step in
theorem derivation : Capability.Derivation.LiteralObjectDerivation presentation ⟨Γ,p.plug t⟩ :=
  (Checked.induction Γ p t k fresh base step).derives

def inductionLiteral : Capability.Derivation.LiteralProof calculus ⟨Γ,p.plug t⟩ :=
  checkedLiteral (Checked.induction Γ p t k fresh base step)

def inductionRaw :
    Capability.Derivation.ObjectProof pairedCheck (judgmentCodec.encode ⟨Γ,p.plug t⟩) :=
  let d := Checked.induction Γ p t k fresh base step
  raw.serialize (j := ⟨Γ,p.plug t⟩) d.proof d.accepted

theorem proofRoundTrip :
    Capability.Realization.CodecRoundTrip proofCodec.encode proofCodec.decode :=
  proofCodec.decodeEncode

theorem proofCanonical :
    Capability.Realization.CodecCanonical proofCodec.encode proofCodec.decode :=
  proofCodec.canonical

end Primitive
end ArithmeticWitnesses
