import OrdinalAnalysisAdaptersGoodsteinMathlib436.SourceTransfer
import L2Logic.ACA0CertificateCode
import ArithmeticCodingMathlib.CertifiedDiagonal

/-! The diagonal applied to the actual ACA0+C certificate language,
rather than an unspecified verifier. The remaining assumption is the
primitive-recursive realization of this exact executable numerical
checker. No soundness or existence-of-proof assumption is hidden in
that realization contract. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.L2
open PALogic.Spec.PA Aperture.Bridge
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable
open OrdinalProperties.CertifiedDiagonal

def extraFormula (p : PALogic.Spec.PA.Form) : L2Logic.L2.Form := ofPA (totalityFormula p)
def extraPred (p : PALogic.Spec.PA.Form) (q : L2Logic.L2.Form) : Prop := q=extraFormula p
def extraCheck (p : PALogic.Spec.PA.Form) (q : L2Logic.L2.Form) : Bool := decide (q=extraFormula p)
theorem extraExact (p : PALogic.Spec.PA.Form) (q : L2Logic.L2.Form) :
    extraCheck p q=true ↔ extraPred p q := by simp [extraCheck,extraPred]

def sourceVerifier (p : PALogic.Spec.PA.Form) (d : PR 3) (e n : Nat) : Bool :=
  L2Logic.ACA0.Certificate.checkNat (extraCheck p) n (ofPA (programTotality d e))

theorem fixedSourceSound {R S : Real} (h : Compositional R S)
    (c : ModelArithmeticComprehension S)
    (p : PALogic.Spec.PA.Form) (d : PR 3)
    (hp : ∀ a : Env, p.holds a ↔ run (a 0) (a 1)=0)
    (hd : ∀ e x k, d.eval (v3 e x k)=flag e x k) :
    ∀ e n, sourceVerifier p d e n=true → ∀ x, (eval (ofNat Code e) x).Dom := by
  have total := modelGoodsteinClosed h ((modelComprehension_iff h).mp c)
  have extraSound : ∀ q, extraPred p q → ∀ a b, Sat S a b q := by
    intro q eq a b
    subst q
    apply (coded_pa_absolute h _ _ _).mpr
    change ∀ n, (PALogic.Spec.PA.Form.ex 1 p).holds (Env.update (lookup a) 0 n)
    intro n
    rw [PALogic.PATrace.ex_holds]
    obtain ⟨i,hi⟩ := total n
    exact ⟨i,(hp _).mpr hi⟩
  intro e n ok
  obtain ⟨cert,_,good⟩ := (L2Logic.ACA0.Certificate.checkNatExact (extraExact p) n _).mp ok
  have proof := L2Logic.ACA0.Certificate.acceptsSound (extraExact p) good
  have truth := L2Logic.ACA0.codedSound h c extraSound proof [] []
  exact (progFormulaExact d hd e (lookup [])).mp ((coded_pa_absolute h _ _ _).mp truth)

theorem verifierComplete (p : PALogic.Spec.PA.Form) (d : PR 3) (e : Nat)
    (proof : L2Logic.ACA0.Derives (extraPred p) (ofPA (programTotality d e))) :
    ∃ n, sourceVerifier p d e n=true := by
  obtain ⟨c,hc⟩ := L2Logic.ACA0.Certificate.acceptsComplete (extraExact p) proof
  exact ⟨c.encode,(L2Logic.ACA0.Certificate.checkNatExact (extraExact p) _ _).mpr ⟨c,rfl,hc⟩⟩

def certifiedSource {R S : Real} (h : Compositional R S) (c : ModelArithmeticComprehension S)
    (p : PALogic.Spec.PA.Form) (d : PR 3)
    (hp : ∀ a : Env, p.holds a ↔ run (a 0) (a 1)=0)
    (hd : ∀ e x k, d.eval (v3 e x k)=flag e x k)
    (realization : Primrec₂ (sourceVerifier p d)) : CertifiedPrograms where
  verify := sourceVerifier p d
  verifyPR := realization
  sound := fixedSourceSound h c p d hp hd

theorem actualSourceDiagonal {R S : Real} (h : Compositional R S) (c : ModelArithmeticComprehension S)
    (p : PALogic.Spec.PA.Form) (d : PR 3)
    (hp : ∀ a : Env, p.holds a ↔ run (a 0) (a 1)=0)
    (hd : ∀ e x k, d.eval (v3 e x k)=flag e x k)
    (realization : Primrec₂ (sourceVerifier p d)) :
    let D := OrdinalProperties.CertifiedDiagonal.diagonal (certifiedSource h c p d hp hd realization)
    Computable D ∧
    (∀ e, L2Logic.ACA0.Derives (extraPred p) (ofPA (programTotality d e)) →
      ∃ N, ∀ x≥N, ∀ y ∈ eval (ofNat Code e) x, y<D x) ∧
    ¬∃ e, L2Logic.ACA0.Derives (extraPred p) (ofPA (programTotality d e)) ∧
      ∀ x, D x ∈ eval (ofNat Code e) x := by
  dsimp only
  let C := certifiedSource h c p d hp hd realization
  refine ⟨diagonalComputable C,?_ ,?_⟩
  · intro e proof
    obtain ⟨n,hn⟩ := verifierComplete p d e proof
    exact ⟨max e n,strictDomination C e n hn⟩
  · rintro ⟨e,proof,out⟩
    obtain ⟨n,hn⟩ := verifierComplete p d e proof
    exact diagonalNotCertified C ⟨e,n,hn,out⟩

#print axioms fixedSourceSound
#print axioms verifierComplete
#print axioms actualSourceDiagonal
end OrdinalProperties.Goodstein.Coded
