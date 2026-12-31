import OrdinalAnalysisAdaptersAnalytical436.HilbertExtension
import L2Logic.Pi11CA0
import L2Logic.CodedATR0

/-! Concrete standard subsystem instantiations, not the stronger
Π¹₁-CA + BI source calculus. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersAnalytical436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open L2Logic L2Logic.CodedOmega

def pi11 : Spec where
  name := "Pi11-CA0"
  extra := Pi11CA0.Extra
  test := Pi11CA0.extraCheck
  exactTest := Pi11CA0.extraExact
  model _ S := Pi11CA0.ModelComprehension S
  arithmetic _ _ m := fun p ha=>m p (Pi11CA0.arithPi11 p ha)
  extraSound := by
    intro R S h m f hf a b
    obtain ⟨d,hd,e⟩ := hf
    rw [←e]
    exact m d.p hd.1 a b d.x d.X hd.2

def atr : Spec where
  name := "ATR0"
  extra := ATR0.Extra
  test := ATR0.extraCheck
  exactTest := ATR0.extraExact
  model R S := ModelArithmeticComprehension S ∧ ATR0.ModelRecursion R
  arithmetic _ _ m := m.1
  extraSound _ _ h m := (ATR0.modelExact h).mp m.2

theorem pi11Checker : Capability.Derivation.CheckerExact (calculus pi11) := checkerExact pi11
theorem atrChecker : Capability.Derivation.CheckerExact (calculus atr) := checkerExact atr

theorem pi11Sound : Capability.Derivation.SemanticSoundness
    (calculus pi11) (semantics pi11) (fun _=>True) := semanticSoundness pi11

theorem atrSound : Capability.Derivation.SemanticSoundness
    (calculus atr) (semantics atr) (fun _=>True) := semanticSoundness atr

example : Provides (profile pi11) Capability.Derivation.CheckerExact := inferInstance
example : Provides (profile atr) Capability.Derivation.CheckerExact := inferInstance
noncomputable example : Provides (hostProfile pi11) HostDictionary := inferInstance
noncomputable example : Provides (hostProfile atr) HostDictionary := inferInstance

#print axioms pi11
#print axioms atr
#print axioms pi11Checker
#print axioms atrChecker
#print axioms pi11Sound
#print axioms atrSound
end OrdinalAnalysisAdaptersAnalytical436
