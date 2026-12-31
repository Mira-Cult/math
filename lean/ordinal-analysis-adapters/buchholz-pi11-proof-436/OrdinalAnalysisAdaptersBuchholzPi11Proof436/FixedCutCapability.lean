import OrdinalAnalysisAdaptersBuchholzPi11Proof436.FixedCutMeaning
import OrdinalAnalysisAdaptersParameterFree436.FiniteCuts
import OrdinalAnalysis.Justification
import L2Logic.ACA0Certificate

/-! The fixed-cut proof is tied to the existing verified notation and
the original Pi11-CA0 certificate checker. Proof existence is distinct
from an effective proof-data compiler. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 PALogic.Spec.PA
open OrdinalAnalysis
open OrdinalAnalysisAdaptersParameterFree436
open L2Logic.ACA0 (Certificate)

def pi11Base : NamedBase where
  name := "Pi11-CA0"
  presentation := {
    Formula := F
    Proof := Certificate
    checks := Certificate.check L2Logic.Pi11CA0.extraCheck
    proves := Certificate.Accepts L2Logic.Pi11CA0.Extra
    checkExact := Certificate.checkExact L2Logic.Pi11CA0.extraExact
  }
  implies := .imp

def fullTruth (p : F) : Prop :=
  ∀ (a : Env) (s : IndexEnv (Nat→Prop)), p.holdsIndexed (fun S : Nat→Prop=>S) a s

theorem cutActualMeaning (m k : Nat) :
    Capability.Justification.FormulaMeaning fullTruth (cutFormula m k)
      (WellFoundedSpec (cutNotation m k).order) := by
  constructor
  have ll (n : Nat) : (cutNotation m k).order.legal n ↔ cutDomain m k n :=
    Buchholz.cutValidPRExact m k n
  have lt (a b : Nat) : (cutNotation m k).order.before a b ↔ cutLess a b :=
    cutBefore a b
  constructor
  · intro h
    have wf: WellFounded (fun u t : {t : Nat // cutDomain m k t}=>cutLess u.val t.val) :=
      (cutFormulaFullMeaning m k (fun _=>0) (fun _ _=>False)).mp (h _ _)
    constructor
    apply Subrelation.wf _ (InvImage.wf (fun t : (cutNotation m k).order.Carrier=>⟨t.val,(ll _).mp t.property⟩) wf)
    intro a b hab
    exact (lt _ _).mp hab
  · intro h a s
    apply (cutFormulaFullMeaning m k a s).mpr
    apply Subrelation.wf _ (InvImage.wf (fun t : {t : Nat // cutDomain m k t}=> (⟨t.val,(ll _).mpr t.property⟩ : (cutNotation m k).order.Carrier)) h.wf)
    intro u v huv
    exact (lt _ _).mpr huv

noncomputable def cutCertificateOfDerives (m k : Nat) (d : L2Logic.Pi11CA0.Derives (cutFormula m k)) :
    Capability.Justification.ObjectWF pi11Base (cutNotation m k).order fullTruth (cutFormula m k) where
  meaning := cutActualMeaning m k
  derivation :=
    let h:=Certificate.acceptsComplete L2Logic.Pi11CA0.extraExact d
    ⟨Classical.choose h,(Certificate.checkExact L2Logic.Pi11CA0.extraExact _ _).mpr (Classical.choose_spec h)⟩

#print axioms cutActualMeaning
#print axioms cutCertificateOfDerives
end ParameterFreeReaders.ObjectID.Named
