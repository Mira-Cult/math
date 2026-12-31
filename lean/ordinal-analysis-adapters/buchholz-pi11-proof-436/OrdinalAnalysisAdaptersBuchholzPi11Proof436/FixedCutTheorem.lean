import OrdinalAnalysisAdaptersBuchholzPi11Proof436.AtomGraphDerives
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.FixedCutCapability

/-! Actual finite-cut well-foundedness in the original Pi11-CA0 object
calculus. Every arithmetic leaf of the materialized finite-ID proof is
discharged; no relative arithmetic-truth or residual-proof premise. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open OrdinalAnalysis OrdinalAnalysisAdaptersParameterFree436
open L2Logic.ACA0 (Certificate)

theorem finiteCutPi11Derives (m k : Nat) (hm : 0<m) :
    L2Logic.Pi11CA0.Derives (cutFormula m k) :=
  finiteCutOfAtoms allAtomBridge m k hm

theorem finiteCutPi11Certificate (m k : Nat) (hm : 0<m) :
    ∃ c : Certificate,Certificate.check L2Logic.Pi11CA0.extraCheck c (cutFormula m k)=true := by
  obtain ⟨c,h⟩ := Certificate.acceptsComplete L2Logic.Pi11CA0.extraExact (finiteCutPi11Derives m k hm)
  exact ⟨c,(Certificate.checkExact L2Logic.Pi11CA0.extraExact _ _).mpr h⟩

/-- Uses existence of a checked literal certificate, with noncomputable
selection. This is not an executable proof-data producer. -/
noncomputable def finiteCutPi11ObjectWF (m k : Nat) (hm : 0<m) :
    Capability.Justification.ObjectWF pi11Base (cutNotation m k).order fullTruth (cutFormula m k) :=
  cutCertificateOfDerives m k (finiteCutPi11Derives m k hm)

#print axioms finiteCutPi11Derives
#print axioms finiteCutPi11Certificate
#print axioms finiteCutPi11ObjectWF
end ParameterFreeReaders.ObjectID.Named
