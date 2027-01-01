import PRALogic.QuantifiedCertificates
import OrdinalAnalysis.Justification

/-! Named-base adapter for the actual quantified PRA proof system.
The valuation is a parameter: implication is compositional at a fixed
valuation, not under separate universal closure of two open formulas. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysisAdaptersPRA436.QuantifiedCertificates

open OrdinalAnalysis Aperture.PRA Aperture.PRA.Quantified
open Aperture.PRA.Quantified.Certificates

def base : NamedBase where
  name := "PRA (quantified shell with original checked matrix certificates)"
  presentation :=
    { Formula := Formula
      Proof := Proof
      checks := fun p f => check p ⟨[],f⟩
      proves := fun p f => Accepted p ⟨[],f⟩
      checkExact := fun p f => check_exact p ⟨[],f⟩ }
  implies := Formula.imp

def truth {M : Type} [Ops M] (ν : Nat → M) (f : Formula) : Prop := f.holds ν

theorem baseSoundness {M : Type} [Ops M] [Model M] (ν : Nat → M) :
    Capability.Justification.BaseSoundness base (truth ν) where
  sound := fun p f h => Quantified.sound ((check_exact p ⟨[],f⟩).mp h).sound ν
    (by simp [Assumes])
  implication := fun _ _ => Iff.rfl

/-- Existence is constructive at the rule level, but extracting the data
from a Prop-valued Lean derivation uses choice. No executable producer
for arbitrary Lean proofs is claimed by this adapter. -/
noncomputable def baseProof {f : Formula} (d : Derives [] f) :
    Capability.Justification.BaseProof base f := by
  let h := complete d
  let c := Classical.choose h
  exact ⟨c,(check_exact c ⟨[],f⟩).mpr (Classical.choose_spec h)⟩

#print axioms baseSoundness
#print axioms baseProof
end OrdinalAnalysisAdaptersPRA436.QuantifiedCertificates
