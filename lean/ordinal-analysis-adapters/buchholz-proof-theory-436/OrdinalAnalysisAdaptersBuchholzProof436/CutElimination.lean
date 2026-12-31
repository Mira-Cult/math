import BuchholzOrdinals.ProofTheory.CutElim
import BuchholzOrdinals.Ordinal.Growth
import OrdinalAnalysis.Capability.Strength
import OrdinalAnalysis.Capability.Derivation
import OrdinalAnalysis.Capability.Notation
import OrdinalAnalysis.Adapters

/-! Actual proof-theoretic results for the existing second-order calculus
Π¹₁-CA + bar induction, using the proved textbook Buchholz rule license.
The target is the original infinitary calculus, not a proof-listing
construction and not the separate conventional legal-word notation.
These are mathematical proof-existence and witness-bound results; no
primitive-recursive printer or full ordinal calibration is asserted. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersBuchholzProof436
open OrdinalAnalysis
open PALogic.Spec
open L2Logic BuchholzOrdinals BuchholzOrdinals.ProofTheory
open BuchholzOrdinals.Ordinal
open scoped BuchholzOrdinals.TextbookBuchholz

/-- The actual reachable reduction relation, not the total comparison of
conventional legal words. Its well-foundedness holds on all finite terms
with the proved textbook license. -/
def reductionOrder : OrdinalAnalysis.Order OT := ⟨fun _ => True,T0Rel⟩

theorem reductionWellFounded : Capability.Notation.WellFoundedSpec reductionOrder := by
  constructor
  exact Subrelation.wf (fun {_ _} h => h)
    (InvImage.wf Subtype.val ⟨acc_T0Rel⟩)

structure InfinitaryClaim where
  rank : Nat
  height : OT
  parameter : Nat
  sequent : List InfForm

def admitted (c : InfinitaryClaim) : Prop :=
  2 ≤ c.parameter ∧ InfProof c.rank c.height c.parameter c.sequent

def eliminated (c d : InfinitaryClaim) : Prop :=
  d.rank=0 ∧ d.height=iterDOm c.rank c.height ∧ d.parameter=c.parameter ∧
  d.sequent=c.sequent ∧ InfProof d.rank d.height d.parameter d.sequent

theorem normedCutElimination :
    Capability.Derivation.ProofExistence InfinitaryClaim InfinitaryClaim admitted eliminated := by
  constructor
  intro c h
  exact ⟨⟨0,iterDOm c.rank c.height,c.parameter,c.sequent⟩,
    rfl,rfl,rfl,rfl,cut_elim ordRules c.rank h.1 h.2⟩

structure CollapseRequest where
  level : Nat
  height : OT
  parameter : Nat
  sequent : List InfForm

def collapseAdmitted (c : CollapseRequest) : Prop :=
  2≤c.parameter ∧ InfProof 0 c.height c.parameter c.sequent ∧
    ∀ F ∈ c.sequent, IsPos c.level F

def collapseResult (c : CollapseRequest) (d : OT) : Prop :=
  d=dNat (2*c.level) c.height ∧ CFProof c.level d c.parameter c.sequent

theorem collapseProofExistence :
    Capability.Derivation.ProofExistence CollapseRequest OT collapseAdmitted collapseResult := by
  constructor
  intro c h
  exact ⟨dNat (2*c.level) c.height,rfl,collapse_infProof ordRules h.2.1 h.1 _ h.2.2⟩

def textbookKey : Adapters.AdapterKey :=
  ⟨"Π¹₁-CA + BI","Buchholz textbook hydra/infinitary proof theory",none⟩

def reductionProfile : Adapters.Profile textbookKey (OrdinalAnalysis.Order OT) :=
  ⟨reductionOrder⟩
instance providesReductionWF :
    Adapters.Provides reductionProfile Capability.Notation.WellFoundedSpec :=
  Adapters.provide _ _ reductionWellFounded

#print axioms reductionWellFounded
#print axioms normedCutElimination
#print axioms collapseProofExistence
end OrdinalAnalysisAdaptersBuchholzProof436
